//! Audits coalescing Mersenne sources after growing return-ladder prefixes: fresh Lean builds of the
//! thirty-three files behind it, then exact replays of the generic affine profiles, the residue
//! periods, complete ordinary paths of the listed sources, coordinate-only checks of larger sources
//! and modular-only family checks, after authenticating the prior record. Kernel proofs, complete
//! positive paths, algebraic short-tail checks and modular-only checks have separate recorded
//! scopes. It reproduces the output of the Python script `verify_minimum_ladder_exit.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;

use minimum_inverse_locality::{digest, ordinary, paired, save};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-ladder-exit.rs";
const MODULE_PATH: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-ladder-exit";
const PRIOR: &str = "results/minimum-ladder-window/verification.json";
const SOURCE: &str = "lean/MinimumLadderExit.lean";
const NOTE: &str = "docs/MINIMUM-LADDER-EXIT.md";
const THEOREMS: [&str; 21] = [
    "source_identity", "endpoint_clock", "mersenne_clock", "plus_smaller", "minus_smaller",
    "cubic_gain_plus", "cubic_gain_minus", "exit_seven_profile", "exit_eleven_profile",
    "exit_one_profile", "finite_exit_periods", "residue_seven", "residue_eleven", "residue_one",
    "seven_escape", "eleven_escape", "one_escape", "residue_not_least", "window_seven",
    "window_exit", "unbounded_delayed_escape",
];

/// A map whose entries keep the order they were inserted in, like a Python dict.
struct Ordered<V>(Vec<(String, V)>);

impl<V: Serialize> Serialize for Ordered<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

/// A `collections.Counter`: keys appear in the order they were first used.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn slot(&mut self, key: &'static str) -> &mut u64 {
        let i = self.0.iter().position(|(k, _)| *k == key).unwrap_or_else(|| {
            self.0.push((key, 0));
            self.0.len() - 1
        });
        &mut self.0[i].1
    }

    fn add(&mut self, key: &'static str, n: u64) {
        let v = self.slot(key);
        *v = v.checked_add(n).expect("no overflow");
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    int(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn bits(x: &BigInt) -> u64 {
    x.magnitude().bits()
}

fn odd(x: &BigInt) -> bool {
    x.magnitude().bit(0)
}

/// `x % m` for positive `x`.
fn rem(x: &BigInt, m: u32) -> u32 {
    u32::try_from(x % m).expect("fits")
}

/// Python's `pow(b, e, m)` for small `m`.
fn modpow(b: u64, e: u64, m: u64) -> u64 {
    let (mut result, mut base, mut e) = (1u128 % u128::from(m), u128::from(b) % u128::from(m), e);
    while e > 0 {
        if e & 1 == 1 {
            result = result * base % u128::from(m);
        }
        base = base * base % u128::from(m);
        e >>= 1;
    }
    u64::try_from(result).expect("fits")
}

/// The ordinary clock of a word: one per E, two per O.
fn word_clock(word: &str) -> u64 {
    word.chars().map(|c| if c == 'O' { 2 } else { 1 }).sum()
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

/// The ordinary Collatz step `3n+1` or `n/2`.
fn collatz(x: &BigInt) -> BigInt {
    if odd(x) { x * 3u32 + 1u32 } else { x >> 1u32 }
}

fn inverse_word(b: &BigInt, word: &str, counts: &mut Counts) -> BigInt {
    let mut p = b.clone();
    for letter in word.chars() {
        if letter == 'E' {
            p *= 2u32;
        } else {
            assert!(rem(&p, 3) == 2);
            p = (p * 2u32 - 1u32) / 3u32;
        }
        assert!(p > BigInt::zero());
        counts.add("inverse_edges", 1);
    }
    p
}

fn shortcuts(n: &BigInt, word: &str, counts: &mut Counts) -> (BigInt, u64) {
    let mut n = n.clone();
    let mut clock = 0;
    for letter in word.chars() {
        assert!((if odd(&n) { 'O' } else { 'E' }) == letter);
        n = if odd(&n) { (&n * 3u32 + 1u32) >> 1u32 } else { &n >> 1u32 };
        clock += if letter == 'O' { 2 } else { 1 };
        counts.add("shortcut_edges", 1);
    }
    (n, clock)
}

#[derive(Serialize)]
struct Generic {
    small_u_interval: [u64; 2],
    larger_u: [&'static str; 3],
    scope: &'static str,
}

fn generic_profiles(counts: &mut Counts) -> Generic {
    let profiles: [(u64, u64, u64, u64, u64, u64, u64, &str, &str); 3] = [
        (64, 52, 8, 9, 8, 192, 170, "EEEEOE", "EEOEEO"),
        (384, 148, 9, 27, 11, 128, 50, "EEOOEOE", "EEOEEEO"),
        (128, 4, 10, 27, 2, 384, 26, "EEOEEOE", "EEOEOEO"),
    ];
    let mut us: Vec<BigInt> = (0..1024u64).map(int).collect();
    us.extend([pow(2, 32) + 1u32, pow(3, 64) + 7u32, pow(2, 512) + 19u32]);
    for u in &us {
        for &(a, b0, t, d, f, g, h, w, forward) in &profiles {
            let (x, b, y) = (int(a) * u + b0, int(d) * u + f, int(g) * u + h);
            let path = ordinary(&x, t);
            assert!(path == paired(&x, t) && *path.last().unwrap() == b);
            assert!(inverse_word(&b, w, counts) == y);
            let backward_clock = word_clock(w);
            let other = ordinary(&y, backward_clock);
            assert!(other == paired(&y, backward_clock) && *other.last().unwrap() == b);
            assert!(shortcuts(&x, forward, counts) == (b.clone(), t));
            assert!(shortcuts(&y, &reversed(w), counts) == (b.clone(), backward_clock));
            assert!(rem(&b, 27) != 20);
            counts.add("generic_profile_queries", 1);
            counts.add("generic_ordinary_steps", t + backward_clock);
        }
    }
    Generic {
        small_u_interval: [0, 1023],
        larger_u: ["2**32+1", "3**64+7", "2**512+19"],
        scope: "All three affine path pairs, both shortcut words, and every inverse guard are replayed. These are finite checks of separate universal kernel profiles.",
    }
}

#[derive(Serialize)]
struct SmallCase {
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "P")]
    p: u64,
    #[serde(rename = "N")]
    n: u64,
}

#[derive(Serialize)]
struct Periods {
    #[serde(rename = "R_interval")]
    r_interval: [u64; 2],
    excluded_small_case: SmallCase,
    scope: &'static str,
}

fn periods(counts: &mut Counts) -> Periods {
    assert!(modpow(9, 8, 64) == 1 && modpow(9, 7, 64) == 57);
    assert!(modpow(3, 32, 128) == 1 && modpow(3, 21, 128) == 51);
    assert!(modpow(9, 16, 128) == 1);
    for r in 0..4096u64 {
        if r % 8 == 7 {
            assert!(modpow(9, r, 64) == 57);
        }
        if r % 16 == 11 {
            assert!(modpow(3, 2 * r - 1, 128) == 51);
        }
        if r % 16 == 1 {
            assert!(modpow(9, r, 128) == 9);
        }
        counts.add("residue_exponents", 1);
    }
    // The R>=3 size condition must not be silently dropped.
    assert!(pow(2, 2 + 1) - 1u32 > pow(8, 1) - 5u32);
    Periods {
        r_interval: [0, 4095],
        excluded_small_case: SmallCase { r: 1, p: 7, n: 3 },
        scope: "The finite period certificate and the three modular consequences are checked independently. R=1 meets a residue condition but fails the smaller-source inequality.",
    }
}

struct Coordinates {
    n: BigInt,
    p: BigInt,
    x: BigInt,
    j: u64,
    tail: u64,
    w: &'static str,
    b: BigInt,
}

fn coordinates(r: u64) -> Coordinates {
    assert!(r >= 3);
    let x = pow(9, r);
    let n = (BigInt::one() << (3 * r)) - 5u32;
    let (j, tail, w, b);
    if r % 8 == 7 {
        (j, tail, w, b) = (2 * r + 1, 8, "EEEEOE", (&x * 9u32 - 1u32) / 64u32);
        assert!(rem(&(&x * 9u32 - 1u32), 64) == 0 && rem(&b, 9) == 8);
    } else if r % 16 == 11 {
        (j, tail, w, b) = (2 * r - 1, 9, "EEOOEOE", (&x * 9u32 + 31u32) / 128u32);
        assert!(rem(&(&x * 9u32 + 31u32), 128) == 0 && rem(&b, 27) == 11);
    } else {
        assert!(r % 16 == 1);
        (j, tail, w, b) = (2 * r + 1, 10, "EEOEEOE", (&x * 27u32 + 13u32) / 128u32);
        assert!(rem(&(&x * 27u32 + 13u32), 128) == 0 && rem(&b, 27) == 2);
    }
    let p = (BigInt::one() << j) - 1u32;
    assert!(p > BigInt::zero() && p < n && rem(&b, 27) != 20);
    let (p1, n5) = (&p + 1u32, &n + 5u32);
    if j == 2 * r + 1 {
        assert!(p1.pow(3) == (&n5 * &n5) * 8u32);
    } else {
        assert!(p1.pow(3) * 8u32 == &n5 * &n5);
    }
    Coordinates { n, p, x, j, tail, w, b }
}

#[derive(Serialize)]
struct CaseRow {
    #[serde(rename = "R")]
    r: u64,
    source_bits: u64,
    predecessor_bits: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
    inverse_even: u64,
    inverse_odd: u64,
    first_forward_descent_through_meeting: Option<u64>,
    #[serde(rename = "minimum_through_meeting_is_N")]
    minimum_through_meeting_is_n: bool,
}

#[derive(Serialize)]
struct WindowRow {
    #[serde(flatten)]
    row: CaseRow,
    s: u64,
    a: u64,
    h: u64,
    #[serde(rename = "K")]
    k: u64,
}

fn complete_case(r: u64, counts: &mut Counts) -> CaseRow {
    let Coordinates { n, p, x: big_x, j, tail, w, b } = coordinates(r);
    let mut x = n.clone();
    let mut minimum = n.clone();
    let mut first_descent = None;
    for t in 0..5 * r + tail {
        if t < 5 * r {
            assert!((rem(&x, 27) == 20) == (t % 5 == 2 && t / 5 > 0));
            counts.add("ladder_residue_checks", 1);
        }
        if t == 5 * r {
            assert!(x == &big_x - 5u32);
        }
        x = collatz(&x);
        if x < minimum {
            minimum = x.clone();
        }
        if x < n && first_descent.is_none() {
            first_descent = Some(t + 1);
        }
        if t + 1 <= 5 * r {
            assert!(x >= n);
        }
        counts.add("complete_N_ordinary_steps", 1);
    }
    assert!(x == b);
    let full_word = format!("{w}{}", "O".repeat(usize::try_from(j).expect("fits")));
    assert!(inverse_word(&b, &full_word, counts) == p);
    let expected_clock = word_clock(&full_word);
    let mut y = p.clone();
    for _ in 0..expected_clock {
        y = collatz(&y);
        counts.add("complete_P_ordinary_steps", 1);
    }
    assert!(y == b);
    assert!(shortcuts(&p, &reversed(&full_word), counts) == (b.clone(), expected_clock));
    // Replay the ladder in a separate shortcut block implementation.
    let mut y = n.clone();
    for _ in 0..r {
        let t;
        (y, t) = shortcuts(&y, "OOE", counts);
        assert!(t == 5);
    }
    assert!(y == &big_x - 5u32);
    assert!(ordinary(&y, tail) == paired(&y, tail));
    assert!(*ordinary(&y, tail).last().unwrap() == b);
    counts.add("complete_coalescing_pairs", 1);
    let evens = u64::try_from(full_word.matches('E').count()).expect("fits");
    let odds = u64::try_from(full_word.matches('O').count()).expect("fits");
    CaseRow {
        r,
        source_bits: bits(&n),
        predecessor_bits: bits(&p),
        n_clock: 5 * r + tail,
        p_clock: expected_clock,
        inverse_even: evens,
        inverse_odd: odds,
        first_forward_descent_through_meeting: first_descent,
        minimum_through_meeting_is_n: minimum == n,
    }
}

#[derive(Serialize)]
struct CompletePaths {
    #[serde(rename = "covered_odd_R_interval")]
    covered_odd_r_interval: [u64; 2],
    #[serde(rename = "larger_R")]
    larger_r: [u64; 6],
    rows: Vec<CaseRow>,
    whole_window_rows: Vec<WindowRow>,
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> CompletePaths {
    let larger = [511u64, 513, 523, 1023, 2047, 4095];
    let mut rs: Vec<u64> = (3..258u64).step_by(2).filter(|r| r % 8 == 7 || [1, 11].contains(&(r % 16))).collect();
    rs.extend(larger);
    let rows: Vec<CaseRow> = rs.iter().map(|&r| complete_case(r, counts)).collect();
    assert!(rows.iter().find(|row| row.r == 17).unwrap().minimum_through_meeting_is_n);
    let mut family_rows = Vec::new();
    for (s, a) in [(0u64, 0u64), (0, 1)] {
        let k = 2 * (s + 3);
        let h = 4 * a + 2;
        let r = 1 + 2 * 3u64.pow(u32::try_from(k).expect("fits")) * (h + 1);
        let row = complete_case(r, counts);
        assert!(r % 8 == 7);
        assert!(((BigInt::one() << (3 * r)) - 8u32) % pow(3, k) == BigInt::zero());
        family_rows.push(WindowRow { row, s, a, h, k });
        println!("Complete obstructed-window exit replay: {r}");
    }
    CompletePaths {
        covered_odd_r_interval: [3, 257],
        larger_r: larger,
        rows,
        whole_window_rows: family_rows,
        scope: "Each listed N is actually iterated from its start through its full growing prefix and short tail. Each P is independently iterated to the same meeting, and every inverse guard and shortcut parity is replayed. Prefix minima and residue-20 positions are checked. No later convergence or optimal inverse minimum is claimed.",
    }
}

#[derive(Serialize)]
struct LargeRow {
    s: u64,
    a: u64,
    #[serde(rename = "K")]
    k: u64,
    #[serde(rename = "R")]
    r: u64,
    source_bits: u64,
    predecessor_bits: u64,
    #[serde(rename = "N_clock_formula")]
    n_clock_formula: u64,
    #[serde(rename = "P_clock_formula")]
    p_clock_formula: u64,
    full_paths_replayed: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<LargeRow>,
    scope: &'static str,
}

fn larger_coordinates(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for (s, a) in [(1u64, 0u64), (2, 0)] {
        let k = 2 * (s + 3);
        let r = 1 + 2 * 3u64.pow(u32::try_from(k).expect("fits")) * (4 * a + 3);
        let Coordinates { n, p, x, j, tail, w, b } = coordinates(r);
        assert!((&n - 3u32) % pow(3, k) == BigInt::zero());
        assert!(inverse_word(&b, w, counts) == pow(3, j) - 1u32);
        let x5 = &x - 5u32;
        assert!(ordinary(&x5, tail) == paired(&x5, tail));
        assert!(*ordinary(&x5, tail).last().unwrap() == b);
        let back = word_clock(w);
        assert!(*ordinary(&(pow(3, j) - 1u32), back).last().unwrap() == b);
        counts.add("large_short_ordinary_steps", tail + back);
        counts.add("large_coordinate_cases", 1);
        rows.push(LargeRow {
            s,
            a,
            k,
            r,
            source_bits: bits(&n),
            predecessor_bits: bits(&p),
            n_clock_formula: 5 * r + tail,
            p_clock_formula: 2 * j + back,
            full_paths_replayed: false,
        });
    }
    Larger {
        rows,
        scope: "These integers are materialized, but only algebraic coordinates, the cubic size identities, and the short tails are independently replayed. The full ladder and pure odd blocks rely on the separate parameterized kernel theorems.",
    }
}

#[derive(Serialize)]
struct Modular {
    s_interval: [u64; 2],
    a_interval: [u64; 2],
    scope: &'static str,
}

fn modular_families(counts: &mut Counts) -> Modular {
    let (eight, nine) = (BigUint::from(8u32), BigUint::from(9u32));
    for s in 0..129u64 {
        let k = 2 * (s + 3);
        let m = BigUint::from(3u32).pow(u32::try_from(k).expect("fits"));
        assert!(&m % 4u32 == BigUint::one());
        for a in 0..32u32 {
            let r: BigUint = &m * 2u32 * (4 * a + 3) + 1u32;
            assert!(&r % 8u32 == BigUint::from(7u32) && r >= BigUint::from(3u32));
            assert!(eight.modpow(&r, &m) == eight);
            assert!(nine.modpow(&r, &BigUint::from(64u32)) == BigUint::from(57u32));
            counts.add("modular_delayed_escape_cases", 1);
        }
    }
    Modular {
        s_interval: [0, 128],
        a_interval: [0, 31],
        scope: "Only exponents and congruences are computed in this section. No huge source is constructed here; the two complete and two coordinate-only family examples are identified separately.",
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    threads: u64,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn axiom_roots(text: &str) -> Vec<(String, String)> {
    let mut roots = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        if !line.starts_with('\'') {
            continue;
        }
        let rest = &text[start + 1..];
        let Some(end) = rest.find('\'') else { continue };
        if end == 0 {
            continue;
        }
        let name = &rest[..end];
        let Some(after) = rest[end + 1..].strip_prefix(' ') else { continue };
        if let Some(tail) = after.strip_prefix("depends on axioms:") {
            let tail = tail.trim_start();
            if let Some(list) = tail.strip_prefix('[')
                && let Some(close) = list.find(']')
            {
                roots.push((name.to_string(), list[..close].to_string()));
            }
        } else if after.starts_with("does not depend on any axioms") {
            roots.push((name.to_string(), String::new()));
        }
    }
    roots
}

fn theorem_names(text: &str) -> BTreeSet<String> {
    text.split('\n')
        .filter_map(|line| {
            let name: String = line
                .strip_prefix("theorem ")?
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            (!name.is_empty()).then_some(name)
        })
        .collect()
}

/// The regex `\b(sorry|native_decide|axiom)\b`.
fn has_forbidden_word(text: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    ["sorry", "native_decide", "axiom"].iter().any(|w| {
        text.match_indices(w).any(|(i, _)| {
            !text[..i].chars().next_back().is_some_and(word)
                && !text[i + w.len()..].chars().next().is_some_and(word)
        })
    })
}

fn build_lean(root: &Path, out: &Path, directory: &Path, sources: &[String], lean: &str, threads: u64) -> (String, Vec<Build>) {
    let version = Command::new(lean)
        .arg("--version")
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(
        version.contains("version 4.33.1,") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"),
        "{version}"
    );
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> =
            [lean, "-j", &threads.to_string(), "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", threads.to_string())
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(
            !["warning:", "error:", "sorryAx", "ofReduceBool", "Operation not permitted"]
                .iter()
                .any(|s| text.contains(s))
        );
        let roots = axiom_roots(&text);
        if source == SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let source_text = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
            assert!(!has_forbidden_word(&source_text));
            assert!(text.contains("'MinimumLadderExit.finite_exit_periods' does not depend on any axioms"));
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        builds.push(Build {
            source: source.clone(),
            source_sha256: digest(root.join(source)),
            command,
            threads,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap(),
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    generic_profiles: Generic,
    periods: Periods,
    complete_paths: CompletePaths,
    larger_coordinates: Larger,
    modular_families: Modular,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    lean_threads: u64,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    axiom_free_roots: [&'static str; 1],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 7],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    threads: u64,
    counts: Counts,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).unwrap(), now.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

/// A fresh private directory named like `tempfile.TemporaryDirectory(prefix=...)` makes one.
fn temp_directory() -> PathBuf {
    let alphabet: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789_".chars().collect();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut seed = nanos ^ (u128::from(std::process::id()) << 64);
    let mut suffix = String::new();
    for _ in 0..8 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        suffix.push(alphabet[usize::try_from(seed >> 64).unwrap() % alphabet.len()]);
    }
    let directory = env::temp_dir().join(format!("collatz-ladder-exit-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-ladder-exit [--lean LEAN] [--threads THREADS]");
        std::process::exit(2)
    };
    let mut args = env::args().skip(1);
    while let Some(a) = args.next() {
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) => (f.to_string(), Some(v.to_string())),
            None => (a.clone(), None),
        };
        let matches = |full: &str| flag.len() > 2 && full.starts_with(flag.as_str());
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| usage());
        if matches("--lean") {
            lean = value();
        } else if matches("--threads") {
            threads = value().trim().parse().unwrap_or_else(|_| usage());
        } else {
            usage();
        }
    }
    (lean, threads)
}

fn run() {
    let (lean, threads) = options();
    assert!(threads > 0);
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    println!("Authenticated prior hashes: {}", hashes.len());
    let mut sources: Vec<String> = prior["builds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["source"].as_str().unwrap().to_string())
        .collect();
    sources.push(SOURCE.to_string());
    assert!(sources.len() == 33 && sources.iter().collect::<BTreeSet<_>>().len() == 33);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let generic_profiles = generic_profiles(&mut counts);
    println!("Independent replay passed: generic_profiles");
    let periods = periods(&mut counts);
    println!("Independent replay passed: periods");
    let complete_paths = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let larger_coordinates = larger_coordinates(&mut counts);
    println!("Independent replay passed: larger_coordinates");
    let modular_families = modular_families(&mut counts);
    println!("Independent replay passed: modular_families");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            generic_profiles,
            periods,
            complete_paths,
            larger_coordinates,
            modular_families,
        },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, MODULE_PATH, NOTE, PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("{OUT_DIR}/{n}")));
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        lean_threads: threads,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        axiom_free_roots: ["finite_exit_periods"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "The growing prefix ends at 9^R-5 at ordinary clock 5R.",
            "For R>=3 and R=7 mod8, P=2^(2R+1)-1 is positive and smaller than N=8^R-5, with ordinary coalescence at clocks 4R+9 and 5R+8 and inverse counts (5,2R+2).",
            "For R>=3 and R=11 mod16, P=2^(2R-1)-1 has ordinary coalescence at clocks 4R+8 and 5R+9 and inverse counts (4,2R+2).",
            "For R>=3 and R=1 mod16, P=2^(2R+1)-1 has ordinary coalescence at clocks 4R+11 and 5R+10 and inverse counts (5,2R+3).",
            "The corresponding powers satisfy exact cubic size identities. Every covered N is excluded as a least positive counterexample.",
            "For K=2*(s+3), R=1+2*3^K*(4a+3), every target b_i, i<R, has inverse minimum N at even budget i+s, but the first late-escape path applies after the prefix.",
            "For every extra budget, visit-count bound and source bound, one source exceeds both bounds and has both the entire prefix obstruction and a smaller coalescing source eight ordinary steps after the prefix.",
        ],
        external_dependency: "No external mathematical premise. Lean 4.33.1 and its standard libraries; no installation or credential access in this continuation.",
        finite_scope_limit: "Complete ordinary paths, coordinate-only short-tail replay, and modular-only families have separate explicit ranges. The universal paths and exclusions are kernel proofs, not inferred from finite experiments.",
        not_proved: [
            "Convergence of every covered N or every coalescing Mersenne P.",
            "A late escape for all odd R, every h in the whole-window family, or an arbitrary positive source.",
            "Optimal inverse cost, a useful residue-20 meeting for every possible least counterexample, or cap/residual bounds.",
            "Exclusion of all nontrivial cycles or divergence, or the Collatz conjecture.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(root.join(f)))).collect()),
    };
    save(out.join("verification.json"), &record);
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), threads, counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
