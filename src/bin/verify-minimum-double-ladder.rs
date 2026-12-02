//! Audits doubled-ladder coalescence and its exact exponent restriction: fresh Lean builds of the
//! thirty-seven files behind it (after authenticating the prior ladder-cover record), exact replays
//! of generic affine bridges, unit identities, modular-only exponents, complete doubled paths and
//! large short-tail coordinates. Kernel proofs, complete finite paths, coordinate-only checks and
//! modular-only checks keep separate scopes; no general convergence claim is made. It reproduces
//! the output of the Python script `verify_minimum_double_ladder.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-double-ladder.rs";
const MODULE_PATH: &str = "src/minimum_ladder_block_exit.rs";
const HELPER: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-double-ladder";
const PRIOR: &str = "results/minimum-ladder-cover/verification.json";
const SOURCE: &str = "lean/MinimumDoubleLadder.lean";
const NOTE: &str = "docs/MINIMUM-DOUBLE-LADDER.md";
const THEOREMS: [&str; 12] = [
    "nine_quotient_mod_four", "nine_unit_lift", "nine_unit_positive",
    "adjacent_bridges", "double_source_bounds", "weighted_adjacent_profiles",
    "weighted_double_meeting", "weighted_double_not_least",
    "double_odd_exponent_not_least", "double_exponent_meeting",
    "double_exponent_not_least", "least_double_exponent_constraint",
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

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    int(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn shl(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("shift fits")
}

fn bits(x: &BigInt) -> u64 {
    x.magnitude().bits()
}

fn small(x: &BigInt) -> u64 {
    u64::try_from(x.clone()).expect("fits in 64 bits")
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: &BigInt, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(modulo(base, m).magnitude().modpow(exp.magnitude(), m.magnitude()))
}

/// Python's `pow(x, -1, m)` for odd `x` and `m` a power of two.
fn inverse_mod(x: &BigInt, m: &BigInt) -> BigInt {
    let mut inv = BigInt::one();
    while modulo(&(x * &inv), m) != BigInt::one() {
        inv = modulo(&(&inv * (int(2) - x * &inv)), m);
    }
    inv
}

/// Python's `divmod(x, 1 << e)` for nonnegative `x`.
fn divmod_pow2(x: &BigInt, e: u64) -> (BigInt, BigInt) {
    let q = x >> usize::try_from(e).expect("shift fits");
    let r = x - (&q << usize::try_from(e).expect("shift fits"));
    (q, r)
}

fn v2(n: &BigInt) -> u64 {
    assert!(*n > BigInt::zero());
    n.trailing_zeros().expect("nonzero")
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

fn ordinary_end(n: &BigInt, t: u64, counts: &mut Counts, key: &str, growing_prefix: u64) -> BigInt {
    let initial = n.clone();
    let mut n = n.clone();
    for j in 0..t {
        n = step(&n);
        assert!(n > BigInt::zero());
        if j < growing_prefix {
            assert!(n >= initial);
            counts.add("finite_prefix_lower_checks", 1);
        }
    }
    counts.add(key, t);
    n
}

#[derive(Serialize)]
struct Generic {
    bridge_v_interval: [u64; 2],
    additional_v: [&'static str; 2],
    exact_unit_k_interval: [u64; 2],
    exact_unit_s_interval: [u64; 2],
    opposite_exit_k_interval: [u64; 2],
    opposite_exit_odd_u_interval: [u64; 2],
    #[serde(rename = "odd_exponent_R_interval")]
    odd_exponent_r_interval: [u64; 2],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let vs: Vec<BigInt> = (0..1024u64).map(int).chain([pow(2, 128) + 17, pow(3, 100) + 5]).collect();
    for v in &vs {
        for (a, c, t, ea, ec) in [(32u64, 29u64, 6u64, 18u64, 17u64), (16, 12, 5, 18, 16)] {
            let n = int(a) * v + c;
            let end = int(ea) * v + ec;
            let path = ordinary(&n, t);
            assert!(path == paired(&n, t) && *path.last().unwrap() == end);
            counts.add("generic_bridge_paths", 1);
            counts.add("generic_bridge_steps", t);
        }
    }
    for k in 0..9u64 {
        for s in 0..33u64 {
            let big_r = (1u64 << k) * s;
            let x = pow(9, big_r);
            let x1: BigInt = &x - 1;
            let (u, rem) = divmod_pow2(&x1, k + 3);
            assert!(rem.is_zero() && small(&(&u % 4)) == s % 4);
            if s != 0 {
                assert!(u > BigInt::zero());
            }
            if s % 2 == 1 {
                assert!(v2(&x1) == k + 3);
            }
            counts.add("exact_unit_examples", 1);
        }
    }
    for k in 1..17u64 {
        for u in (1..64u64).step_by(2) {
            if small(&((pow(3, k) * u) % 4)) != 3 {
                continue;
            }
            let b: BigInt = shl(k) * 9 * u - 1;
            let (p, n) = (ordinary(&(&b - 1), 2 * k + 2), ordinary(&b, 2 * k + 2));
            assert!(p == paired(&(&b - 1), 2 * k + 2) && n == paired(&b, 2 * k + 2));
            assert!(p.last() != n.last());
            counts.add("opposite_exit_clock_nonmeetings", 1);
            counts.add("opposite_exit_steps", 4 * k + 4);
        }
    }
    for big_r in (1..512u64).step_by(2) {
        let n: BigInt = shl(3 * big_r + 1) - 5;
        let two_n_1: BigInt = &n * 2 - 1;
        let (p, rem): (BigInt, BigInt) = (&two_n_1 / 3, &two_n_1 % 3);
        assert!(rem.is_zero() && p > BigInt::zero() && p < n && &n % 3 == int(2));
        let path = ordinary(&p, 2);
        assert!(path == paired(&p, 2) && *path.last().unwrap() == n);
        counts.add("odd_exponent_predecessors", 1);
        counts.add("odd_exponent_predecessor_steps", 2);
    }
    Generic {
        bridge_v_interval: [0, 1023],
        additional_v: ["2**128+17", "3**100+5"],
        exact_unit_k_interval: [0, 8],
        exact_unit_s_interval: [0, 32],
        opposite_exit_k_interval: [1, 16],
        opposite_exit_odd_u_interval: [1, 63],
        odd_exponent_r_interval: [1, 511],
        scope: "Finite affine bridges, exact unit identities, and two-step predecessors. Opposite-exit failures concern only the specified clocks, not eventual coalescence. The corresponding universal positive results are separately kernel proved.",
    }
}

#[derive(Serialize)]
struct Modular {
    k_interval: [u64; 2],
    odd_s_interval: [u64; 2],
    modulus: &'static str,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    for k in 0..257u64 {
        let modulus = shl(k + 5);
        let unit = small(&modpow(&int(3), &int(k), &int(4)));
        for s in (1..64u64).step_by(2) {
            let big_r = shl(k) * s;
            let (u, rem) = divmod_pow2(&(modpow(&int(9), &big_r, &modulus) - 1), k + 3);
            assert!(rem.is_zero() && small(&(&u % 4)) == s % 4);
            assert!(small(&((int(unit) * &u) % 4)) == (unit * s) % 4);
            counts.add("modular_unit_examples", 1);
        }
    }
    Modular {
        k_interval: [0, 256],
        odd_s_interval: [1, 63],
        modulus: "2**(k+5)",
        scope: "Only modular powers and exponent coordinates are computed. The values 9**R and the Collatz sources are not materialized in this section.",
    }
}

fn weight_seed(big_r: u64, k: u64) -> BigInt {
    let modulus = shl(k + 5);
    let unit = modpow(&int(3), &int(k), &int(4));
    let inv = inverse_mod(&modpow(&int(9), &int(big_r), &modulus), &modulus);
    let w = modulo(&((shl(k + 3) * unit + 1) * inv), &modulus);
    assert!(w > BigInt::zero() && w.magnitude().bit(0));
    w
}

#[derive(Serialize)]
struct Row {
    #[serde(rename = "R")]
    r: u64,
    weight_bits: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    secondary_block_length: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
    target_bits: u64,
}

fn full_pair(big_r: u64, w: &BigInt, counts: &mut Counts) -> Row {
    assert!(big_r > 0 && *w > BigInt::zero());
    let x: BigInt = pow(9, big_r) * w;
    let k = v2(&(&x - 1)) - 3;
    assert!(k > 0);
    let u: BigInt = (&x - 1) >> usize::try_from(k + 3).expect("shift fits");
    assert!(u > BigInt::zero() && u.magnitude().bit(0) && small(&((pow(3, k) * &u) % 4)) == 1);
    let n: BigInt = (shl(3 * big_r + 1) * w) - 5;
    let p: BigInt = (shl(3 * big_r) * w) - 5;
    assert!(BigInt::zero() < p && p < n && &n + 5 == (&p + 5) * 2);
    let a: BigInt = shl(k) * &u;
    let b: BigInt = shl(k) * 9 * &u - 1;
    assert!(x == &a * 8 + 1 && b == &a * 9 - 1);
    let numerator: BigInt = pow(3, k) * 9 * &u - 1;
    let (target, rem): (BigInt, BigInt) = (&numerator / 4, &numerator % 4);
    assert!(rem.is_zero() && target > BigInt::zero());
    let (nclock, pclock) = (5 * big_r + 2 * k + 8, 5 * big_r + 2 * k + 7);
    assert!(ordinary_end(&n, nclock, counts, "complete_N_ordinary_steps", 5 * big_r) == target);
    assert!(ordinary_end(&p, pclock, counts, "complete_P_ordinary_steps", 5 * big_r) == target);
    let (rr, kk) = (usize::try_from(big_r).expect("fits"), usize::try_from(k).expect("fits"));
    let nword = "OOE".repeat(rr) + "OEEO" + &"O".repeat(kk) + "EE";
    let pword = "OOE".repeat(rr) + "EE" + &"O".repeat(kk + 1) + "EO";
    let odd = |word: &String| u64::try_from(word.len() + word.matches('O').count()).expect("fits");
    assert!(odd(&nword) == nclock);
    assert!(odd(&pword) == pclock);
    let from_n = shortcut(&n, &nword, counts);
    let from_p = shortcut(&p, &pword, counts);
    assert!(from_n == from_p && from_p == target);
    assert!(inverse(&target, &reversed(&nword), counts) == n);
    assert!(inverse(&target, &reversed(&pword), counts) == p);
    let (local_n, local_p) = (ordinary(&b, 2 * k + 2), ordinary(&(&b - 1), 2 * k + 2));
    assert!(local_n == paired(&b, 2 * k + 2) && local_p == paired(&(&b - 1), 2 * k + 2));
    assert!(*local_n.last().unwrap() == target && *local_p.last().unwrap() == target);
    counts.add("local_tail_ordinary_steps", 4 * k + 4);
    counts.add("complete_pairs", 1);
    Row {
        r: big_r,
        weight_bits: bits(w),
        n_bits: bits(&n),
        p_bits: bits(&p),
        secondary_block_length: k,
        n_clock: nclock,
        p_clock: pclock,
        target_bits: bits(&target),
    }
}

#[derive(Serialize, Default)]
struct Maxima {
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    secondary_block_length: u64,
    weight_bits: u64,
}

#[derive(Serialize)]
struct Complete {
    distinct_pure_pairs: usize,
    distinct_weighted_pairs: usize,
    overlap_pairs: usize,
    maxima: Maxima,
    large_rows: Vec<Row>,
    #[serde(rename = "pure_R_interval")]
    pure_r_interval: [u64; 2],
    additional_pure_k: Vec<u64>,
    additional_pure_s: &'static str,
    #[serde(rename = "weighted_R_interval")]
    weighted_r_interval: [u64; 2],
    weighted_k_interval: [u64; 2],
    weighted_h_interval: [u64; 2],
    #[serde(rename = "long_weighted_R")]
    long_weighted_r: [u64; 2],
    long_weighted_k: [u64; 7],
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut pure: BTreeSet<(u64, BigInt)> = BTreeSet::new();
    for big_r in (2..513u64).step_by(2) {
        let k = u64::from(big_r.trailing_zeros());
        let s = big_r >> k;
        if small(&((pow(3, k) * s) % 4)) == 1 {
            pure.insert((big_r, BigInt::one()));
        }
    }
    let additional_pure_k: Vec<u64> = (1..13u64).chain([14]).collect();
    for &k in &additional_pure_k {
        let s = if k % 2 == 1 { 3 } else { 1 };
        pure.insert(((1u64 << k) * s, BigInt::one()));
    }
    let mut weighted: BTreeSet<(u64, BigInt)> = BTreeSet::new();
    for big_r in 1..17u64 {
        for k in 1..17u64 {
            let seed = weight_seed(big_r, k);
            for h in 0..4u64 {
                weighted.insert((big_r, &seed + (int(h) << usize::try_from(k + 5).expect("fits"))));
            }
        }
    }
    let long_weighted_k = [32u64, 64, 128, 256, 512, 1024, 4096];
    for big_r in [1u64, 3] {
        for k in long_weighted_k {
            weighted.insert((big_r, weight_seed(big_r, k)));
        }
    }
    let mut rows = Vec::new();
    let mut maxima = Maxima::default();
    let all: BTreeSet<&(u64, BigInt)> = pure.union(&weighted).collect();
    for &(big_r, ref w) in all {
        let row = full_pair(big_r, w, counts);
        if w.is_one() {
            let k = u64::from(big_r.trailing_zeros());
            assert!(row.secondary_block_length == k);
            assert!(small(&((pow(3, k) * (big_r >> k)) % 4)) == 1);
        }
        maxima.r = maxima.r.max(row.r);
        maxima.n_bits = maxima.n_bits.max(row.n_bits);
        maxima.p_bits = maxima.p_bits.max(row.p_bits);
        maxima.secondary_block_length = maxima.secondary_block_length.max(row.secondary_block_length);
        maxima.weight_bits = maxima.weight_bits.max(row.weight_bits);
        if (w.is_one() && big_r > 512) || row.secondary_block_length >= 128 {
            rows.push(row);
        }
    }
    Complete {
        distinct_pure_pairs: pure.len(),
        distinct_weighted_pairs: weighted.len(),
        overlap_pairs: pure.intersection(&weighted).count(),
        maxima,
        large_rows: rows,
        pure_r_interval: [2, 512],
        additional_pure_k,
        additional_pure_s: "3 if k is odd, 1 if k is even",
        weighted_r_interval: [1, 16],
        weighted_k_interval: [1, 16],
        weighted_h_interval: [0, 3],
        long_weighted_r: [1, 3],
        long_weighted_k,
        scope: "Every distinct pair has complete ordinary, parity-checked shortcut, and inverse replays; source size and meeting clocks are checked. Growing-prefix lower checks are finite observations. No convergence beyond the meetings is claimed.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    r: u64,
    k: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    #[serde(rename = "N_tail_steps")]
    n_tail_steps: u64,
    #[serde(rename = "P_tail_steps")]
    p_tail_steps: u64,
    full_paths_replayed: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<Large>,
    scope: &'static str,
}

fn larger_coordinates(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for k in [16u64, 20] {
        let big_r = 1u64 << k;
        let x = pow(9, big_r);
        let (u, rem) = divmod_pow2(&(&x - 1), k + 3);
        assert!(rem.is_zero() && small(&(&u % 4)) == 1 && small(&((pow(3, k) * &u) % 4)) == 1);
        let n: BigInt = shl(3 * big_r + 1) - 5;
        let p: BigInt = shl(3 * big_r) - 5;
        assert!(BigInt::zero() < p && p < n && &n + 5 == (&p + 5) * 2);
        let numerator: BigInt = pow(3, k) * 9 * &u - 1;
        let (target, rem): (BigInt, BigInt) = (&numerator / 4, &numerator % 4);
        assert!(rem.is_zero());
        assert!(ordinary_end(&(&x * 2 - 5), 2 * k + 8, counts, "larger_tail_steps", 0) == target);
        assert!(ordinary_end(&(&x - 5), 2 * k + 7, counts, "larger_tail_steps", 0) == target);
        rows.push(Large {
            r: big_r,
            k,
            n_bits: bits(&n),
            p_bits: bits(&p),
            n_tail_steps: 2 * k + 8,
            p_tail_steps: 2 * k + 7,
            full_paths_replayed: false,
        });
    }
    Larger {
        rows,
        scope: "Exact source and endpoint coordinates are materialized, but only the tails after the growing prefixes are replayed. Full growing prefixes are not numerically iterated at these exponents.",
    }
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

#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    generic_checks: Generic,
    modular_checks: Modular,
    complete_paths: Complete,
    larger_coordinates: Larger,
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
    axiom_free_roots: [&'static str; 0],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 4],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 6],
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
    let directory = env::temp_dir().join(format!("collatz-double-ladder-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-double-ladder [--lean LEAN] [--threads THREADS]");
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
    assert!(sources.len() == 37 && sources.iter().collect::<BTreeSet<_>>().len() == 37);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let generic = generic_checks(&mut counts);
    println!("Independent replay passed: generic_checks");
    let modular = modular_checks(&mut counts);
    println!("Independent replay passed: modular_checks");
    let complete = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let larger = larger_coordinates(&mut counts);
    println!("Independent replay passed: larger_coordinates");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            generic_checks: generic,
            modular_checks: modular,
            complete_paths: complete,
            larger_coordinates: larger,
        },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, NOTE, PRIOR, HELPER, MODULE_PATH].map(String::from));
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
        axiom_free_roots: [],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For all k,s, 9^(2^k*s)=1+2^(k+3)*u for a natural u with u=s mod4; u is positive for positive s.",
            "For R,w,k,u positive, 9^R*w=1+2^(k+3)*u and 3^k*u=1 mod4, the positive source P=8^R*w-5 is smaller than N=2*8^R*w-5 and C^(5R+2k+7)(P)=C^(5R+2k+8)(N). Such N cannot be a least counterexample.",
            "For pure doubled sources, every odd R is excluded. For R=2^k*s with k,s positive and 3^k*s=1 mod4, the same meeting and exclusion hold.",
            "If a positive-exponent pure doubled source were least, its exponent would have the form R=2^k*s with k>0, s>0 odd, and 3^k*s=3 mod4.",
        ],
        external_dependency: "No external mathematical premise. Lean 4.33.1 and standard libraries; no installation or credential access.",
        finite_scope_limit: "Complete paths, larger short tails, and modular-only examples have separate ranges. Finite checks do not replace the universal kernel proofs. No new convergence theorem is asserted.",
        not_proved: [
            "Exclusion of the opposite secondary exit 3^k*s=3 mod4 for every even exponent in the doubled family.",
            "Exclusion of every 4*8^R-5, or of all positive weighted sources without a residue or exit condition.",
            "Convergence of all members of any new excluded least-source family.",
            "That an arbitrary least counterexample belongs to any covered family.",
            "Earliest meeting, optimal inverse costs, general weighted-prefix minimum, or a uniform inverse budget.",
            "Universal cap/residual estimates, nontrivial-cycle exclusion, divergence exclusion, or the positive-integer Collatz conjecture.",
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weight_seed_solves_its_congruence() {
        for (r, k) in [(1u64, 1u64), (3, 5), (2, 16)] {
            let m = shl(k + 5);
            let w = weight_seed(r, k);
            let unit = modpow(&int(3), &int(k), &int(4));
            assert_eq!(modulo(&(w * pow(9, r)), &m), modulo(&(shl(k + 3) * unit + 1), &m));
        }
    }

    #[test]
    fn v2_counts_trailing_zeros() {
        assert_eq!(v2(&int(48)), 4);
        assert_eq!(v2(&int(7)), 0);
    }
}
