//! Verifies positive detours lifted from the negative magnitude-17 cycle: fresh Lean builds
//! of the thirty files behind it, exact replays of the cycle lifts, the positive detours, the
//! ternary-lift divisibility and two first-arrival witnesses, after authenticating the prior
//! record. Kernel theorems, explicit positive paths, modular tests at enormous exponents and
//! first-arrival checks keep separate scopes; no range-convergence claim is made. It
//! reproduces the output of the Python script `verify_minimum_negative_cycle.py`.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-negative-cycle.rs";
const PRIOR: &str = "results/minimum-inverse-escape/verification.json";
const NEW_SOURCE: &str = "lean/MinimumNegativeCycle.lean";
const NOTE: &str = "docs/MINIMUM-NEGATIVE-CYCLE.md";
const THEOREMS: [&str; 26] = [
    "cycle_block", "cycle_repeated", "cycle_clock", "meeting_inverse",
    "meeting_clock", "seventeen_gain", "power_gain", "meeting_smaller",
    "least_no_lift", "least_residue_exclusion", "finite_gain_threshold",
    "earlier_cycles_larger", "repeated_gain", "meeting_improvement", "meeting_factor_smaller",
    "cube_divisibility", "ternary_lift", "odd_power_divisibility",
    "ladder_exponent", "ladder_divisibility", "ladder_source_lift",
    "residue_detour", "ladder_escape", "ladder_not_least", "ladder_growth",
    "finite_positive_witness",
];
const AXIOM_FREE: [&str; 3] = ["seventeen_gain", "finite_gain_threshold", "finite_positive_witness"];
const INVERSE_CYCLE: &str = "EEEOOOEOOOO";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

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

/// An exact integer written as a JSON number.
#[derive(Clone)]
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.to_string().parse::<serde_json::Number>().unwrap().serialize(serializer)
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

    fn set(&mut self, key: &'static str, n: u64) {
        *self.slot(key) = n;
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

fn odd(x: &BigInt) -> bool {
    x.magnitude().bit(0)
}

fn collatz(x: &BigInt) -> BigInt {
    if odd(x) { x * 3 + 1 } else { x >> 1usize }
}

fn ordinary(n: &BigInt, t: u64) -> Vec<BigInt> {
    let mut out = vec![n.clone()];
    for _ in 0..t {
        let next = collatz(out.last().unwrap());
        out.push(next);
    }
    out
}

fn paired(n: &BigInt, t: u64) -> Vec<BigInt> {
    let t = usize::try_from(t).unwrap();
    let mut out = vec![n.clone()];
    while out.len() <= t {
        let x = out.last().unwrap().clone();
        if odd(&x) {
            let y: BigInt = &x * 3 + 1;
            out.push(y.clone());
            if out.len() <= t {
                out.push(y >> 1usize);
            }
        } else {
            out.push(x >> 1usize);
        }
    }
    out
}

fn inverse(b: &BigInt, word: &str, counts: &mut Counts) -> BigInt {
    let mut x = b.clone();
    for letter in word.chars() {
        if letter == 'E' {
            x *= 2;
        } else {
            assert!(letter == 'O' && &x % 3 == int(2));
            x = (&x * 2 - 1) / 3;
        }
        assert!(x > BigInt::zero());
        counts.add("positive_inverse_edges", 1);
    }
    x
}

#[derive(Serialize)]
struct CycleLifts {
    negative_shortcut_path: Vec<Big>,
    forward_word: String,
    inverse_word: &'static str,
    q_interval: [u64; 2],
    scope: &'static str,
}

fn cycle_replay(counts: &mut Counts) -> CycleLifts {
    let mut x = BigInt::from(-17);
    let mut signed = vec![Big(x.clone())];
    let mut word = String::new();
    for _ in 0..11 {
        word.push(if odd(&x) { 'O' } else { 'E' });
        x = if odd(&x) { (&x * 3 + 1) >> 1usize } else { &x >> 1usize };
        signed.push(Big(x.clone()));
    }
    assert!(x == BigInt::from(-17) && word.chars().rev().collect::<String>() == INVERSE_CYCLE);
    assert!(word.matches('E').count() == 4 && word.matches('O').count() == 7);
    assert!(*ordinary(&BigInt::from(-17), 18).last().unwrap() == BigInt::from(-17));
    counts.set("negative_shortcut_steps", 11);
    counts.set("negative_ordinary_steps", 18);
    for q in 1..=1024u64 {
        let (p, b) = (int(2048 * q) - 17, int(2187 * q) - 17);
        let path = ordinary(&p, 18);
        assert!(path == paired(&p, 18) && *path.last().unwrap() == b);
        assert!(inverse(&b, INVERSE_CYCLE, counts) == p);
        counts.add("single_block_positive_lifts", 1);
        counts.add("single_block_ordinary_steps", 18);
    }
    CycleLifts {
        negative_shortcut_path: signed,
        forward_word: word,
        inverse_word: INVERSE_CYCLE,
        q_interval: [1, 1024],
        scope: "The negative cycle motivates a word; each listed positive lift is separately replayed with positive values and legal inverse guards.",
    }
}

fn check_detour(k: u64, q: u64, counts: &mut Counts, label: [&'static str; 3]) -> (BigInt, BigInt) {
    let n = pow(3, 7 * k - 1) * q - 6;
    let p = pow(2, 11 * k) * q - 17;
    assert!(k >= 1 && q > 0 && q % 2 == 1 && odd(&n));
    let b = ordinary(&n, 2).last().unwrap().clone();
    let word = format!("E{}", INVERSE_CYCLE.repeat(usize::try_from(k).unwrap()));
    assert!(word.matches('E').count() as u64 == 4 * k + 1 && word.matches('O').count() as u64 == 7 * k);
    assert!(inverse(&b, &word, counts) == p);
    let path = ordinary(&p, 18 * k + 1);
    assert!(path == paired(&p, 18 * k + 1) && *path.last().unwrap() == b);
    assert!((p < n) == (k >= 17) && p != n);
    assert!(&n % 729 == int(723));
    counts.add(label[0], 1);
    counts.add(label[1], 18 * k + 3);
    if p < n {
        counts.add(label[2], 1);
    }
    (n, p)
}

#[derive(Serialize)]
struct LargeRow {
    k: u64,
    q: u64,
    source_bits: u64,
    predecessor_bits: u64,
    ordinary_clock: u64,
}

#[derive(Serialize)]
struct Detours {
    complete_k_interval: [u64; 2],
    complete_odd_q_interval: [u64; 2],
    larger_path_rows: Vec<LargeRow>,
    gain_h_interval: [u64; 2],
    threshold_scope: &'static str,
    gain_scope: &'static str,
}

fn detour_replay(counts: &mut Counts) -> Detours {
    let rectangle = ["rectangle_paths", "rectangle_ordinary_steps", "rectangle_smaller_paths"];
    let large = ["large_paths", "large_ordinary_steps", "large_smaller_paths"];
    for k in 1..65 {
        for q in (1..64).step_by(2) {
            check_detour(k, q, counts, rectangle);
        }
    }
    let mut rows = Vec::new();
    for k in [17, 34, 68, 136, 272] {
        for q in [1, 3, 17] {
            let (n, p) = check_detour(k, q, counts, large);
            rows.push(LargeRow {
                k,
                q,
                source_bits: n.magnitude().bits(),
                predecessor_bits: p.magnitude().bits(),
                ordinary_clock: 18 * k + 1,
            });
        }
    }
    for k in 1..17 {
        assert!(pow(2187, k) + 33 < pow(2048, k) * 3);
        counts.add("threshold_lower_checks", 1);
    }
    assert!(pow(2048, 17) * 3 < pow(2187, 17));
    counts.set("threshold_upper_checks", 1);
    for h in 0..129u64 {
        assert!(pow(3, h) * pow(2048, 17 * h) <= pow(2187, 17 * h));
        let k = 17 * (h + 1);
        for q in [1u64, 3, 17] {
            let n = pow(3, 7 * k - 1) * q - 6;
            let p = pow(2048, k) * q - 17;
            assert!(pow(3, h) * (&p + 17) <= &n + 6);
            assert!(pow(3, h) * &p < n);
            counts.add("improvement_arithmetic_checks", 1);
        }
        counts.add("repeated_gain_arithmetic_checks", 1);
    }
    Detours {
        complete_k_interval: [1, 64],
        complete_odd_q_interval: [1, 63],
        larger_path_rows: rows,
        gain_h_interval: [0, 128],
        threshold_scope: "Seventeen repetitions are sharp for this specific E-plus-cycle word, not for all legal inverse words.",
        gain_scope: "Large-h improvement checks are arithmetic; only the rectangle and listed larger rows replay full positive paths.",
    }
}

#[derive(Serialize)]
struct Ternary {
    materialized_s_interval: [u64; 2],
    modular_s_interval: [u64; 2],
    modular_progression_h_interval: [u64; 2],
    #[serde(rename = "minimum_R")]
    minimum_r: Big,
    minimum_ladder_source_bit_length: Big,
    scope: &'static str,
}

fn divisibility_replay(counts: &mut Counts) -> Ternary {
    // Small exponents are materialized. The enormous family is modular only.
    let three = BigUint::from(3u32);
    let eight = BigUint::from(8u32);
    for s in 0..10u64 {
        let exponent = 3u64.pow(u32::try_from(s).unwrap());
        let value = pow(8, exponent) + 1;
        let rem: BigInt = &value % pow(3, s + 2);
        assert!(rem.is_zero());
        for h in 0..9u64 {
            let modulus = three.pow(u32::try_from(s + 2).unwrap());
            assert!(eight.modpow(&BigUint::from(exponent * (2 * h + 1)), &modulus) == &modulus - 1u32);
            counts.add("small_odd_multiple_checks", 1);
        }
        counts.add("materialized_ternary_lifts", 1);
    }
    for s in 0..257u64 {
        let modulus = three.pow(u32::try_from(s + 2).unwrap());
        assert!(eight.modpow(&three.pow(u32::try_from(s).unwrap()), &modulus) == &modulus - 1u32);
        counts.add("modular_ternary_lifts", 1);
    }
    let big_modulus = three.pow(118);
    for h in 0..1025u64 {
        let r = three.pow(116) * (2 * h + 1);
        assert!(r.bit(0) && r >= three && BigUint::from(h) < r);
        assert!(eight.modpow(&r, &big_modulus) == &big_modulus - 1u32);
        assert!(&r % 162u32 != BigUint::from(85u32));
        // A residue comparison, not materialization of 8**R.
        let m = eight.modpow(&r, &BigUint::from(729u32));
        assert!((m + 724u32) % 729u32 == BigUint::from(723u32));
        counts.add("modular_ladder_progression_checks", 1);
    }
    Ternary {
        materialized_s_interval: [0, 9],
        modular_s_interval: [0, 256],
        modular_progression_h_interval: [0, 1024],
        minimum_r: Big(pow(3, 116)),
        minimum_ladder_source_bit_length: Big(pow(3, 117)),
        scope: "No positive source 8**R-5 from the new progression is materialized or numerically iterated. Its paths for every visit are parameterized kernel theorems. Modular arithmetic checks only the stated divisibility and disjointness from the old progression.",
    }
}

#[derive(Serialize)]
struct ArrivalRow {
    source: Big,
    bits: u64,
    first_arrival: u64,
    peak_bits: u64,
}

#[derive(Serialize)]
struct Arrivals {
    rows: Vec<ArrivalRow>,
    scope: &'static str,
}

fn arrival_replay(counts: &mut Counts) -> Arrivals {
    let mut rows = Vec::new();
    for (n, t) in [(pow(3, 118) - 6, 1247u64), (pow(2, 187) - 17, 1552)] {
        let path = ordinary(&n, t);
        assert!(path == paired(&n, t));
        assert!(*path.last().unwrap() == BigInt::one() && !path[..path.len() - 1].contains(&BigInt::one()));
        counts.add("kernel_arrival_witnesses", 1);
        counts.add("arrival_ordinary_steps", t);
        rows.push(ArrivalRow {
            source: Big(n.clone()),
            bits: n.magnitude().bits(),
            first_arrival: t,
            peak_bits: path.iter().max().unwrap().magnitude().bits(),
        });
    }
    Arrivals {
        rows,
        scope: "Arrival existence is separately kernel checked. First-arrival minimality and peak sizes are Python checks. These are general residue-class examples, not members of the enormous return-ladder progression.",
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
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

fn build_lean(root: &Path, out: &Path, directory: &Path, sources: &[String], lean: &str) -> (String, Vec<Build>) {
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
        let command: Vec<String> = [lean, "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", "1")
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
        if source == NEW_SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let source_text = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
            assert!(!has_forbidden_word(&source_text));
            for theorem in AXIOM_FREE {
                assert!(text.contains(&format!("'{stem}.{theorem}' does not depend on any axioms")));
            }
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        builds.push(Build {
            source: source.clone(),
            source_sha256: digest(&root.join(source)),
            command,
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
    cycle_lifts: CycleLifts,
    positive_detours: Detours,
    ternary_lifts: Ternary,
    kernel_arrivals: Arrivals,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    axiom_free_roots: [&'static str; 3],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 5],
    written_scope: [&'static str; 2],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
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

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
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
    let directory = env::temp_dir().join(format!("collatz-negative-cycle-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The `--lean PATH` option (default `lean`), as argparse reads it.
fn lean_option() -> String {
    let mut lean = "lean".to_string();
    let mut args = env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--lean" {
            lean = args.next().unwrap_or_else(|| std::process::exit(2));
        } else if let Some(v) = a.strip_prefix("--lean=") {
            lean = v.to_string();
        } else {
            eprintln!("usage: verify-minimum-negative-cycle [--lean LEAN]");
            std::process::exit(2);
        }
    }
    lean
}

fn run() {
    let lean = lean_option();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-negative-cycle");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    println!("Authenticated prior hashes: {}", hashes.len());
    let mut sources: Vec<String> = prior["builds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["source"].as_str().unwrap().to_string())
        .collect();
    sources.push(NEW_SOURCE.to_string());
    assert!(sources.len() == 30 && sources.iter().collect::<BTreeSet<_>>().len() == 30);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let cycle_lifts = cycle_replay(&mut counts);
    println!("Independent replay passed: cycle_lifts");
    let positive_detours = detour_replay(&mut counts);
    println!("Independent replay passed: positive_detours");
    let ternary_lifts = divisibility_replay(&mut counts);
    println!("Independent replay passed: ternary_lifts");
    let kernel_arrivals = arrival_replay(&mut counts);
    println!("Independent replay passed: kernel_arrivals");
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        cycle_lifts,
        positive_detours,
        ternary_lifts,
        kernel_arrivals,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, NOTE, PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-negative-cycle/{n}")));
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        axiom_free_roots: AXIOM_FREE,
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For all k,q>0, the inverse word (EEEOOOEOOOO)^k joins 2187^k*q-17 to 2048^k*q-17, with 4k even and 7k odd operations.",
            "For odd n and 2187^k*q=3n+18, prefixing E gives coalescence at ordinary clocks 18k+1 and 2. For k>=17 the positive predecessor is smaller. Earlier k<17 are larger for this specified word.",
            "A least counterexample cannot have 3^118 dividing n+6. For k=17(h+1), the shifted predecessor obeys 3^h*(p+17)<=n+6.",
            "For R=3^116*(2h+1), N=8^R-5 has a smaller predecessor at all return-ladder targets b_i, using i+69 even and 2i+119 odd operations, at ordinary clock 5i+307. Such N is not a least counterexample and the sources are unbounded.",
            "Ternary lifting and odd-multiple divisibility are parameterized kernel proofs. Two explicit positive arrival witnesses use kernel reduction only.",
        ],
        written_scope: [
            "Combining the new progression with the preceding written classification shows that i+3 even operations still have minimum N, whereas i+69 suffice to improve it. The true minimum required budget is not identified.",
            "The general residue-class examples are distinct from the return-ladder family. The minimum bit length 3^117 of the latter is an arithmetic interpretation, not a stored integer trajectory.",
        ],
        external_dependency: "No external mathematical premise. Lean 4.33.1 was downloaded from its official release to /tmp, preserving the repository pin and historical manifests.",
        finite_scope_limit: "All replays have explicit finite ranges. Enormous ladder sources are checked symbolically in Lean and only modularly in Python. First-arrival minimality is Python, separate from kernel arrival existence.",
        not_proved: [
            "Optimal inverse even budget for the new progression.",
            "A fixed extra budget sufficient for every return-ladder source or every least-source orbit.",
            "Universal convergence of the residue class or return-ladder progression.",
            "The cap/residual bounds, exclusion of all nontrivial cycles or divergence, or the full Collatz conjecture.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
