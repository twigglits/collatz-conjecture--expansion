//! Audits bounded inverse locality and the unbounded first-target obstruction: fresh Lean builds of
//! the thirty-one files behind it, exact replays of the anchor inverse trees, the general locality
//! lift, the first-target family and the return ladder, after authenticating the prior record.
//! Kernel proofs, finite integer trees and modular checks of enormous ladder sources keep separate
//! scopes; no universal convergence claim is made. It reproduces the output of the Python script
//! `verify_minimum_inverse_locality.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;

use minimum_inverse_locality::{digest, inverse_tree, ordinary, paired, save, step};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-inverse-locality.rs";
const OUT_DIR: &str = "results/minimum-inverse-locality";
const PRIOR: &str = "results/minimum-negative-cycle/verification.json";
const SOURCE: &str = "lean/MinimumInverseLocality.lean";
const NOTE: &str = "docs/MINIMUM-INVERSE-LOCALITY.md";
const THEOREMS: [&str; 26] = [
    "backtrack_positive", "backtrack_size", "odd_count_bound",
    "inverse_locality", "inverse_lift", "cycle_avoids", "avoids_sound",
    "finite_anchor", "anchor_only_hit", "anchor_minimum", "anchor_slope",
    "precision_factor", "canonical_inverse", "family_attainment",
    "family_lower", "family_exact_minimum", "seven_step_profile",
    "family_first_target", "unbounded_first_target_obstruction",
    "one_residue_powers", "eight_period", "ladder_exponent",
    "ladder_in_family", "ladder_first_target_minimum", "ladder_growth",
    "unbounded_ladder_obstruction",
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

    fn set(&mut self, key: &'static str, n: u64) {
        *self.slot(key) = n;
    }

    fn len_u64(n: usize) -> u64 {
        u64::try_from(n).expect("fits")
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

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

fn lifted(base: &std::collections::HashSet<(BigInt, u64, u64)>, k: u64, q: &BigInt) -> std::collections::HashSet<(BigInt, u64, u64)> {
    base.iter()
        .map(|(p, e, o)| (p + pow(2, e + o) * pow(3, k - o) * q, *e, *o))
        .collect()
}

#[derive(Serialize)]
struct Arrival {
    source: u64,
    clock: u64,
}

#[derive(Serialize)]
struct TreeRow {
    even_budget: u64,
    states: u64,
    maximum_odd_count: u64,
}

#[derive(Serialize)]
struct Anchor {
    positive_source_interval: [u64; 2],
    largest_first_arrival: Arrival,
    anchor_first_arrival: u64,
    unique_857_clock: u64,
    inverse_tree_rows: Vec<TreeRow>,
    scope: &'static str,
}

fn anchor_replay(counts: &mut Counts) -> Anchor {
    let mut rows = Vec::new();
    let mut largest = (0u64, 0u64);
    let target = int(857);
    for p in 1..507u64 {
        let mut n = int(p);
        let mut path = vec![n.clone()];
        while n != BigInt::one() {
            n = step(&n);
            path.push(n.clone());
            assert!(path.len() <= 201);
        }
        assert!(!path.contains(&target));
        let t = Counts::len_u64(path.len() - 1);
        assert!(path == paired(&int(p), t));
        counts.add("anchor_small_sources", 1);
        counts.add("anchor_small_ordinary_steps", t);
        largest = largest.max((t, p));
    }
    let path = ordinary(&int(507), 35);
    assert!(*path.last().unwrap() == BigInt::one() && !path[..path.len() - 1].contains(&BigInt::one()));
    let hits: Vec<usize> = (0..path.len()).filter(|&t| path[t] == target).collect();
    assert!(hits == [7]);
    assert!(path == paired(&int(507), 35));
    counts.set("anchor_source_steps", 35);
    assert!([1u64, 2, 4].iter().all(|&n| [1u64, 2, 4].contains(&u64::try_from(step(&int(n))).unwrap())));
    for r in 0..21u64 {
        let tree = inverse_tree(&target, r);
        let minimum = tree.iter().map(|(p, _, _)| p.clone()).min().unwrap();
        assert!(minimum == int(if r == 0 { 571 } else { 507 }));
        for (p, e, o) in &tree {
            assert!(*p >= int(507) && int(27) * pow(2, e + o) >= int(16) * pow(3, *o));
            assert!(pow(3, *o) * (p + 1) <= pow(2, e + o) * 858);
            assert!(*o < 2 * (e + 10));
        }
        counts.add("anchor_complete_trees", 1);
        counts.add("anchor_tree_states", Counts::len_u64(tree.len()));
        rows.push(TreeRow {
            even_budget: r,
            states: Counts::len_u64(tree.len()),
            maximum_odd_count: tree.iter().map(|(_, _, o)| *o).max().unwrap(),
        });
    }
    Anchor {
        positive_source_interval: [1, 506],
        largest_first_arrival: Arrival { source: largest.1, clock: largest.0 },
        anchor_first_arrival: 35,
        unique_857_clock: 7,
        inverse_tree_rows: rows,
        scope: "All smaller positive sources reach the closed 1,4,2 cycle without visiting 857. This finite all-time avoidance also has an axiom-free kernel certificate and a kernel soundness theorem. Tree samples do not replace the universal anchor theorem.",
    }
}

#[derive(Serialize)]
struct Locality {
    reference_target_interval: [u64; 2],
    even_budgets: [u64; 2],
    q_values: [u64; 2],
    precision: &'static str,
    scope: &'static str,
}

fn locality_replay(counts: &mut Counts) -> Locality {
    for b in 1..129u64 {
        let d = bits(&int(b + 1));
        for r in 0..7u64 {
            let k = 2 * (r + d);
            let base = inverse_tree(&int(b), r);
            for (p, e, o) in &base {
                assert!(*o < k && *o < 2 * (e + d));
                assert!(pow(3, *o) * (p + 1) <= pow(2, e + o) * (b + 1));
            }
            counts.add("general_reference_trees", 1);
            for q in [1u64, 7] {
                let big_b = int(b) + pow(3, k) * q;
                let actual = inverse_tree(&big_b, r);
                assert!(actual == lifted(&base, k, &int(q)));
                for (p, e, o) in &actual {
                    assert!(ordinary(p, e + 2 * o).last().unwrap() == &big_b);
                    counts.add("general_forward_replay_steps", e + 2 * o);
                }
                counts.add("general_lifted_trees", 1);
                counts.add("general_lifted_states", Counts::len_u64(actual.len()));
            }
        }
    }
    Locality {
        reference_target_interval: [1, 128],
        even_budgets: [0, 6],
        q_values: [1, 7],
        precision: "K=2*(r+d), d=(b+1).bit_length()",
        scope: "Complete finite inverse trees are independently enumerated at both endpoints and compared as state sets. All lifted states are forward replayed at their ordinary clocks; no odd-count truncation is imposed.",
    }
}

#[derive(Serialize)]
struct SizeRow {
    r: u64,
    precision: u64,
    q_1_source_bits: u64,
}

#[derive(Serialize)]
struct Family {
    complete_tree_r_interval: [u64; 2],
    tree_q_values: [u64; 4],
    prefix_r_interval: [u64; 2],
    prefix_q_interval: [u64; 2],
    source_size_rows: Vec<SizeRow>,
    scope: &'static str,
}

fn family_replay(counts: &mut Counts) -> Family {
    let b0 = int(857);
    for r in 1..17u64 {
        let k = 2 * (r + 10);
        let base = inverse_tree(&b0, r);
        for q in [0u64, 1, 2, 17] {
            let n = int(507) + int(16) * pow(3, k - 3) * q;
            let b = &b0 + pow(3, k) * q;
            let tree = inverse_tree(&b, r);
            assert!(tree == lifted(&base, k, &int(q)));
            assert!(tree.iter().map(|(p, _, _)| p.clone()).min().unwrap() == n);
            assert!(tree.contains(&(n.clone(), 1, 3)));
            for (p, e, o) in &tree {
                assert!(ordinary(p, e + 2 * o).last().unwrap() == &b);
                counts.add("family_tree_forward_steps", e + 2 * o);
            }
            counts.add("family_complete_trees", 1);
            counts.add("family_tree_states", Counts::len_u64(tree.len()));
        }
    }
    let mut rows = Vec::new();
    for r in 1..65u64 {
        let k = 2 * (r + 10);
        for q in 0..32u64 {
            let v = pow(3, k - 3) * q;
            let n = int(507) + &v * 16;
            let b = int(857) + &v * 27;
            let path = ordinary(&n, 7);
            assert!(path == paired(&n, 7));
            let expected = vec![
                int(507) + &v * 16, int(1522) + &v * 48, int(761) + &v * 24, int(2284) + &v * 72,
                int(1142) + &v * 36, int(571) + &v * 18, int(1714) + &v * 54, int(857) + &v * 27,
            ];
            assert!(path == expected);
            assert!(*path.iter().min().unwrap() == n && *path.last().unwrap() == b);
            let hits: Vec<usize> = (0..path.len()).filter(|&t| &path[t] % 27 == int(20)).collect();
            assert!(hits == [7]);
            counts.add("family_first_target_prefixes", 1);
            counts.add("family_first_target_steps", 7);
        }
        rows.push(SizeRow { r, precision: k, q_1_source_bits: bits(&(int(507) + int(16) * pow(3, k - 3))) });
    }
    Family {
        complete_tree_r_interval: [1, 16],
        tree_q_values: [0, 1, 2, 17],
        prefix_r_interval: [1, 64],
        prefix_q_interval: [0, 31],
        source_size_rows: rows,
        scope: "Exact inverse minima and actual seven-step prefixes are checked separately. These are not computations of global forward minima, nor convergence checks for the infinite families.",
    }
}

#[derive(Serialize)]
struct Ladder {
    #[serde(rename = "materialized_K_interval")]
    materialized_k_interval: [u64; 2],
    materialized_h_interval: [u64; 2],
    modular_r_interval: [u64; 2],
    modular_h_interval: [u64; 2],
    #[serde(rename = "first_nonanchor_R_at_r_1")]
    first_nonanchor_r_at_r_1: u64,
    first_nonanchor_source_bits_at_r_1: u64,
    scope: &'static str,
}

fn ladder_replay(counts: &mut Counts) -> Ladder {
    for k in 0..6u64 {
        for h in 0..5u64 {
            let t = 2 * 3u64.pow(u32::try_from(k).unwrap()) * h;
            let value = pow(8, t);
            let rem: BigInt = (&value - 1) % pow(3, k);
            assert!(rem.is_zero());
            let z: BigInt = (&value - 1) / pow(3, k);
            let big_r = 3 + t;
            let n = pow(8, big_r) - 5;
            let b = int(27) * pow(2, 3 * (big_r - 1) - 1) - 7;
            assert!(n == int(507) + int(512) * pow(3, k) * &z);
            assert!(b == int(857) + int(864) * pow(3, k) * &z);
            assert!(*ordinary(&n, 7).last().unwrap() == b);
            counts.add("materialized_period_identity_checks", 1);
            counts.add("materialized_ladder_prefix_steps", 7);
        }
    }
    let (one, eight, two) = (BigUint::one(), BigUint::from(8u32), BigUint::from(2u32));
    for r in 1..65u64 {
        let k = 2 * (r + 10);
        let modulus = pow(3, k);
        let umod = modulus.magnitude().clone();
        let source_modulus = int(16) * pow(3, k - 3);
        let usource = source_modulus.magnitude().clone();
        for h in 0..65u64 {
            let big_r: BigUint = BigUint::from(3u32) + &umod * 2u32 * h;
            assert!(big_r >= BigUint::from(3u32) && big_r.bit(0) && BigUint::from(h) < big_r);
            let period: BigUint = &umod * 2u32 * h;
            assert!(eight.modpow(&period, &umod) == one);
            let exponent: BigUint = (&big_r - 1u32) * 3u32 - 1u32;
            let m = BigInt::from(two.modpow(&exponent, &umod));
            assert!(modulo(&(int(27) * m - 7), &modulus) == modulo(&int(857), &modulus));
            let p = BigInt::from(eight.modpow(&big_r, &usource));
            assert!(modulo(&(p - 5), &source_modulus) == int(507));
            counts.add("modular_ladder_family_checks", 1);
        }
    }
    let first = 3 + 2 * 3u64.pow(22);
    Ladder {
        materialized_k_interval: [0, 5],
        materialized_h_interval: [0, 4],
        modular_r_interval: [1, 64],
        modular_h_interval: [0, 64],
        first_nonanchor_r_at_r_1: first,
        first_nonanchor_source_bits_at_r_1: 3 * first,
        scope: "The materialized cases check the general period identity and first-target coordinates. Apart from h=0, the actual precision-dependent ladder family is tested only modulo explicit integers, not materialized or numerically traversed. Its all-parameter path and minimum statements are kernel theorems.",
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
            assert!(text.contains("'MinimumInverseLocality.finite_anchor' does not depend on any axioms"));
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
    anchor: Anchor,
    general_locality: Locality,
    first_target_family: Family,
    return_ladder: Ladder,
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
    kernel_scope: [&'static str; 5],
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
    let directory = env::temp_dir().join(format!("collatz-inverse-locality-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-inverse-locality [--lean LEAN] [--threads THREADS]");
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
    assert!(sources.len() == 31 && sources.iter().collect::<BTreeSet<_>>().len() == 31);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let anchor = anchor_replay(&mut counts);
    println!("Independent replay passed: anchor");
    let general_locality = locality_replay(&mut counts);
    println!("Independent replay passed: general_locality");
    let first_target_family = family_replay(&mut counts);
    println!("Independent replay passed: first_target_family");
    let return_ladder = ladder_replay(&mut counts);
    println!("Independent replay passed: return_ladder");
    save(
        out.join("replay.json"),
        &Replay { status: "passed", counts: counts.clone(), anchor, general_locality, first_target_family, return_ladder },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, NOTE, PRIOR].map(String::from));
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
        axiom_free_roots: ["finite_anchor"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "Positive inverse paths satisfy 3^o*(p+1)<=2^(e+o)*(b+1), and o<2*(e+d) when b+1<=2^d.",
            "If K>=2*(r+d), all paths with at most r even inputs at b+3^K*q transfer to b with the exact affine lift. Conversely every reference path with o<=K lifts.",
            "Every positive ordinary predecessor of 857 at most 507 is 507 at clock 7. Every inverse word to 857 has value at least 507 and multiplier at least 16/27.",
            "For r>=1, K=2*(r+10), n=507+16*3^(K-3)*q, and b=857+3^K*q, the exact inverse minimum with even budget r is n. The first residue-20 visit is at ordinary clock 7, with prefix minimum n.",
            "For R=3+2*3^K*h the return-ladder source 8^R-5 belongs to this family. Its first target b_1 has the same exact bounded inverse minimum. Sources are unbounded, and no uniform fixed extra budget suffices at this first visit.",
        ],
        external_dependency: "No external mathematical premise. Pinned Lean 4.33.1 was restored from its official release. The user authorized increased Lean threading; this run records the explicit thread count.",
        finite_scope_limit: "General trees and explicit positive prefixes have stated finite ranges. Enormous ladder sources are modular-only Python checks; their paths and minima are parameterized kernel proofs.",
        not_proved: [
            "Failure of every inverse budget for a single unbounded or exceptional source.",
            "Failure of a fixed extra budget simultaneously at all later visits of these sources.",
            "A source-dependent useful inverse budget at an appropriate visit for every least-counterexample orbit.",
            "Universal convergence, exclusion of all nontrivial cycles or divergence, or the Collatz conjecture.",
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
