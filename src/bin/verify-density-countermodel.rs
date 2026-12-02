//! Exact finite checks of an explicitly altered integer map (not a Collatz counterexample), with
//! the Lean builds of the files behind it. It reproduces the output of the Python script
//! `verify_density_countermodel.py`.
//!
//! It compares orbit-membership with the predicted hits and the density formulas, the inverse
//! parents, the explicit escaping spine and the periodic first-passage laws, all exactly, and
//! re-hashes the files named. The infinite density, passage and packing arguments stay written.

#[path = "../density_countermodel.rs"]
mod density_countermodel;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_fraction::Fraction;
use density_countermodel::{power, spine, spine_index, split_even, split_odd, step};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-density-countermodel.rs";
const OUT_DIR: &str = "results/density-countermodel";
const SOURCE: &str = "lean/DensityCountermodel.lean";
const THEOREMS: [&str; 14] = [
    "even_step", "cycle_one", "cycle_four", "cycle_two", "spine_lower",
    "spine_step", "spine_two_steps", "iterate_add", "iterate_even",
    "iterate_odd", "spine_never_one", "exponent_lower", "spine_unbounded",
    "differs_from_collatz",
];

/// An integer written as a JSON number of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = self.0.to_string().parse().expect("integer literal");
        number.serialize(serializer)
    }
}

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pair(x: &Fraction) -> [Big; 2] {
    [Big(x.numerator().clone()), Big(x.denominator().clone())]
}

fn bit_length(n: &BigInt) -> usize {
    usize::try_from(n.bits()).unwrap()
}

fn shl(k: usize) -> BigInt {
    BigInt::one() << k
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn odd_hits(n: &BigInt, a: &BigInt) -> bool {
    let (c, m) = split_odd(n);
    if [1, 2, 4].iter().any(|x| *a == big(*x)) {
        return c == 3;
    }
    let (v, q) = split_even(a);
    let (d, target) = split_odd(&q);
    if c != d {
        return false;
    }
    let k = bit_length(&target) - 1;
    if v <= 1 {
        let hit = if power(&target) {
            if c == 3 { (&m % &target).is_zero() } else { !(&m % (2u32 * &target)).is_zero() }
        } else {
            &m % shl(k + 1) == target
        };
        return hit && (v == 0 || *n != q);
    }
    let l = if q.is_one() { v - 2 } else { k + v - 1 };
    m > target && &m % shl(l) == target
}

fn predicted_hit(n: &BigInt, a: &BigInt) -> bool {
    let (_, odd) = split_even(n);
    if odd_hits(&odd, a) {
        return true;
    }
    (n % a).is_zero() && power(&(n / a))
}

fn density(a: &BigInt) -> Fraction {
    let (v, q) = split_even(a);
    let (c, m) = split_odd(&q);
    let k = bit_length(&m) - 1;
    if v <= 1 {
        if power(&m) {
            return if c == 3 { fr(1, shl(k + 1)) } else { fr(1, 2) - fr(1, shl(k + 2)) };
        }
        return fr(1, shl(k + 2));
    }
    if q.is_one() {
        return if v == 2 { fr(1, 2) } else { fr(1, shl(v - 1)) };
    }
    fr(1, shl(k + v))
}

fn parents(a: &BigInt) -> Vec<BigInt> {
    let mut out = vec![2u32 * a];
    let (v, q) = split_even(a);
    if v == 0 {
        return out;
    }
    let (c, m) = split_odd(&q);
    let k = bit_length(&m) - 1;
    if v == 1 {
        if power(&m) && c == 3 {
            out.push(8u32 * &m - 3u32);
        } else if power(&m) && c == 1 && m >= BigInt::from(2) {
            out.push(2u32 * &m - 1u32);
        }
    } else if q.is_one() {
        out.push(if v == 2 { BigInt::one() } else { shl(v) + 1u32 });
    } else {
        out.push(4u32 * (shl(k + v - 1) + &m) - c);
    }
    out
}

/// A finite prefix of an orbit, then either the known cycle or the index of the escaping spine.
struct Trace {
    seen: HashSet<BigInt>,
    spine: Option<usize>,
}

fn trace(start: &BigInt) -> Trace {
    let mut n = start.clone();
    let mut seen = HashSet::new();
    while ![1, 2, 4].iter().any(|x| n == big(*x)) {
        assert!(!seen.contains(&n), "unexpected cycle {n}");
        seen.insert(n.clone());
        if let Some(k) = spine_index(&n) {
            return Trace { seen, spine: Some(k) };
        }
        n = step(&n);
        assert!(seen.len() < 10000, "unclassified trajectory");
    }
    seen.extend([big(1), big(2), big(4)]);
    Trace { seen, spine: None }
}

fn trace_hits(data: &Trace, a: &BigInt) -> bool {
    if data.seen.contains(a) {
        return true;
    }
    let Some(k) = data.spine else { return false };
    if let Some(j) = spine_index(a) {
        if j >= k {
            return true;
        }
    }
    if (a % 2u32).is_zero() {
        if let Some(j) = spine_index(&(a / 2u32)) {
            if j >= k + 1 {
                return true;
            }
        }
    }
    false
}

fn passage(start: &BigInt, h: u64) -> Option<BigInt> {
    let mut n = start.clone();
    let mut seen = HashSet::new();
    while !(!(&n % 2u32).is_zero() && n <= big(h)) {
        if spine_index(&n).is_some() {
            return None;
        }
        assert!(!seen.contains(&n));
        seen.insert(n.clone());
        n = step(&n);
        assert!(seen.len() < 10000);
    }
    Some(n)
}

fn passage_formula(n: &BigInt, h: u64) -> Option<BigInt> {
    assert!(!(n % 2u32).is_zero() && *n > big(h));
    let (c, m) = split_odd(n);
    let hh = (big(h) + c) / 4u32;
    let q = shl(bit_length(&hh) - 1);
    let z = &m % (2u32 * &q);
    if z.is_zero() {
        return if c == 1 { None } else { Some(4u32 * &q - 3u32) };
    }
    Some(4u32 * (if z <= hh { z } else { z - &q }) - c)
}

#[derive(Serialize)]
struct DensityRow {
    cutoff: u64,
    targets_checked: usize,
    maximum_density_error: [Big; 2],
    stated_uniform_bound: [Big; 2],
    convergent_source_count: u64,
}

#[derive(Serialize)]
struct PassageRow {
    floor: u64,
    source_scale: u64,
    period: u64,
    total_variation: [Big; 2],
    bound: [Big; 2],
}

#[derive(Serialize)]
struct Replay {
    scope: &'static str,
    counts: Counter,
    density_rows: Vec<DensityRow>,
    passage_rows: Vec<PassageRow>,
    tail_handling: &'static str,
}

fn finite_checks() -> Replay {
    let mut counts = Counter::new();
    for a in 1u64..=512 {
        let target = big(a);
        let actual: Vec<BigInt> = (1..=3 * a).map(big).filter(|n| step(n) == target).collect();
        let mut expected = parents(&target);
        let mut sorted = actual.clone();
        sorted.sort();
        expected.sort();
        assert!(sorted == expected && expected.len() <= 2);
        counts.add("inverse_parent_targets", 1);
        counts.add("inverse_source_steps", 3 * a);
    }
    let mut targets: Vec<BigInt> = (1u64..=1024).map(big).collect();
    targets.extend([20usize, 40, 80].map(spine));
    targets.extend([20usize, 40, 80].map(|k| 2u32 * spine(k)));
    let mut totals = vec![0u64; targets.len()];
    let mut rows = Vec::new();
    for n in 1u64..=8192 {
        let source = big(n);
        let data = trace(&source);
        assert_eq!(data.spine.is_some(), (split_even(&source).1 % 4u32) == BigInt::from(3));
        let mut bands: BTreeMap<usize, u64> = BTreeMap::new();
        for a in &data.seen {
            *bands.entry(bit_length(a) - 1).or_default() += 1;
        }
        if let Some(k) = data.spine {
            let top = bands.keys().next_back().copied().unwrap_or(0);
            for j in k..top + 8 {
                let mut values = vec![spine(j)];
                if j >= k + 1 {
                    values.push(2u32 * spine(j));
                }
                for a in values {
                    if !data.seen.contains(&a) {
                        *bands.entry(bit_length(&a) - 1).or_default() += 1;
                    }
                }
            }
        }
        assert!(*bands.values().max().unwrap() <= 10);
        for (i, a) in targets.iter().enumerate() {
            let observed = trace_hits(&data, a);
            assert!(observed == predicted_hit(&source, a), "{n} {a}");
            totals[i] += u64::from(observed);
            counts.add("trajectory_membership_comparisons", 1);
        }
        counts.add("classified_sources", 1);
        if [64, 512, 8192].contains(&n) {
            let errors: Vec<Fraction> =
                targets.iter().zip(&totals).map(|(a, t)| (fr(*t, n) - density(a)).abs()).collect();
            let bound = fr(8 * bit_length(&source), n);
            let worst = errors.iter().max().unwrap().clone();
            assert!(worst <= bound);
            rows.push(DensityRow {
                cutoff: n,
                targets_checked: targets.len(),
                maximum_density_error: pair(&worst),
                stated_uniform_bound: pair(&bound),
                convergent_source_count: totals[0],
            });
        }
    }
    for a in 1u64..=8192 {
        let target = big(a);
        let d = density(&target);
        assert!(d >= fr(1, 2 * a));
        if ![1, 2, 4].contains(&a) {
            assert!(d == parents(&target).iter().map(density).sum::<Fraction>());
        }
        counts.add("density_formula_targets", 1);
    }
    for k in 0usize..129 {
        let (b, u) = (spine(k), 4u32 * spine(k + 1));
        assert!(step(&b) == 2u32 * spine(k + 1) && step(&step(&b)) == spine(k + 1));
        assert!(density(&u) == fr(1, shl(k + 3)));
        assert!(density(&u) / density(&b) == fr(1, &b - 1u32));
        counts.add("explicit_tail_parameters", 1);
    }
    let mut passage_rows = Vec::new();
    for h in [7u64, 15, 31, 63, 127, 255] {
        let quotient = |c: u64| shl(bit_length(&big((h + c) / 4)));
        let (q1, q3) = (quotient(1), quotient(3));
        let p = 4 * u64::try_from(q1.clone().max(q3)).unwrap();
        let mut law: HashMap<Option<BigInt>, u64> = HashMap::new();
        for residue in (1..p).step_by(2) {
            let n = big(p + residue);
            let mark = passage(&n, h);
            assert!(mark == passage_formula(&n, h));
            *law.entry(mark).or_default() += 1;
            counts.add("passage_formula_residues", 1);
        }
        let mass = p / 2;
        assert!(fr(*law.values().max().unwrap(), mass) <= fr(8, h));
        assert!(fr(law.get(&None).copied().unwrap_or(0), mass) == fr(1, 2 * q1));
        for y in [h + 1, h * h, h * h * h] {
            let mut observed: HashMap<Option<BigInt>, i128> = HashMap::new();
            let (pi, yi) = (i128::from(p), i128::from(y));
            for residue in (1..p).step_by(2) {
                let r = i128::from(residue);
                let weight = (2 * yi - 1 - r).div_euclid(pi) - (yi - 1 - r).div_euclid(pi);
                *observed.entry(passage_formula(&big(p + residue), h)).or_default() += weight;
            }
            let size: i128 = observed.values().sum();
            let keys: BTreeSet<&Option<BigInt>> = observed.keys().chain(law.keys()).collect();
            let tv = keys
                .iter()
                .map(|z| {
                    let o = observed.get(*z).copied().unwrap_or(0);
                    let l = law.get(*z).copied().unwrap_or(0);
                    (fr(o, size) - fr(l, mass)).abs()
                })
                .sum::<Fraction>()
                / Fraction::from_int(2);
            assert!(tv <= fr(4 * h, y));
            for offset in 0..64u64 {
                let n = big(y + u64::from(y % 2 == 0) + 2 * offset);
                assert!(passage(&n, h) == passage_formula(&n, h));
                counts.add("passage_interval_spot_checks", 1);
            }
            passage_rows.push(PassageRow {
                floor: h,
                source_scale: y,
                period: p,
                total_variation: pair(&tv),
                bound: pair(&fr(4 * h, y)),
            });
        }
    }
    Replay {
        scope: "An explicitly altered map; exact finite comparisons do not assert a Collatz counterexample.",
        counts,
        density_rows: rows,
        passage_rows,
        tail_handling: "Known cycle or explicit symbolic escaping spine, not a fuel-based classification.",
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Value,
    returncode: u32,
    reused_verified_build: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
    native_computation_used: bool,
}

/// The matches of the regular expression
/// `^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)` with
/// `re.M`, as (name, axiom list) pairs, found left to right without overlap.
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let (mut blocks, mut i) = (Vec::new(), 0);
    while i <= text.len() {
        let at_line_start = i == 0 || text.as_bytes()[i - 1] == b'\n';
        if at_line_start && text[i..].starts_with('\'') {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(after) = rest.strip_prefix(" depends on axioms:") {
                    let after = after.trim_start();
                    if let Some(body) = after.strip_prefix('[') {
                        if let Some(k) = body.find(']') {
                            blocks.push((name.to_owned(), body[..k].to_owned()));
                            i = text.len() - (body.len() - k - 1);
                            continue;
                        }
                    }
                } else if rest.starts_with(" does not depend on any axioms") {
                    blocks.push((name.to_owned(), String::new()));
                    i = end + 1 + " does not depend on any axioms".len();
                    continue;
                }
            }
        }
        match text[i..].chars().next() {
            Some(c) => i += c.len_utf8(),
            None => break,
        }
    }
    blocks
}

/// A temporary directory removed when dropped, like `tempfile.TemporaryDirectory`.
struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            alphabet[usize::try_from((state >> 33) % 37).unwrap()] as char
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-density-countermodel-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean(cache: Option<&Path>) -> (String, Vec<Build>, Option<String>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let (mut cached, mut cache_hash) = (HashMap::new(), None);
    if let Some(cache) = cache {
        let manifest = cache.join("build-manifest.json");
        let data: Value = serde_json::from_str(&fs::read_to_string(&manifest).unwrap()).unwrap();
        assert!(data["lean_version"] == version.as_str());
        for r in data["builds"].as_array().unwrap() {
            cached.insert(r["source"].as_str().unwrap().to_owned(), r.clone());
        }
        cache_hash = Some(digest(&manifest));
    }
    let mut builds = Vec::new();
    let directory = temp_dir();
    let build = &directory.0;
    for source in ["CollatzContradiction.lean", SOURCE] {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = build.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let reused = cache.is_some() && source == "CollatzContradiction.lean";
        let command;
        if let (true, Some(cache)) = (reused, cache) {
            let old = &cached[source];
            let (old_obj, old_log) = (cache.join(format!("{stem}.olean")), cache.join(format!("{stem}.log")));
            assert!(old["source_sha256"] == digest(&root(source)).as_str(), "{source} source_sha256");
            assert!(old["olean_sha256"] == digest(&old_obj).as_str(), "{source} olean_sha256");
            assert!(old["log_sha256"] == digest(&old_log).as_str(), "{source} log_sha256");
            assert!(old["returncode"] == 0);
            fs::copy(&old_obj, &obj).unwrap();
            fs::write(&log, fs::read_to_string(&old_log).unwrap()).unwrap();
            command = old.get("command").cloned().unwrap_or(Value::Null);
        } else {
            let args = ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()];
            // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
            let result = Command::new("sh")
                .args(["-c", "exec \"$@\" 2>&1", "sh"])
                .args(&args)
                .current_dir(ROOT)
                .env("LEAN_PATH", build)
                .env("LEAN_NUM_THREADS", "1")
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&result.stdout).replace("\r\n", "\n");
            fs::write(&log, &text).unwrap();
            assert!(result.status.success(), "{text}");
            command = Value::from(args.to_vec());
        }
        let output = fs::read_to_string(&log).unwrap();
        for s in ["error:", "warning:", "sorryAx", "ofReduceBool"] {
            assert!(!output.contains(s), "{s} in {source}");
        }
        if source == SOURCE {
            let blocks = axiom_blocks(&output);
            assert!(blocks.len() == THEOREMS.len());
            let names: BTreeSet<&str> = blocks.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("DensityCountermodel.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (name, axioms) in &blocks {
                assert!(
                    axioms.split(',').map(str::trim).filter(|s| !s.is_empty())
                        .all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s)),
                    "{name}"
                );
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            reused_verified_build: reused,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
            native_computation_used: false,
        });
        println!("Lean passed: {source}");
    }
    (version, builds, cache_hash)
}

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(t.as_secs()).unwrap(), t.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00",
        rem / 3600, rem / 60 % 60, rem % 60
    )
}


#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    map_scope: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems: usize,
    reused_build_manifest_sha256: Option<String>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 4],
    python_scope: Replay,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_theorems: usize,
    finite_counts: Counter,
    collatz_status: &'static str,
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let mut cache = None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.strip_prefix("--reuse-build-dir=") {
            Some(dir) => cache = Some(PathBuf::from(dir)),
            None if arg == "--reuse-build-dir" => cache = Some(PathBuf::from(args.next().expect("missing directory"))),
            None => panic!("unrecognised argument {arg}"),
        }
    }
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let (version, builds, cache_hash) = build_lean(cache.as_deref());
    let replay = finite_checks();
    fs::write(root(OUT_DIR).join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = [
        SOURCE, "CollatzContradiction.lean", SELF_PATH,
        "docs/DENSITY-COUNTERMODEL.md", "docs/DENSITY-BRANCH-LEAKAGE.md",
        "results/density-branch-leakage/verification.json", "results/density-countermodel/replay.json",
    ]
    .map(str::to_owned)
    .to_vec();
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let result = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        map_scope: "Explicitly altered odd branch; not ordinary Collatz.",
        lean_version: version,
        builds,
        kernel_theorems: THEOREMS.len(),
        reused_build_manifest_sha256: cache_hash,
        kernel_scope: [
            "Ordinary even halving and the 1,4,2 cycle for the comparison map.",
            "All iterates of the explicit escaping spine, nonarrival at one, and unboundedness.",
            "The comparison map differs from ordinary Collatz at 3.",
        ],
        written_scope: [
            "Complete orbit classification and density formulas for the comparison map.",
            "Target-uniform density convergence and the lower bound r_a >= 1/(2a).",
            "Periodic first-passage laws, small atoms, and sparse orbit values.",
            "Failure of the logarithmic relative branch estimate in this comparison map.",
        ],
        python_scope: replay,
        not_proved: [
            "A counterexample to ordinary positive-integer Collatz.",
            "The required relative branch estimate for ordinary Collatz.",
            "Kernel verification of the infinite density, passage, or packing arguments.",
        ],
        sha256,
    };
    fs::write(root(OUT_DIR).join("verification.json"), pretty(&result) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: result.status,
            kernel_theorems: THEOREMS.len(),
            finite_counts: result.python_scope.counts.clone(),
            collatz_status: "unresolved",
        })
    );
}
