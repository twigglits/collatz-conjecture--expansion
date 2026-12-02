//! Exact finite checks for record continuation and censored waiting laws: a fresh Lean build and
//! axiom audit of `lean/RecordWaitingLaw.lean`, the comparison waiting law with its binomial tails,
//! prefix checks for large sources, and the central strict-record words with their censored
//! waiting laws and joint transfer bounds. Mixing and asymptotic probability claims remain written.
//! Finite nonentry is censored and is never classified as an infinite actual waiting time.
//!
//! Reproduces the output of the Python script `verify_record_waiting_law.py`, which it replaces.

#[path = "../record_waiting_law.rs"]
mod record_waiting_law;

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use record_waiting_law::{CENSORED, COMMIT, ComparisonModel, DEFAULT_CLOCK, T, central_records, coefficient_model};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-waiting-law";
const SOURCE: &str = "lean/RecordWaitingLaw.lean";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn sha(path: &Path) -> String {
    hex(&fs::read(path).unwrap())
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

/// The text with the line ends that Python's text mode gives.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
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
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem / 60 % 60, rem % 60)
}

/// A temporary directory removed again when dropped, like `tempfile.TemporaryDirectory`.
struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> TempDir {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let path = env::temp_dir().join(format!("{prefix}{}_{nanos}", std::process::id()));
        fs::create_dir(&path).expect("could not create the temporary directory");
        TempDir(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Python's `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s, re.M)`.
fn axiom_roots(output: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < output.len() {
        let line = &output[at..];
        let mut next = line.find('\n').map_or(output.len(), |i| at + i + 1);
        if let Some(rest) = line.strip_prefix('\'')
            && let Some(end) = rest.find('\'')
            && end > 0
            && let Some(tail) = rest[end + 1..].strip_prefix(' ')
        {
            let name = rest[..end].to_string();
            if let Some(after) = tail.strip_prefix("depends on axioms:") {
                let after = after.trim_start();
                if let Some(inner) = after.strip_prefix('[')
                    && let Some(close) = inner.find(']')
                {
                    found.push((name, inner[..close].to_string()));
                    // The match ends at the closing bracket; scanning goes on from the next line start.
                    let end_of_match = output.len() - inner.len() + close + 1;
                    next = output[end_of_match..].find('\n').map_or(output.len(), |i| end_of_match + i + 1).max(next);
                }
            } else if tail.starts_with("does not depend on any axioms") {
                found.push((name, String::new()));
            }
        }
        at = next;
    }
    found
}

#[derive(Serialize)]
struct Parent {
    manifest_entries: usize,
    record_sha256: String,
}

/// The three parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in ["record-correction-tail", "horizon-transfer", "coefficient-stopping"] {
        let path = root(&format!("results/{name}/verification.json"));
        let p: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        assert!(p["status"] == "passed");
        let pinned = p["sha256"].as_object().expect("sha256 is a map");
        for (file, digest) in pinned {
            assert!(sha(&root(file)) == digest.as_str().unwrap(), "{name} {file}");
        }
        parents.push((name.to_string(), Parent { manifest_entries: pinned.len(), record_sha256: sha(&path) }));
    }
    Ordered(parents)
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    fresh_modules: [&'static str; 2],
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 12);
    for file in ["CollatzAffine.lean", SOURCE] {
        let contents = text(fs::read(root(file)).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{file} {token}");
        }
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-waiting-law-");
        for (file, module) in [("CollatzAffine.lean", "CollatzAffine"), (SOURCE, "RecordWaitingLaw")] {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{module}.olean")))
                .arg(root(file))
                .current_dir(ROOT)
                .env("LEAN_PATH", &tmp.0)
                .output()
                .expect("could not start lean");
            let (out, err) = (text(build.stdout), text(build.stderr));
            assert!(build.status.code() == Some(0) && err.is_empty(), "{out}{err}");
            if module == "RecordWaitingLaw" {
                assert!(out.trim().is_empty(), "{out}");
            }
        }
        let body: String = roots.iter().map(|name| format!("#print axioms RecordWaitingLaw.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordWaitingLaw\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap().to_string();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == short) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((short, used)),
        }
    }
    let names: BTreeSet<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    assert!(names == roots.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: roots.len(),
        fresh_modules: ["CollatzAffine", "RecordWaitingLaw"],
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

#[derive(Serialize)]
struct LargePrefixes {
    actual_sources: u64,
    actual_prefixes: u64,
    max_clock: u64,
    max_source_exceeds_three_to_64: bool,
    uncensored_convergence_claim: bool,
}

fn large_prefix_checks() -> LargePrefixes {
    let two: Vec<BigUint> = (0..=64u32).map(|e| BigUint::from(2u8).pow(e)).collect();
    let three: Vec<BigUint> = (0..=64u32).map(|e| BigUint::from(3u8).pow(e)).collect();
    let (mut starts, mut prefixes) = (0u64, 0u64);
    for h in [4usize, 8, 16, 32, 64] {
        for offset in 0..1024u32 {
            let y = &three[0] * BigUint::from(3u8).pow(u32::try_from(h).unwrap()) + 2u8 + 2u32 * offset;
            let mut z = y.clone();
            let mut j = 0usize;
            let mut b = BigUint::zero();
            let (mut actual, mut coefficient) = (CENSORED, CENSORED);
            for t in 1..=h {
                let bit = z.bit(0);
                b = if bit { &b * 3u8 + &two[t - 1] } else { b };
                j += usize::from(bit);
                z = T(&z);
                assert!((&z << t) == &three[j] * &y + &b);
                assert!(&b + &two[t] <= three[t]);
                assert!((z < y) == (three[j] < two[t]));
                let clock = i64::try_from(t).unwrap();
                if actual == CENSORED && z < y {
                    actual = clock;
                }
                if coefficient == CENSORED && three[j] < two[t] {
                    coefficient = clock;
                }
                prefixes += 1;
            }
            assert!(actual == coefficient);
            starts += 1;
        }
    }
    LargePrefixes {
        actual_sources: starts,
        actual_prefixes: prefixes,
        max_clock: 64,
        max_source_exceeds_three_to_64: true,
        uncensored_convergence_claim: false,
    }
}

/// Total variation distance between an observed count law and an exact model law.
fn finite_law_tv(actual: &BTreeMap<i64, u64>, total: u64, model: &BTreeMap<i64, Fraction>) -> Fraction {
    let keys: BTreeSet<i64> = actual.keys().chain(model.keys()).copied().collect();
    let sum: Fraction = keys
        .iter()
        .map(|k| {
            let seen = Fraction::new(BigInt::from(actual.get(k).copied().unwrap_or(0)), BigInt::from(total));
            (seen - model.get(k).cloned().unwrap_or_else(Fraction::zero)).abs()
        })
        .sum();
    sum / Fraction::from(2i64)
}

#[derive(Serialize)]
struct Transfer {
    coarse_depth: u64,
    future_bits: u64,
    joint_tv: String,
    fine_tv: String,
    progression_tv: String,
}

#[derive(Serialize)]
struct CentralRow {
    n: u64,
    central_words: u64,
    strict_record_words: u64,
    distinct_record_endpoints: usize,
    waiting_cutoff: u64,
    censored_count: u64,
    censored_wait_tv: String,
    censored_wait_tv_decimal_illustration: PyFloat,
    waiting_counts: OrderedMap<u64>,
    transfer_checks: Vec<Transfer>,
}

#[derive(Serialize)]
struct Central {
    max_depth: i64,
    central_words: u64,
    strict_record_words: u64,
    canonical_shortcut_steps: u64,
    joint_transfer_checks: u64,
    censored_wait_transfer_checks: u64,
    nonvacuous_large_endpoint_comparisons: u64,
    censoring_label: i64,
    rows: Vec<CentralRow>,
}

fn add(sum: u128, term: u128) -> u128 {
    sum.checked_add(term).expect("no overflow")
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn central_checks(
    max_n: i64,
    masses: &BTreeMap<u64, Fraction>,
    survival: &BTreeMap<u64, Fraction>,
) -> Central {
    let mut rows = Vec::new();
    let (mut words, mut records, mut steps) = (0u64, 0u64, 0u64);
    let (mut joint_checks, mut waiting_checks, mut margin_checks) = (0u64, 0u64, 0u64);
    for n in 2..=u64::try_from(max_n).unwrap() {
        let (counts_big, nwords, nsteps) = central_records(n);
        let counts: Vec<(u64, u64)> =
            counts_big.iter().map(|(y, c)| (u64::try_from(y).expect("fits"), *c)).collect();
        let count: u64 = counts.iter().map(|(_, c)| c).sum();
        assert!(count > 0);
        words += nwords;
        records += count;
        steps += nsteps;
        let mut future: Vec<u64> = Vec::new();
        let mut waits: Vec<i64> = Vec::new();
        let mut observed: BTreeMap<i64, u64> = BTreeMap::new();
        for (y_big, c) in &counts_big {
            let y = u64::try_from(y_big).expect("fits");
            let mut z = y_big.clone();
            let mut pattern = 0u64;
            let mut stop = if y == 1 { 0 } else { CENSORED };
            for t in 1..=128i64 {
                z = T(&z);
                if t <= 16 {
                    pattern |= u64::from(z.bit(0)) << (t - 1);
                }
                if stop == CENSORED && z < *y_big {
                    stop = t;
                }
                if t >= 16 && stop != CENSORED {
                    break;
                }
            }
            future.push(pattern);
            waits.push(stop);
            *observed.entry(stop).or_insert(0) += c;
            for h in [4u32, 8, 16] {
                if y > 3u64.pow(h) {
                    let mut j = 1u32;
                    let mut hit = CENSORED;
                    for t in 2..=h {
                        j += u32::try_from((pattern >> (t - 2)) & 1).unwrap();
                        if 3u64.pow(j) < 1u64 << t {
                            hit = i64::from(t);
                            break;
                        }
                    }
                    let actual = if 0 <= stop && stop <= i64::from(h) { stop } else { CENSORED };
                    assert!(actual == hit);
                    margin_checks += 1;
                }
            }
        }
        let mut model: BTreeMap<i64, Fraction> = masses
            .iter()
            .filter(|(t, p)| **t <= 128 && !p.is_zero())
            .map(|(t, p)| (i64::try_from(*t).unwrap(), p.clone()))
            .collect();
        model.insert(CENSORED, survival[&128].clone());
        let wait_tv = finite_law_tv(&observed, count, &model);
        let mut transfer_rows = Vec::new();
        let mut depths = vec![1u64, n / 2];
        depths.sort();
        depths.dedup();
        for m in depths {
            let u = 3u64.pow(u32::try_from(m).unwrap());
            let big_n = 3u64.pow(u32::try_from(n - m).unwrap());
            let mut coarse: HashMap<u64, u64> = HashMap::new();
            let mut occupied: HashMap<u64, u64> = HashMap::new();
            for (y, c) in &counts {
                *coarse.entry(y % u).or_insert(0) += c;
                *occupied.entry(y % u).or_insert(0) += 1;
            }
            let mut fine_num = 0u128;
            for (y, c) in &counts {
                fine_num = add(fine_num, mul(u128::from(big_n), u128::from(*c)).abs_diff(u128::from(coarse[&(y % u)])));
            }
            for (a, c) in &coarse {
                fine_num = add(fine_num, mul(u128::from(big_n - occupied[a]), u128::from(*c)));
            }
            let kappa =
                Fraction::new(BigInt::from(fine_num), BigInt::from(mul(mul(2, u128::from(big_n)), u128::from(count))));
            for l in [1u32, 2, 4, 7, 8, 12, 15, 16] {
                let big_m = 1u64 << l;
                let mut joint: HashMap<(u64, u64), u64> = HashMap::new();
                let mut pattern_counts: HashMap<u64, u64> = HashMap::new();
                for ((y, c), pattern) in counts.iter().zip(&future) {
                    *joint.entry((y % u, pattern & (big_m - 1))).or_insert(0) += c;
                }
                for (a, _) in joint.keys() {
                    *pattern_counts.entry(*a).or_insert(0) += 1;
                }
                let mut num = 0u128;
                for ((a, _), c) in &joint {
                    num = add(num, mul(u128::from(big_m), u128::from(*c)).abs_diff(u128::from(coarse[a])));
                }
                for (a, c) in &coarse {
                    num = add(num, mul(u128::from(big_m - pattern_counts[a]), u128::from(*c)));
                }
                let tv = Fraction::new(
                    BigInt::from(num),
                    BigInt::from(mul(mul(2, u128::from(big_m)), u128::from(count))),
                );
                let remainder = big_n % big_m;
                let delta = Fraction::new(
                    BigInt::from(mul(u128::from(remainder), u128::from(big_m - remainder))),
                    BigInt::from(mul(u128::from(big_m), u128::from(big_n))),
                );
                assert!(tv <= &kappa + &delta);
                joint_checks += 1;
                transfer_rows.push(Transfer {
                    coarse_depth: m,
                    future_bits: u64::from(l),
                    joint_tv: tv.to_string(),
                    fine_tv: kappa.to_string(),
                    progression_tv: delta.to_string(),
                });
                if l == 7 || l == 15 {
                    let h = l + 1;
                    let mut actual: BTreeMap<i64, u64> = BTreeMap::new();
                    for ((_, c), wait) in counts.iter().zip(&waits) {
                        let key = if 0 <= *wait && *wait <= i64::from(h) { *wait } else { CENSORED };
                        *actual.entry(key).or_insert(0) += c;
                    }
                    let mut comparison: BTreeMap<i64, Fraction> = masses
                        .iter()
                        .filter(|(t, p)| **t <= u64::from(h) && !p.is_zero())
                        .map(|(t, p)| (i64::try_from(*t).unwrap(), p.clone()))
                        .collect();
                    comparison.insert(CENSORED, survival[&u64::from(h)].clone());
                    let small_count: u64 = counts.iter().filter(|(y, _)| *y <= 3u64.pow(h)).map(|(_, c)| c).sum();
                    let small = Fraction::new(BigInt::from(small_count), BigInt::from(count));
                    let d = finite_law_tv(&actual, count, &comparison);
                    assert!(d <= &kappa + &delta + small);
                    waiting_checks += 1;
                }
            }
        }
        let mut waiting_counts = OrderedMap::new();
        for (k, v) in &observed {
            waiting_counts.insert(&k.to_string(), *v);
        }
        rows.push(CentralRow {
            n,
            central_words: nwords,
            strict_record_words: count,
            distinct_record_endpoints: counts.len(),
            waiting_cutoff: 128,
            censored_count: observed.get(&CENSORED).copied().unwrap_or(0),
            censored_wait_tv_decimal_illustration: PyFloat(wait_tv.to_f64()),
            censored_wait_tv: wait_tv.to_string(),
            waiting_counts,
            transfer_checks: transfer_rows,
        });
    }
    Central {
        max_depth: max_n,
        central_words: words,
        strict_record_words: records,
        canonical_shortcut_steps: steps,
        joint_transfer_checks: joint_checks,
        censored_wait_transfer_checks: waiting_checks,
        nonvacuous_large_endpoint_comparisons: margin_checks,
        censoring_label: CENSORED,
        rows,
    }
}

#[derive(Serialize)]
struct Finite {
    comparison_model: ComparisonModel,
    large_prefixes: LargePrefixes,
    central_records: Central,
}

#[derive(Serialize)]
struct Summary {
    central_words: u64,
    strict_record_words: u64,
    canonical_shortcut_steps: u64,
    joint_transfer_checks: u64,
    censored_wait_transfer_checks: u64,
    nonvacuous_large_endpoint_comparisons: u64,
    kernel_roots: usize,
    comparison_clock: u64,
    comparison_tail_checks: u64,
    independent_binary_words: u64,
    large_sources: u64,
    large_source_prefixes: u64,
}

#[derive(Serialize)]
struct Dependencies {
    independent_gap_population: [&'static str; 2],
    central_population: [&'static str; 3],
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: Summary,
    written_conditional_claim: &'static str,
    analytic_dependencies: Dependencies,
    comparison_mean_enclosure: [&'static str; 2],
    not_kernel_formalized: [&'static str; 4],
    not_proved: [&'static str; 5],
    censoring: &'static str,
    commands: [String; 1],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Printed<'a> {
    status: &'static str,
    finite_summary: &'a Summary,
    manifest_entries: usize,
    conjecture_status: &'static str,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads, mut max_depth) = (None, 16i64, 12i64);
    let mut args = env::args().skip(1);
    let number = |v: String, name: &str| -> i64 { v.parse().unwrap_or_else(|_| panic!("{name} needs an integer")) };
    while let Some(arg) = args.next() {
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| panic!("{name} needs a value"));
        match name.as_str() {
            "--lean" => lean = Some(value()),
            "--threads" => threads = number(value(), "--threads"),
            "--max-depth" => max_depth = number(value(), "--max-depth"),
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    assert!((3..=14).contains(&max_depth));
    fs::create_dir_all(root(OUT)).unwrap();
    let parents = authenticate();
    let build = kernel(&lean, threads);
    let (model, masses, survival) = coefficient_model(DEFAULT_CLOCK);
    let prefixes = large_prefix_checks();
    println!("Kernel, comparison waiting law and large-source prefix checks passed.");
    let central = central_checks(max_depth, &masses, &survival);
    let summary = Summary {
        central_words: central.central_words,
        strict_record_words: central.strict_record_words,
        canonical_shortcut_steps: central.canonical_shortcut_steps,
        joint_transfer_checks: central.joint_transfer_checks,
        censored_wait_transfer_checks: central.censored_wait_transfer_checks,
        nonvacuous_large_endpoint_comparisons: central.nonvacuous_large_endpoint_comparisons,
        kernel_roots: build.roots,
        comparison_clock: model.clock,
        comparison_tail_checks: model.rational_tail_checks,
        independent_binary_words: model.independent_binary_words,
        large_sources: prefixes.actual_sources,
        large_source_prefixes: prefixes.actual_prefixes,
    };
    let finite = Finite { comparison_model: model, large_prefixes: prefixes, central_records: central };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let mut files: Vec<String> = [
        "docs/RECORD-WAITING-LAW.md",
        "lean/RecordWaitingLaw.lean",
        "CollatzAffine.lean",
        "src/bin/verify-record-waiting-law.rs",
        "results/record-waiting-law/axioms.txt",
        "results/record-waiting-law/finite-checks.json",
        "docs/RECORD-CORRECTION-TAIL.md",
        "docs/PROFINITE-ERGODICITY.md",
        "docs/INTEGER-HORIZON-TRANSITION.md",
    ]
    .iter()
    .map(|f| f.to_string())
    .collect();
    files.extend(parents.0.iter().map(|(name, _)| format!("results/{name}/verification.json")));
    let rec = Report {
        status: "passed",
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel: build,
        authenticated_inputs: parents,
        finite_summary: summary,
        written_conditional_claim: "The next-record waiting distribution in the specified record populations converges in TV to the fair-parity first-descent law with all inverse-power rates",
        analytic_dependencies: Dependencies {
            independent_gap_population: ["Tao fine-scale mixing", "written record-density analysis"],
            central_population: [
                "Tao fine-scale mixing",
                "written joint fixed-total premise (J)",
                "written record-density analysis",
            ],
        },
        comparison_mean_enclosure: ["5.98530370437", "5.98530370438"],
        not_kernel_formalized: [
            "Probability pushforwards and TV assembly",
            "Mixing inputs and density limits",
            "Bernoulli exponential Markov bound and infinite tail sum",
            "Asymptotic waiting law and truncated moments",
        ],
        not_proved: [
            "Every record has a successor",
            "Vanishing of each actual infinity atom",
            "Finiteness of untruncated actual waiting moments",
            "Independence from the full history",
            "Exclusion of all positive cycles or divergent orbits",
        ],
        censoring: "Finite nonentry is censored, never labeled infinite",
        commands: [format!("cargo run --release --locked --bin verify-record-waiting-law -- --threads {threads} --max-depth {max_depth}")],
        sha256: Ordered(files.iter().map(|f| (f.clone(), sha(&root(f)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&rec) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Printed {
            status: "passed",
            finite_summary: &rec.finite_summary,
            manifest_entries: files.len(),
            conjecture_status: "unresolved",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn law_distance_of_equal_laws_is_zero() {
        let mut actual = BTreeMap::new();
        actual.insert(CENSORED, 1u64);
        actual.insert(2, 1);
        let mut model = BTreeMap::new();
        model.insert(CENSORED, Fraction::new(1, 2));
        model.insert(2, Fraction::new(1, 2));
        assert!(finite_law_tv(&actual, 2, &model).is_zero());
        model.insert(2, Fraction::new(1, 4));
        assert_eq!(finite_law_tv(&actual, 2, &model).to_string(), "1/8");
    }
}
