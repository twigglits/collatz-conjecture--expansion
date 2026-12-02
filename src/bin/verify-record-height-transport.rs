//! Finite checks for the written joint odd-record height transport: a fresh Lean build and axiom
//! audit of `lean/RecordHeightTransport.lean`, the quantile bounds, the exact binned progression
//! laws, the replayed actual odd records at large heights, the actual-population transport bounds,
//! the rectangle overlap and the scale/residue dependence witnesses. Finite nonentry is censored,
//! never called infinite.
//!
//! Reproduces the output of the Python script `verify_record_height_transport.py`, which it replaces.

#[path = "../record_height_transport.rs"]
mod record_height_transport;
#[path = "../record_stationarity.rs"]
mod record_stationarity;
#[path = "../record_waiting_law.rs"]
mod record_waiting_law;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, ToPrimitive, Zero};
use record_height_transport::actual_records;
use record_stationarity::{compositions, first_drop};
use record_waiting_law::{CENSORED, COMMIT, central_records};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-height-transport";
const SOURCE: &str = "lean/RecordHeightTransport.lean";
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

/// The five parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in ["record-stationarity", "record-renewal", "record-waiting-law", "record-correction-tail", "horizon-transfer", "coefficient-stopping"] {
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
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    fresh_modules: [&'static str; 5],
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
    assert!(roots.len() == 10);
    let modules = [
        ("CollatzAffine.lean", "CollatzAffine"),
        ("lean/RecordWaitingLaw.lean", "RecordWaitingLaw"),
        ("lean/RecordRenewal.lean", "RecordRenewal"),
        ("lean/RecordStationarity.lean", "RecordStationarity"),
        ("lean/RecordHeightTransport.lean", "RecordHeightTransport"),
    ];
    for (file, _) in modules {
        let contents = text(fs::read(root(file)).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{file} {token}");
        }
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-height-transport-");
        for (file, module) in modules {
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
            if module != "CollatzAffine" {
                assert!(out.trim().is_empty(), "{out}");
            }
        }
        let body: String = roots.iter().map(|name| format!("#print axioms RecordHeightTransport.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordHeightTransport\n{body}")).unwrap();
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
        axioms: Ordered(axioms),
        native_evaluation: false,
        fresh_modules: ["CollatzAffine", "RecordWaitingLaw", "RecordRenewal", "RecordStationarity", "RecordHeightTransport"],
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}


fn big(n: u128) -> BigInt {
    BigInt::from(n)
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn int(n: i64) -> Fraction {
    Fraction::from(n)
}

fn pow_big(base: u8, exponent: u64) -> BigInt {
    BigInt::from(base).pow(u32::try_from(exponent).expect("small"))
}

fn pow_u128(base: u128, exponent: u64) -> u128 {
    base.checked_pow(u32::try_from(exponent).expect("small")).expect("no overflow")
}

/// The inverse of `a` modulo `q` (Python's `pow(a, -1, q)`), by search.
fn inverse(a: u128, q: u128) -> u128 {
    let a = a % q;
    (1..q).find(|x| a * x % q == 1).expect("invertible")
}

#[derive(Serialize)]
struct Quantiles {
    long_class_parameter_cases: u64,
    short_class_parameter_cases: u64,
    rational_quantile_endpoint_checks: u64,
    max_progression_length: i64,
    moduli: [i64; 6],
    fractional_offsets: Vec<String>,
}

fn quantile_checks() -> Quantiles {
    // All values here are below 10^9 in absolute value, so i128 cannot overflow.
    let (mut long_count, mut short_count) = (0u64, 0u64);
    for m in 0..17i128 {
        for q in 0..17i128 {
            for u in 0..=m {
                for r in 0..=u {
                    for h in 0..=q {
                        assert!((q + 1) * (r + m * h) <= (m * q + u) * h + m * (q + 1));
                        assert!((m * q + u) * (h + 1) <= (q + 1) * (r + m * h) + m * (q + 1));
                        long_count += 1;
                    }
                }
                for r in u..=m {
                    for h in 0..q {
                        assert!(q * (r + m * h) <= (m * q + u) * h + m * q);
                        assert!((m * q + u) * (h + 1) <= q * (r + m * h) + m * q);
                        short_count += 1;
                    }
                }
            }
        }
    }
    let offsets = [(0i128, 1i128), (1, 3), (1, 2), (999, 1000)];
    let moduli = [1i64, 2, 4, 8, 32, 128];
    let mut lengths: BTreeSet<i64> = (1..129).collect();
    lengths.extend((0..9u32).map(|i| 3i64.pow(i)));
    let mut endpoints = 0u64;
    for &n in &lengths {
        for &m in &moduli {
            let (q, u) = (n.div_euclid(m), n.rem_euclid(m));
            for r in 0..n.min(m) {
                let k_count = i128::from(q + i64::from(r < u));
                assert!(k_count > 0);
                for h in 0..k_count {
                    let k = i128::from(r) + i128::from(m) * h;
                    assert!(k < i128::from(n));
                    for v in [h, h + 1] {
                        assert!((k_count * k - i128::from(n) * v).abs() <= i128::from(m) * k_count);
                    }
                    for (tn, td) in offsets {
                        for v in [h, h + 1] {
                            assert!(
                                (k_count * (k * td + tn) - i128::from(n) * td * v).abs()
                                    <= (i128::from(m) + 1) * td * k_count
                            );
                            endpoints += 1;
                        }
                    }
                }
            }
        }
    }
    Quantiles {
        long_class_parameter_cases: long_count,
        short_class_parameter_cases: short_count,
        rational_quantile_endpoint_checks: endpoints,
        max_progression_length: *lengths.iter().max().unwrap(),
        moduli,
        fractional_offsets: offsets.iter().map(|&(n, d)| fr(big(n.unsigned_abs()), big(d.unsigned_abs())).to_string()).collect(),
    }
}

#[derive(Serialize)]
struct BinRow {
    length: i64,
    modulus: i64,
    bins: i64,
    offset: String,
    joint_tv: String,
    bound: String,
    bound_below_one: bool,
}

#[derive(Serialize)]
struct Progressions {
    exact_joint_laws: usize,
    informative_bounds: usize,
    rows: Vec<BinRow>,
}

fn progression_bin_checks() -> Progressions {
    let mut rows = Vec::new();
    for n in [1i64, 2, 3, 7, 16, 31, 64, 127, 243, 729, 2187, 6561] {
        for m in [1i64, 2, 4, 8, 32, 128] {
            for (tn, td) in [(0i64, 1i64), (1, 3), (1, 2), (999, 1000)] {
                for j in [1i64, 2, 3, 7, 16] {
                    let mut cells: HashMap<(i64, i64), i64> = HashMap::new();
                    for k in 0..n {
                        let bin = (j * (k * td + tn)).div_euclid(n * td);
                        *cells.entry((k.rem_euclid(m), bin)).or_insert(0) += 1;
                    }
                    assert!(cells.keys().all(|&(_, b)| 0 <= b && b < j));
                    let c = m * j;
                    let mut numerator: i64 = cells.values().map(|&count| (c * count - n).abs()).sum();
                    numerator += (c - i64::try_from(cells.len()).unwrap()) * n;
                    let distance = fr(numerator, 2 * c * n);
                    let u = n % m;
                    let delta = fr(u * (m - u), m * n);
                    let bound = delta + fr(2 * (j + 1) * (m + 1), n);
                    assert!(distance <= bound);
                    let theta = fr(tn, td);
                    rows.push(BinRow {
                        length: n,
                        modulus: m,
                        bins: j,
                        offset: theta.to_string(),
                        joint_tv: distance.to_string(),
                        bound_below_one: bound < Fraction::one(),
                        bound: bound.to_string(),
                    });
                }
            }
        }
    }
    Progressions {
        exact_joint_laws: rows.len(),
        informative_bounds: rows.iter().filter(|r| r.bound_below_one).count(),
        rows,
    }
}

#[derive(Serialize)]
struct LargeHeights {
    large_actual_starts: u64,
    actual_odd_records: u64,
    max_clock: u64,
    affine_identity_checked_at_every_replayed_step: bool,
    eventual_entry_assumed: bool,
}

fn large_height_checks() -> LargeHeights {
    let (mut starts, mut records) = (0u64, 0u64);
    for h in [8u64, 16, 32, 64] {
        let n = h + 2;
        let s = BigInt::from(2) * pow_big(3, n);
        for offset in 0..256u64 {
            let y = BigUint::from(3u8).pow(u32::try_from(h).unwrap()) + 2u8 + BigUint::from(2 * offset);
            let y_int = BigInt::from(y.clone());
            assert!(y_int < s && y_int > pow_big(3, h));
            for (a, k, z, b) in actual_records(&y, h) {
                let lam = fr(pow_big(3, k), BigInt::from(1u8) << a);
                let z = BigInt::from(z);
                let b = BigInt::from(b);
                let v = fr(z.clone(), s.clone()) / &lam;
                let error = fr(b, pow_big(3, k) * &s);
                assert!(&v - fr(y_int.clone(), s.clone()) == error);
                assert!(!error.is_negative() && error <= fr(BigInt::from(h) * (BigInt::from(1u8) << h), BigInt::from(3) * &s));
                let gap = fr(z, s.clone()) - &lam * fr(y_int.clone(), s.clone());
                assert!(!gap.is_negative() && gap <= fr(h, BigInt::from(3) * &s));
                records += 1;
            }
            starts += 1;
        }
    }
    LargeHeights {
        large_actual_starts: starts,
        actual_odd_records: records,
        max_clock: 64,
        affine_identity_checked_at_every_replayed_step: true,
        eventual_entry_assumed: false,
    }
}

/// Python's `Fraction(text)` for the texts of the records: an integer or `a/b`.
fn parse_fraction(s: &str) -> Fraction {
    match s.split_once('/') {
        Some((n, d)) => fr(n.parse::<BigInt>().unwrap(), d.parse::<BigInt>().unwrap()),
        None => Fraction::from(s.parse::<BigInt>().unwrap()),
    }
}

type Tails = BTreeMap<(u64, u64), Fraction>;

fn reused_models() -> (Vec<Fraction>, Fraction, Tails) {
    let read = |path: &str| -> serde_json::Value { serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap() };
    let previous = read("results/record-stationarity/finite-checks.json");
    let kernel = &previous["finite_kernel"];
    assert!(kernel["modulus"] == 27 && kernel["clock_cutoff"] == 48);
    let stationary: Vec<Fraction> =
        kernel["stationary_probabilities"].as_array().unwrap().iter().map(|p| parse_fraction(p.as_str().unwrap())).collect();
    let missing = parse_fraction(kernel["missing_block_mass"].as_str().unwrap());
    assert!(stationary.len() == 27 && stationary.iter().sum::<Fraction>() == Fraction::one());
    assert!(missing > Fraction::zero() && missing < Fraction::one());
    let previous_wait = read("results/record-waiting-law/finite-checks.json");
    let star: BTreeMap<u64, Fraction> = previous_wait["comparison_model"]["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| (row["clock"].as_u64().unwrap(), parse_fraction(row["first_drop_mass"].as_str().unwrap())))
        .collect();
    let mut clocks: BTreeMap<u64, Fraction> = BTreeMap::new();
    let mut cumulative = BigInt::zero();
    for t in 2..13u64 {
        let a = &star[&t] * Fraction::from(BigInt::from(1u8) << (t - 1));
        assert!(a.denominator().is_one());
        cumulative += a.numerator();
        clocks.insert(t, fr(cumulative.clone(), BigInt::from(1u8) << t));
    }
    let mut tails = Tails::new();
    let mut poly: BTreeMap<u64, Fraction> = BTreeMap::from([(0, Fraction::one())]);
    for r in 1..4u64 {
        let mut next: BTreeMap<u64, Fraction> = BTreeMap::new();
        for (s, p) in &poly {
            for (t, q) in &clocks {
                if s + t <= 12 {
                    *next.entry(s + t).or_insert_with(Fraction::zero) += p * q;
                }
            }
        }
        poly = next;
        for h in [4u64, 8, 12] {
            let mass: Fraction = poly.iter().filter(|(t, _)| **t <= h).map(|(_, p)| p).sum();
            tails.insert((r, h), Fraction::one() - mass);
        }
    }
    (stationary, missing, tails)
}

#[derive(Serialize)]
struct PopulationRow {
    depth: u64,
    record_and_residue_depth: u64,
    clock: u64,
    bins: u64,
    observed_cells: usize,
    joint_tv: String,
    fine_lift_tv: String,
    progression_error: String,
    small_endpoint_mass: String,
    model_clock_tail: String,
    height_error: String,
    stationary_truncation_error: String,
    finite_bound: String,
    bound_below_one: bool,
}

#[derive(Serialize)]
struct Population {
    central_words: u64,
    strict_record_words: u64,
    canonical_shortcut_steps: u64,
    joint_transport_checks: usize,
    informative_bounds: usize,
    observed_joint_cells: usize,
    censoring: &'static str,
    rows: Vec<PopulationRow>,
}

fn actual_population_checks(stationary: &[Fraction], missing: &Fraction, tails: &Tails) -> Population {
    let (mut words, mut record_words, mut replay_steps) = (0u64, 0u64, 0u64);
    let mut rows: Vec<PopulationRow> = Vec::new();
    for n in 2..11u64 {
        let (counts, count, steps) = central_records(n);
        let total: u64 = counts.iter().map(|(_, c)| *c).sum();
        words += count;
        record_words += total;
        replay_steps += steps;
        let s = BigInt::from(2) * pow_big(3, n);
        let paths: Vec<Vec<(u64, u64, BigUint, BigUint)>> = counts.iter().map(|(y, _)| actual_records(y, 12)).collect();
        for m in 1..=3.min(n / 2) {
            let (q, big_n) = (pow_big(3, m), pow_big(3, n - m));
            let qu = u64::try_from(&q).unwrap();
            let quint = BigUint::from(qu);
            let residue: Vec<u64> = counts.iter().map(|(y, _)| (y % &quint).to_u64().unwrap()).collect();
            let mut coarse: BTreeMap<u64, u64> = BTreeMap::new();
            let mut occupied: BTreeMap<u64, u64> = BTreeMap::new();
            let mut reference: BTreeMap<u64, Fraction> = BTreeMap::new();
            for (y, p) in stationary.iter().enumerate() {
                *reference.entry(u64::try_from(y).unwrap() % qu).or_insert_with(Fraction::zero) += p;
            }
            for (i, (_, c)) in counts.iter().enumerate() {
                *coarse.entry(residue[i]).or_insert(0) += c;
                *occupied.entry(residue[i]).or_insert(0) += 1;
            }
            let mut fine_num = BigInt::zero();
            for (i, (_, c)) in counts.iter().enumerate() {
                fine_num += BigInt::from((&big_n * BigInt::from(*c) - BigInt::from(coarse[&residue[i]])).magnitude().clone());
            }
            for (a, c) in &coarse {
                fine_num += (&big_n - BigInt::from(occupied[a])) * BigInt::from(*c);
            }
            let fine = fr(fine_num, BigInt::from(2) * &big_n * BigInt::from(total));
            for h in [4u64, 8, 12] {
                let mm = BigInt::from(1u8) << h;
                let u = &big_n % &mm;
                let delta = fr(&u * (&mm - &u), &mm * &big_n);
                let bound_y = BigUint::from(3u8).pow(u32::try_from(h).unwrap());
                let small_sum: u64 = counts.iter().filter(|(y, _)| *y <= bound_y).map(|(_, c)| *c).sum();
                let small = fr(small_sum, total);
                let epsilon = fr(&mm + 1, big_n.clone()) + fr(BigInt::from(h) * &mm, BigInt::from(6) * pow_big(3, n));
                for j in [2u64, 4, 8] {
                    let mut joint: HashMap<(u64, i64, i64), u64> = HashMap::new();
                    for (i, (_, c)) in counts.iter().enumerate() {
                        let path = &paths[i];
                        let (b, z);
                        if path.len() < usize::try_from(m).unwrap() || path[usize::try_from(m).unwrap() - 1].0 > h {
                            b = CENSORED;
                            z = CENSORED;
                        } else {
                            let (a, k, endpoint, _) = &path[usize::try_from(m).unwrap() - 1];
                            let v = fr(BigInt::from(1u8) << *a, 1) * fr(BigInt::from(endpoint.clone()), pow_big(3, *k) * &s);
                            let scaled = BigInt::from(j) * v.numerator() / v.denominator();
                            b = i64::try_from(scaled.min(BigInt::from(j))).unwrap();
                            z = i64::try_from(endpoint % &quint).unwrap();
                        }
                        *joint.entry((residue[i], b, z)).or_insert(0) += c;
                    }
                    let mut overlap = Fraction::zero();
                    for ((a, b, z), c) in &joint {
                        let p = fr(*c, total);
                        let reference_p = if 0 <= *b && *b < i64::try_from(j).unwrap() && *z >= 0 {
                            fr(coarse[a], total * j) * &reference[&u64::try_from(*z).unwrap()]
                        } else {
                            Fraction::zero()
                        };
                        overlap += (&p - &reference_p).abs() - &reference_p;
                    }
                    let distance = (Fraction::one() + overlap) / int(2);
                    let tail = &tails[&(m, h)];
                    let trunc = int(i64::try_from(m).unwrap()) * missing;
                    let bound = &fine + &delta + &small + tail + int(2 * i64::try_from(j + 1).unwrap()) * &epsilon + &trunc;
                    assert!(!distance.is_negative() && distance <= Fraction::one() && distance <= bound);
                    rows.push(PopulationRow {
                        depth: n,
                        record_and_residue_depth: m,
                        clock: h,
                        bins: j,
                        observed_cells: joint.len(),
                        joint_tv: distance.to_string(),
                        fine_lift_tv: fine.to_string(),
                        progression_error: delta.to_string(),
                        small_endpoint_mass: small.to_string(),
                        model_clock_tail: tail.to_string(),
                        height_error: epsilon.to_string(),
                        stationary_truncation_error: trunc.to_string(),
                        bound_below_one: bound < Fraction::one(),
                        finite_bound: bound.to_string(),
                    });
                }
            }
        }
    }
    Population {
        central_words: words,
        strict_record_words: record_words,
        canonical_shortcut_steps: replay_steps,
        joint_transport_checks: rows.len(),
        informative_bounds: rows.iter().filter(|r| r.bound_below_one).count(),
        observed_joint_cells: rows.iter().map(|r| r.observed_cells).sum(),
        censoring: "Missing odd records by the finite clock receive a distinct mark",
        rows,
    }
}

#[derive(Serialize)]
struct Block {
    word: Vec<u64>,
    clock: u64,
    odd_steps: u64,
    real_interval: [String; 2],
    ternary_modulus: u128,
    ternary_center: u128,
}

#[derive(Serialize)]
struct Overlap {
    blocks: Vec<Block>,
    intersection_real_interval: [String; 2],
    intersection_ternary_class: &'static str,
    product_volume: &'static str,
    scope: &'static str,
}

fn overlap_checks() -> Overlap {
    let mut data = Vec::new();
    let mut intervals = Vec::new();
    for word in [vec![2u64], vec![1, 4]] {
        assert!(first_drop(&word));
        let (mut a_total, mut b) = (0u64, BigInt::zero());
        for a in &word {
            b = BigInt::from(3) * b + pow_big(2, a_total);
            a_total += a;
        }
        let k = u64::try_from(word.len()).unwrap();
        let (lo, hi) = (fr(b.clone(), BigInt::from(1u8) << a_total), fr(pow_big(3, k) + &b, BigInt::from(1u8) << a_total));
        let modulus = pow_u128(3, k);
        let center = u128::try_from(b % big(modulus)).unwrap() * inverse(pow_u128(2, a_total), modulus) % modulus;
        assert!(center == 1);
        assert!(fr(pow_big(3, k), BigInt::from(1u8) << a_total) * fr(1, pow_big(3, k)) == fr(1, BigInt::from(1u8) << a_total));
        data.push(Block {
            word: word.clone(),
            clock: a_total,
            odd_steps: k,
            real_interval: [lo.to_string(), hi.to_string()],
            ternary_modulus: modulus,
            ternary_center: center,
        });
        intervals.push((lo, hi));
    }
    let lo = intervals.iter().map(|(l, _)| l.clone()).max().unwrap();
    let hi = intervals.iter().map(|(_, h)| h.clone()).min().unwrap();
    assert!(lo == fr(1, 4) && hi == fr(7, 16) && (&hi - &lo) / int(9) == fr(1, 48));
    Overlap {
        blocks: data,
        intersection_real_interval: [lo.to_string(), hi.to_string()],
        intersection_ternary_class: "1 modulo 9",
        product_volume: "1/48",
        scope: "Images of [0,1) times Z_3; no assertion about an unknown stationary support",
    }
}

#[derive(Serialize)]
struct ScaleRow {
    records: u64,
    scale: String,
    atom_mass: String,
    tv_lower_bound: String,
}

#[derive(Serialize)]
struct Dependence {
    valuation_words: u64,
    complete_record_sequences: u64,
    max_total_clock: u64,
    unique_scale_witnesses: usize,
    residue_two_mass_lower_bound: &'static str,
    rows: Vec<ScaleRow>,
    scope: &'static str,
}

fn scale_dependence_checks() -> Dependence {
    let mut witnesses: BTreeMap<u64, u64> = BTreeMap::new();
    let (mut words, mut sequences) = (0u64, 0u64);
    for total in 1..17u32 {
        for word in compositions(total) {
            let (mut k, mut a_total, mut r) = (0u64, 0u64, 0u64);
            for a in &word {
                k += 1;
                a_total += a;
                if pow_u128(3, k) < pow_u128(2, a_total) {
                    r += 1;
                    k = 0;
                    a_total = 0;
                }
            }
            words += 1;
            if k != 0 {
                continue;
            }
            sequences += 1;
            let length = u64::try_from(word.len()).unwrap();
            let left = pow_u128(3, length).checked_mul(pow_u128(4, r)).expect("no overflow");
            let right = pow_u128(3, r).checked_mul(pow_u128(2, u64::from(total))).expect("no overflow");
            if left == right {
                assert!(word == vec![2u64; usize::try_from(r).unwrap()]);
                *witnesses.entry(r).or_insert(0) += 1;
            }
        }
    }
    assert!(witnesses == (1..9u64).map(|r| (r, 1)).collect::<BTreeMap<_, _>>());
    for x in 0..3u128 {
        assert!((3 * x + 1) * inverse(4, 3) % 3 == 1);
        assert!((3 * x + 1) * inverse(8, 3) % 3 == 2);
    }
    Dependence {
        valuation_words: words,
        complete_record_sequences: sequences,
        max_total_clock: 16,
        unique_scale_witnesses: witnesses.len(),
        residue_two_mass_lower_bound: "1/8",
        rows: (1..9i64)
            .map(|r| ScaleRow {
                records: u64::try_from(r).unwrap(),
                scale: fr(3, 4).pow(r).to_string(),
                atom_mass: fr(1, 4).pow(r).to_string(),
                tv_lower_bound: (fr(1, 4).pow(r) / int(8)).to_string(),
            })
            .collect(),
        scope: "Finite witness checks; general unique-factorization and probability argument is written",
    }
}

#[derive(Serialize)]
struct Reused {
    modulus: u64,
    block_clock_cutoff: u64,
    missing_block_mass: String,
}

#[derive(Serialize)]
struct Finite<'a> {
    quantiles: &'a Quantiles,
    binned_progressions: &'a Progressions,
    large_height_paths: &'a LargeHeights,
    actual_population: &'a Population,
    rectangle_overlap: &'a Overlap,
    scale_residue_dependence: &'a Dependence,
    reused_stationary_model: Reused,
}

#[derive(Serialize)]
struct Summary {
    kernel_roots: usize,
    quantile_parameter_cases: u64,
    rational_quantile_endpoints: u64,
    progression_bin_laws: usize,
    informative_progression_bounds: usize,
    large_actual_starts: u64,
    large_odd_records: u64,
    central_words: u64,
    joint_transport_checks: usize,
    informative_actual_bounds: usize,
    scale_dependence_word_checks: u64,
    unique_scale_witnesses: usize,
    rectangle_overlap_volume: &'static str,
}

#[derive(Serialize)]
struct Context {
    title: &'static str,
    authors: [&'static str; 2],
    url: &'static str,
    #[serde(rename = "use")]
    use_: &'static str,
}

#[derive(Serialize)]
struct Dependencies {
    finite_transport_inequality: [&'static str; 3],
    actual_independent_gap_asymptotics: [&'static str; 2],
    actual_central_asymptotics: [&'static str; 3],
}

#[derive(Serialize)]
struct Report<'a> {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: &'a Summary,
    written_claims: [&'static str; 4],
    analytic_dependencies: Dependencies,
    not_kernel_formalized: [&'static str; 3],
    not_proved: [&'static str; 4],
    external_context: Context,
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

/// Python's `json.dumps(value, indent=2)`: pretty text with every non-ASCII character as `\uXXXX`.
fn pretty<T: Serialize>(value: &T) -> String {
    let text = serde_json::to_string_pretty(value).unwrap();
    let mut out = String::new();
    for c in text.chars() {
        if c.is_ascii() {
            out.push(c);
        } else {
            let mut units = [0u16; 2];
            for unit in c.encode_utf16(&mut units) {
                out.push_str(&format!("\\u{unit:04x}"));
            }
        }
    }
    out
}

fn main() {
    let (mut lean, mut threads) = (None, 16i64);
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
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let inputs = authenticate();
    let build = kernel(&lean, threads);
    let quantiles = quantile_checks();
    let progressions = progression_bin_checks();
    println!("Kernel, quantile bounds and exact progression/bin laws passed.");
    let large = large_height_checks();
    let (stationary, missing, tails) = reused_models();
    let actual = actual_population_checks(&stationary, &missing, &tails);
    let overlap = overlap_checks();
    let dependence = scale_dependence_checks();
    let finite = Finite {
        quantiles: &quantiles,
        binned_progressions: &progressions,
        large_height_paths: &large,
        actual_population: &actual,
        rectangle_overlap: &overlap,
        scale_residue_dependence: &dependence,
        reused_stationary_model: Reused { modulus: 27, block_clock_cutoff: 48, missing_block_mass: missing.to_string() },
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let summary = Summary {
        kernel_roots: build.roots,
        quantile_parameter_cases: quantiles.long_class_parameter_cases + quantiles.short_class_parameter_cases,
        rational_quantile_endpoints: quantiles.rational_quantile_endpoint_checks,
        progression_bin_laws: progressions.exact_joint_laws,
        informative_progression_bounds: progressions.informative_bounds,
        large_actual_starts: large.large_actual_starts,
        large_odd_records: large.actual_odd_records,
        central_words: actual.central_words,
        joint_transport_checks: actual.joint_transport_checks,
        informative_actual_bounds: actual.informative_bounds,
        scale_dependence_word_checks: dependence.valuation_words,
        unique_scale_witnesses: dependence.unique_scale_witnesses,
        rectangle_overlap_volume: "1/48",
    };
    let mut files: Vec<String> = [
        "docs/RECORD-HEIGHT-TRANSPORT.md",
        "lean/RecordHeightTransport.lean",
        "src/bin/verify-record-height-transport.rs",
        "CollatzAffine.lean",
        "lean/RecordWaitingLaw.lean",
        "lean/RecordRenewal.lean",
        "lean/RecordStationarity.lean",
        "src/record_waiting_law.rs",
        "src/record_stationarity.rs",
        "docs/RECORD-RENEWAL.md",
        "docs/RECORD-STATIONARITY.md",
        "docs/RECORD-CORRECTION-TAIL.md",
        "results/record-waiting-law/finite-checks.json",
        "results/record-stationarity/finite-checks.json",
        "results/record-height-transport/axioms.txt",
        "results/record-height-transport/finite-checks.json",
    ]
    .iter()
    .map(|f| f.to_string())
    .collect();
    files.extend(inputs.0.iter().map(|(name, _)| format!("results/{name}/verification.json")));
    let rec = Report {
        status: "passed",
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel: build,
        authenticated_inputs: inputs,
        finite_summary: &summary,
        written_claims: [
            "Joint quantile coupling retaining initial height, coarse address and future bits",
            "Actual odd-record height transport retaining complete future block tuples",
            "Binned height/coarse-residue product approximation at every inverse-power rate",
            "Exact scale/residue independence fails for every finite positive record count",
        ],
        analytic_dependencies: Dependencies {
            finite_transport_inequality: ["Written coupling", "previous all-pairs arithmetic", "written model stationarity"],
            actual_independent_gap_asymptotics: ["Tao mixing", "written record-density results"],
            actual_central_asymptotics: ["Tao mixing", "written premise (J)", "written record-density results"],
        },
        not_kernel_formalized: [
            "Measure coupling and bin-boundary estimate",
            "Infinite probability laws and stationarity",
            "Mixing and asymptotic conclusions",
        ],
        not_proved: [
            "Fresh full canonical law at the new physical height",
            "Independence of physical height and final residue",
            "Joint stationary density or disjoint stationary support",
            "Exclusion of individual infinite waits, all cycles or divergence",
        ],
        external_context: Context {
            title: "Rational self-affine tiles",
            authors: ["Wolfgang Steiner", "J\u{f6}rg M. Thuswaldner"],
            url: "https://www.math.tugraz.at/~tichy/publications/padic.pdf",
            use_: "Literature context only; no tile theorem imported",
        },
        censoring: "Finite nonentry is censored, never classified as infinite",
        commands: [format!("cargo run --release --locked --bin verify-record-height-transport -- --threads {threads}")],
        sha256: Ordered(files.iter().map(|f| (f.clone(), sha(&root(f)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&rec) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Printed {
            status: "passed",
            finite_summary: &summary,
            manifest_entries: files.len(),
            conjecture_status: "unresolved",
        })
    );
}
