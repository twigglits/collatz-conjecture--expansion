//! Exact finite support for a written joint record-renewal theorem: a fresh Lean build and axiom
//! audit of `lean/RecordRenewal.lean`, the exact joint product laws of successive record waits, the
//! clock bounds, large-source order comparisons, the central strict-record joint transfer checks
//! and the finite conditioning examples. Mixing, renewal probabilities and infinite tails remain
//! written. Finite nonentry is censored, never classified as an infinite actual wait.
//!
//! Reproduces the output of the Python script `verify_record_renewal.py`, which it replaces.

#[path = "../record_renewal.rs"]
mod record_renewal;
#[path = "../record_waiting_law.rs"]
mod record_waiting_law;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use record_renewal::joint_distance;
use record_waiting_law::{CENSORED, COMMIT, DEFAULT_CLOCK, T, central_records, coefficient_model, comb};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-renewal";
const SOURCE: &str = "lean/RecordRenewal.lean";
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

/// The four parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in ["record-waiting-law", "record-correction-tail", "horizon-transfer", "coefficient-stopping"] {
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
    fresh_modules: [&'static str; 3],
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
    assert!(roots.len() == 21);
    let modules = [
        ("CollatzAffine.lean", "CollatzAffine"),
        ("lean/RecordWaitingLaw.lean", "RecordWaitingLaw"),
        ("lean/RecordRenewal.lean", "RecordRenewal"),
    ];
    for (file, _) in modules {
        let contents = text(fs::read(root(file)).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{file} {token}");
        }
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-renewal-");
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
        let body: String = roots.iter().map(|name| format!("#print axioms RecordRenewal.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordRenewal\n{body}")).unwrap();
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
        fresh_modules: ["CollatzAffine", "RecordWaitingLaw", "RecordRenewal"],
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// The times at which a value is strictly below all earlier ones (the first value is time 0).
fn record_times<V: Ord>(values: &[V]) -> Vec<usize> {
    let mut best = &values[0];
    let mut times = Vec::new();
    for (t, value) in values.iter().enumerate().skip(1) {
        if value < best {
            times.push(t);
            best = value;
        }
    }
    times
}

/// The differences between successive record times, the first measured from time 0.
fn gaps(times: &[usize]) -> Vec<i64> {
    let mut previous = 0usize;
    times
        .iter()
        .map(|&t| {
            let gap = i64::try_from(t - previous).expect("small");
            previous = t;
            gap
        })
        .collect()
}

fn pow_u64(base: u64, exponent: u64) -> u64 {
    base.checked_pow(u32::try_from(exponent).expect("small")).expect("no overflow")
}

/// The record times of the coefficient grid `3^j 2^(H-t)` for the parity word `bits`, the grid
/// and the final number of odd steps.
fn coefficient_times(bits: u64, h: u64) -> (Vec<usize>, Vec<u64>, u64) {
    let mut j = 0u64;
    let mut grid = Vec::new();
    for t in 0..=h {
        if t > 0 {
            j += if t == 1 { 1 } else { (bits >> (t - 2)) & 1 };
        }
        grid.push(pow_u64(3, j).checked_mul(pow_u64(2, h - t)).expect("no overflow"));
    }
    (record_times(&grid), grid, j)
}

type Law = BTreeMap<Vec<i64>, Fraction>;

/// Every complete comparison tuple with sum at most `h`, and the censored remainder.
fn product_law(h: u64, r: usize, star: &BTreeMap<u64, Fraction>, later: &BTreeMap<u64, Fraction>) -> Law {
    fn walk(
        prefix: &mut Vec<i64>,
        total: u64,
        probability: &Fraction,
        context: (u64, usize, &BTreeMap<u64, Fraction>, &BTreeMap<u64, Fraction>),
        result: &mut Law,
    ) {
        let (h, r, star, later) = context;
        if prefix.len() == r {
            result.insert(prefix.clone(), probability.clone());
            return;
        }
        let distribution = if prefix.is_empty() { star } else { later };
        for (t, p) in distribution {
            let rest = u64::try_from(r - prefix.len() - 1).expect("small");
            if !p.is_zero() && total + t + rest <= h {
                prefix.push(i64::try_from(*t).expect("small"));
                walk(prefix, total + t, &(probability * p), context, result);
                prefix.pop();
            }
        }
    }
    let mut result = Law::new();
    walk(&mut Vec::new(), 0, &Fraction::one(), (h, r, star, later), &mut result);
    let tail = Fraction::one() - result.values().sum::<Fraction>();
    assert!(!tail.is_negative() && tail <= Fraction::one());
    if !tail.is_zero() {
        result.insert(vec![CENSORED], tail);
    }
    result
}

#[derive(Serialize)]
struct BinaryRow {
    clock: u64,
    record_count: usize,
    tuple_cells: usize,
    censored_mass: String,
}

#[derive(Serialize)]
struct Binary {
    binary_words: u64,
    joint_law_checks: usize,
    exact_tuple_cells: u64,
    record_floor_checks: u64,
    rows: Vec<BinaryRow>,
}

fn binary_renewal_checks(star: &BTreeMap<u64, Fraction>, later: &BTreeMap<u64, Fraction>) -> Binary {
    let mut rows = Vec::new();
    let (mut words, mut cells, mut count_checks) = (0u64, 0u64, 0u64);
    for h in [8u64, 12, 16] {
        let mut records: Vec<BTreeMap<Vec<i64>, u64>> = vec![BTreeMap::new(); 8];
        for bits in 0..pow_u64(2, h - 1) {
            let (times, grid, odd_count) = coefficient_times(bits, h);
            let waits = gaps(&times);
            let mut best = grid[0];
            let mut count = 0u32;
            for t in 1..=usize::try_from(h).expect("small") {
                assert!(grid[t - 1] <= 2 * grid[t]);
                if grid[t] < best {
                    best = grid[t];
                    count += 1;
                }
                assert!(u128::from(grid[0]) <= (1u128 << count) * u128::from(best));
                count_checks += 1;
            }
            if h % 16 == 0 && odd_count <= 9 * (h / 16) {
                assert!(times.len() as u64 > h / 16);
            }
            for (i, observed) in records.iter_mut().enumerate() {
                let r = i + 1;
                let key = if waits.len() >= r { waits[..r].to_vec() } else { vec![CENSORED] };
                *observed.entry(key).or_insert(0) += 1;
            }
            words += 1;
        }
        for (i, observed) in records.iter().enumerate() {
            let r = i + 1;
            let model = product_law(h, r, star, later);
            assert!(observed.keys().eq(model.keys()), "{h} {r}");
            for (key, p) in &model {
                assert!(Fraction::new(observed[key], pow_u64(2, h - 1)) == *p, "{h} {r} {key:?}");
                cells += 1;
            }
            rows.push(BinaryRow {
                clock: h,
                record_count: r,
                tuple_cells: model.len(),
                censored_mass: model.get(&vec![CENSORED]).cloned().unwrap_or_else(Fraction::zero).to_string(),
            });
        }
    }
    Binary { binary_words: words, joint_law_checks: rows.len(), exact_tuple_cells: cells, record_floor_checks: count_checks, rows }
}

/// The smallest multiple of `2^-128` that is at least `q`.
fn upper_dyadic(q: &Fraction) -> Fraction {
    let scale = BigInt::from(1u8) << 128u32;
    let bound = Fraction::new((q * Fraction::from(scale.clone())).ceil(), scale.clone());
    assert!(*q <= bound && bound < q + Fraction::new(1, scale));
    bound
}

#[derive(Serialize)]
struct ClockRow {
    records: usize,
    clock: u64,
    tail: String,
    tail_decimal_illustration: PyFloat,
    bound: String,
    bound_below_one: bool,
}

#[derive(Serialize)]
struct Comparison {
    comparison_clock: u64,
    mgf_parameter: String,
    finite_mgf_upper_dyadic: String,
    infinite_remainder_upper_dyadic: String,
    star_mgf_cap: &'static str,
    later_mgf_cap: String,
    renewal_chernoff_ratio_cap: &'static str,
    rational_binomial_tail_checks: u64,
    joint_clock_convolution_checks: usize,
    clock_rows: Vec<ClockRow>,
    infinite_scope: &'static str,
}

fn comparison_checks(star: &BTreeMap<u64, Fraction>) -> Comparison {
    let (z, r, h0) = (Fraction::new(257, 256), Fraction::new(7, 9), 1024u64);
    let finite: Fraction = star.iter().map(|(t, p)| p * z.pow(i64::try_from(*t).expect("small"))).sum();
    let z8 = z.pow(8);
    let remainder = Fraction::new(3, 4) * &z8 * (&z8 * &r).pow(i64::try_from(h0 / 8).expect("small"))
        / (Fraction::one() - &z8 * &r);
    assert!(&z8 * &r < Fraction::one());
    assert!(&finite + &remainder < Fraction::new(41, 40));
    let (finite_upper, remainder_upper) = (upper_dyadic(&finite), upper_dyadic(&remainder));
    assert!(&finite_upper + &remainder_upper < Fraction::new(41, 40));
    let later_cap = (&z + Fraction::new(41, 40)) / Fraction::from(2i64);
    assert!(later_cap == Fraction::new(2597, 2560));
    assert!(later_cap.pow(4) / z.pow(15) < Fraction::new(999, 1000));
    let mut binomial_checks = 0u64;
    for b in 1..=64u64 {
        let h = 16 * b;
        let mut numerator = BigUint::zero();
        for j in 9 * b..h {
            numerator += comb(h - 1, j);
        }
        let probability = Fraction::new(BigInt::from(numerator), BigInt::from(1u8) << (h - 1));
        let ratio = Fraction::new(BigInt::from(8u8).pow(16), BigInt::from(7u8).pow(7) * BigInt::from(9u8).pow(9));
        let b_exp = i64::try_from(b).expect("small");
        assert!(probability <= Fraction::new(7, 8) * ratio.pow(b_exp));
        assert!(probability < Fraction::new(7, 8) * Fraction::new(9, 10).pow(b_exp));
        binomial_checks += 1;
    }
    // Independent integer convolution of first-passage word counts.
    let hmax = 480usize;
    let mut initial = vec![BigInt::zero(); hmax + 1];
    let mut transition = vec![BigInt::zero(); hmax + 1];
    transition[1] = BigInt::from(1u8);
    for t in 2..=hmax {
        let key = u64::try_from(t).expect("small");
        let a = star.get(&key).cloned().unwrap_or_else(Fraction::zero) * Fraction::from(BigInt::from(1u8) << (t - 1));
        assert!(a.is_integer());
        initial[t] = a.numerator().clone();
        transition[t] = a.numerator().clone();
    }
    let nonzero: Vec<(usize, BigInt)> =
        transition.iter().enumerate().filter(|(_, a)| !a.is_zero()).map(|(t, a)| (t, a.clone())).collect();
    let wanted: BTreeMap<usize, usize> = [1usize, 2, 4, 8, 16, 32].iter().map(|&b| (4 * b + 1, b)).collect();
    let top = *wanted.keys().max().unwrap();
    let mut poly = initial;
    let mut clock_rows = Vec::new();
    for r in 1..=top {
        if let Some(&b) = wanted.get(&r) {
            let h = 15 * b;
            let mut success = BigInt::zero();
            for t in r + 1..=h {
                success += &poly[t] * (BigInt::from(1u8) << (h - t));
            }
            let denominator = BigInt::from(1u8) << (h - 1);
            let tail = Fraction::new(&denominator - success, denominator);
            let bound = Fraction::new(41, 40) * Fraction::new(999, 1000).pow(i64::try_from(b).expect("small"));
            assert!(!tail.is_negative() && tail <= Fraction::one() && tail <= bound);
            clock_rows.push(ClockRow {
                records: r,
                clock: u64::try_from(h).expect("small"),
                tail: tail.to_string(),
                tail_decimal_illustration: PyFloat(tail.to_f64()),
                bound: bound.to_string(),
                bound_below_one: bound < Fraction::one(),
            });
        }
        if r < top {
            let mut next = vec![BigInt::zero(); hmax + 1];
            for s in r + 1..=hmax {
                if poly[s].is_zero() {
                    continue;
                }
                for (t, a) in &nonzero {
                    if s + t > hmax {
                        break;
                    }
                    next[s + t] += &poly[s] * a;
                }
            }
            poly = next;
        }
    }
    Comparison {
        comparison_clock: h0,
        mgf_parameter: z.to_string(),
        finite_mgf_upper_dyadic: finite_upper.to_string(),
        infinite_remainder_upper_dyadic: remainder_upper.to_string(),
        star_mgf_cap: "41/40",
        later_mgf_cap: later_cap.to_string(),
        renewal_chernoff_ratio_cap: "999/1000",
        rational_binomial_tail_checks: binomial_checks,
        joint_clock_convolution_checks: clock_rows.len(),
        clock_rows,
        infinite_scope: "The tail assembly and renewal independence remain written",
    }
}

#[derive(Serialize)]
struct Large {
    actual_sources: u64,
    actual_prefixes: u64,
    pairwise_order_checks: u64,
    record_list_agreements: u64,
    many_record_cases: u64,
    max_clock: u64,
    sources: &'static str,
}

fn actual_large_checks() -> Large {
    let (mut sources, mut pairs, mut prefixes, mut many) = (0u64, 0u64, 0u64, 0u64);
    for h in [8usize, 16, 32, 64, 128] {
        for offset in 0..256u32 {
            let y = BigUint::from(3u8).pow(u32::try_from(h).unwrap()) + 1u8 + offset;
            let mut states = vec![y.clone()];
            let mut counts = vec![0u32];
            for _ in 0..h {
                let last = states.last().unwrap();
                counts.push(counts.last().unwrap() + u32::from(last.bit(0)));
                let next = T(last);
                states.push(next);
            }
            let powers2: Vec<BigUint> = (0..=h).map(|t| BigUint::from(2u8).pow(u32::try_from(t).unwrap())).collect();
            let powers3: Vec<BigUint> = counts.iter().map(|&j| BigUint::from(3u8).pow(j)).collect();
            let grid: Vec<BigUint> = (0..=h).map(|t| &powers3[t] * &powers2[h - t]).collect();
            for s in 0..=h {
                assert!(BigUint::from(3u8).pow(u32::try_from(h - s).unwrap()) < states[s]);
                assert!(y <= &powers2[s] * &states[s]);
                if s > 0 {
                    prefixes += 1;
                }
                for t in s + 1..=h {
                    assert!((states[t] < states[s]) == (&powers3[t] * &powers2[s] < &powers3[s] * &powers2[t]));
                    pairs += 1;
                }
            }
            assert!(record_times(&states) == record_times(&grid));
            if h % 16 == 0 && usize::try_from(counts[h]).unwrap() <= 9 * (h / 16) {
                assert!(record_times(&states).len() > h / 16);
                many += 1;
            }
            sources += 1;
        }
    }
    Large {
        actual_sources: sources,
        actual_prefixes: prefixes,
        pairwise_order_checks: pairs,
        record_list_agreements: sources,
        many_record_cases: many,
        max_clock: 128,
        sources: "256 consecutive starts strictly above 3^H at each horizon; both parities",
    }
}

/// The first `r` record waits of `y` within `h` steps, zeros after reaching one, or censored.
fn actual_vector(y: &BigUint, h: u64, r: usize) -> Vec<i64> {
    if *y == BigUint::from(1u8) {
        return vec![0; r];
    }
    let mut value = y.clone();
    let mut best = y.clone();
    let mut previous_time = 0i64;
    let mut waits = Vec::new();
    for t in 1..=i64::try_from(h).expect("small") {
        value = T(&value);
        if value < best {
            waits.push(t - previous_time);
            best = value.clone();
            previous_time = t;
            if waits.len() == r {
                return waits;
            }
            if value == BigUint::from(1u8) {
                waits.resize(r, 0);
                return waits;
            }
        }
    }
    vec![CENSORED]
}

#[derive(Serialize)]
struct JointCase {
    coarse_depth: u64,
    clock: u64,
    records: usize,
    joint_tv: String,
    fine_tv: String,
    progression_tv: String,
    small_endpoint_mass: String,
}

#[derive(Serialize)]
struct CentralRow {
    depth: u64,
    central_words: u64,
    strict_record_words: u64,
    distinct_record_endpoints: usize,
    joint_checks: Vec<JointCase>,
}

#[derive(Serialize)]
struct Central {
    max_depth: i64,
    central_words: u64,
    strict_record_words: u64,
    canonical_shortcut_steps: u64,
    joint_transfer_checks: u64,
    nonvacuous_vector_agreements: u64,
    rows: Vec<CentralRow>,
}

fn central_checks(max_depth: i64, star: &BTreeMap<u64, Fraction>, later: &BTreeMap<u64, Fraction>) -> Central {
    let mut rows = Vec::new();
    let (mut words, mut strict, mut steps, mut checks, mut margins) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut models: Vec<((u64, usize), Law)> = Vec::new();
    for h in [4u64, 8, 12] {
        for r in [2usize, 3, 4] {
            models.push(((h, r), product_law(h, r, star, later)));
        }
    }
    for n in 2..=u64::try_from(max_depth).unwrap() {
        let (counts_big, nw, ns) = central_records(n);
        let counts: Vec<(u64, u64)> =
            counts_big.iter().map(|(y, c)| (u64::try_from(y).expect("fits"), *c)).collect();
        let total: u64 = counts.iter().map(|(_, c)| c).sum();
        words += nw;
        strict += total;
        steps += ns;
        let vectors: Vec<Vec<Vec<i64>>> = models
            .iter()
            .map(|((h, r), _)| counts_big.iter().map(|(y, _)| actual_vector(y, *h, *r)).collect())
            .collect();
        for (hi, h) in [4u64, 8, 12].into_iter().enumerate() {
            for (k, (y, _)) in counts_big.iter().enumerate() {
                if *y <= BigUint::from(pow_u64(3, h)) {
                    continue;
                }
                let mut value = y.clone();
                let mut bits = 0u64;
                for t in 1..h {
                    value = T(&value);
                    bits |= u64::from(value.bit(0)) << (t - 1);
                }
                let (times, _, _) = coefficient_times(bits, h);
                let waits = gaps(&times);
                for (ri, r) in [2usize, 3, 4].into_iter().enumerate() {
                    let expected = if waits.len() >= r { waits[..r].to_vec() } else { vec![CENSORED] };
                    assert!(vectors[hi * 3 + ri][k] == expected);
                    margins += 1;
                }
            }
        }
        let mut cases = Vec::new();
        let depths: BTreeSet<u64> = [1, n / 2].into_iter().collect();
        for m in depths {
            let modulus = pow_u64(3, m);
            let big_n = pow_u64(3, n - m);
            let mut coarse: BTreeMap<u64, u64> = BTreeMap::new();
            let mut occupied: BTreeMap<u64, u64> = BTreeMap::new();
            for (y, count) in &counts {
                *coarse.entry(y % modulus).or_insert(0) += count;
                *occupied.entry(y % modulus).or_insert(0) += 1;
            }
            let mut fine_num = BigInt::zero();
            for (y, count) in &counts {
                let diff = BigInt::from(big_n) * BigInt::from(*count) - BigInt::from(coarse[&(y % modulus)]);
                fine_num += if diff < BigInt::zero() { -diff } else { diff };
            }
            for (a, count) in &coarse {
                fine_num += BigInt::from(i128::from(big_n) - i128::from(occupied[a])) * BigInt::from(*count);
            }
            let fine = Fraction::new(fine_num, BigInt::from(2u8) * BigInt::from(big_n) * BigInt::from(total));
            for (idx, ((h, r), model)) in models.iter().enumerate() {
                let mut observed: BTreeMap<(u64, Vec<i64>), u64> = BTreeMap::new();
                for ((y, count), vector) in counts.iter().zip(&vectors[idx]) {
                    *observed.entry((y % modulus, vector.clone())).or_insert(0) += count;
                }
                let distance = joint_distance(&observed, total, &coarse, model);
                let big_m = pow_u64(2, h - 1);
                let u = big_n % big_m;
                let delta = Fraction::new(BigInt::from(u) * BigInt::from(big_m - u), BigInt::from(big_m) * BigInt::from(big_n));
                let small_count: u64 = counts.iter().filter(|(y, _)| *y <= pow_u64(3, *h)).map(|(_, c)| c).sum();
                let small = Fraction::new(small_count, total);
                assert!(!distance.is_negative() && distance <= Fraction::one());
                assert!(distance <= &fine + &delta + &small);
                checks += 1;
                cases.push(JointCase {
                    coarse_depth: m,
                    clock: *h,
                    records: *r,
                    joint_tv: distance.to_string(),
                    fine_tv: fine.to_string(),
                    progression_tv: delta.to_string(),
                    small_endpoint_mass: small.to_string(),
                });
            }
        }
        println!("Central depth {n}: {nw} words, {total} strict records, {} joint checks.", cases.len());
        rows.push(CentralRow {
            depth: n,
            central_words: nw,
            strict_record_words: total,
            distinct_record_endpoints: counts.len(),
            joint_checks: cases,
        });
    }
    Central {
        max_depth,
        central_words: words,
        strict_record_words: strict,
        canonical_shortcut_steps: steps,
        joint_transfer_checks: checks,
        nonvacuous_vector_agreements: margins,
        rows,
    }
}

#[derive(Serialize)]
struct RareExample {
    rare_history_mass: String,
    joint_tv: String,
    conditional_tv: &'static str,
}

#[derive(Serialize)]
struct Conditioning {
    finite_conditioning_checks: u64,
    rare_history_examples: Vec<RareExample>,
    scope: &'static str,
}

fn conditioning_checks() -> Conditioning {
    let mut checks = 0u64;
    let mut rows = Vec::new();
    let half = Fraction::new(1, 2);
    for k in 1..=32u32 {
        let p = Fraction::new(1, BigInt::from(1u8) << k);
        let one = Fraction::one();
        let q: [Fraction; 4] = [(&one - &p) / Fraction::from(2i64), (&one - &p) / Fraction::from(2i64), &p / Fraction::from(2i64), &p / Fraction::from(2i64)];
        for fraction in [Fraction::zero(), Fraction::new(1, 8), Fraction::new(1, 4), Fraction::new(1, 2)] {
            let shift = &p * &fraction;
            let mut actual = q.clone();
            actual[2] -= &shift;
            actual[3] += &shift;
            let distance: Fraction = (0..4).map(|i| (&actual[i] - &q[i]).abs()).sum::<Fraction>() / Fraction::from(2i64);
            let conditional: Fraction =
                [2usize, 3].iter().map(|&i| (&actual[i] / &p - &half).abs()).sum::<Fraction>() / Fraction::from(2i64);
            assert!(distance == shift && conditional == fraction);
            assert!(conditional <= Fraction::from(2i64) * &distance / &p);
            checks += 1;
        }
        rows.push(RareExample { rare_history_mass: p.to_string(), joint_tv: (&p / Fraction::from(2i64)).to_string(), conditional_tv: "1/2" });
    }
    Conditioning {
        finite_conditioning_checks: checks,
        rare_history_examples: rows,
        scope: "Abstract probability examples, not Collatz trajectories",
    }
}

#[derive(Serialize)]
struct Finite {
    binary_renewal: Binary,
    comparison_clocks: Comparison,
    large_sources: Large,
    central_records: Central,
    conditioning: Conditioning,
}

#[derive(Serialize)]
struct Summary {
    kernel_roots: usize,
    binary_words: u64,
    joint_product_laws: usize,
    exact_tuple_cells: u64,
    actual_large_sources: u64,
    pairwise_order_checks: u64,
    central_words: u64,
    central_strict_record_words: u64,
    joint_transfer_checks: u64,
    nonvacuous_vector_agreements: u64,
    finite_conditioning_checks: u64,
}

#[derive(Serialize)]
struct Dependencies {
    central_population: [&'static str; 3],
    independent_gap_population: [&'static str; 2],
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: Summary,
    written_claim: &'static str,
    analytic_dependencies: Dependencies,
    not_kernel_formalized: [&'static str; 4],
    not_proved: [&'static str; 4],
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
    let (mut lean, mut threads, mut max_depth) = (None, 16i64, 10i64);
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
    assert!((3..=12).contains(&max_depth));
    fs::create_dir_all(root(OUT)).unwrap();
    let inputs = authenticate();
    let build = kernel(&lean, threads);
    let (_, star, _) = coefficient_model(DEFAULT_CLOCK);
    let mut later: BTreeMap<u64, Fraction> = BTreeMap::new();
    later.insert(1, Fraction::new(1, 2));
    for (t, p) in &star {
        if !p.is_zero() {
            later.insert(*t, p / Fraction::from(2i64));
        }
    }
    let binary = binary_renewal_checks(&star, &later);
    let comparison = comparison_checks(&star);
    let large = actual_large_checks();
    let conditioning = conditioning_checks();
    println!("Kernel, exact renewal factorization, clock bounds and large-source comparisons passed.");
    let central = central_checks(max_depth, &star, &later);
    let summary = Summary {
        kernel_roots: build.roots,
        binary_words: binary.binary_words,
        joint_product_laws: binary.joint_law_checks,
        exact_tuple_cells: binary.exact_tuple_cells,
        actual_large_sources: large.actual_sources,
        pairwise_order_checks: large.pairwise_order_checks,
        central_words: central.central_words,
        central_strict_record_words: central.strict_record_words,
        joint_transfer_checks: central.joint_transfer_checks,
        nonvacuous_vector_agreements: central.nonvacuous_vector_agreements,
        finite_conditioning_checks: conditioning.finite_conditioning_checks,
    };
    let finite = Finite {
        binary_renewal: binary,
        comparison_clocks: comparison,
        large_sources: large,
        central_records: central,
        conditioning,
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let mut files: Vec<String> = [
        "docs/RECORD-RENEWAL.md",
        "lean/RecordRenewal.lean",
        "src/bin/verify-record-renewal.rs",
        "CollatzAffine.lean",
        "lean/RecordWaitingLaw.lean",
        "src/record_waiting_law.rs",
        "docs/RECORD-WAITING-LAW.md",
        "results/record-renewal/axioms.txt",
        "results/record-renewal/finite-checks.json",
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
        finite_summary: summary,
        written_claim: "One shared parity block controls a linear number of successive actual record waits jointly",
        analytic_dependencies: Dependencies {
            central_population: ["Tao mixing", "written joint premise (J)", "written record-density bounds"],
            independent_gap_population: ["Tao mixing", "written record-density bounds"],
        },
        not_kernel_formalized: [
            "Renewal probability factorization",
            "Infinite exponential-moment remainder",
            "Mixing and total-variation assembly",
            "Conditional-history and asymptotic theorems",
        ],
        not_proved: [
            "Vanishing of every actual infinity atom",
            "Fairness after an exponentially rare history",
            "A fresh block after the original linear window",
            "Exclusion of all cycles and divergence",
        ],
        censoring: "Finite nonentry is censored; zeros after reaching one are absorbing marks, not new records",
        commands: [format!("cargo run --release --locked --bin verify-record-renewal -- --threads {threads} --max-depth {max_depth}")],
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
    fn record_times_and_gaps() {
        let times = record_times(&[5u64, 6, 4, 4, 2]);
        assert_eq!(times, vec![2, 4]);
        assert_eq!(gaps(&times), vec![2, 2]);
    }

    #[test]
    fn product_law_is_a_law() {
        let (_, star, _) = coefficient_model(DEFAULT_CLOCK);
        let mut later = BTreeMap::new();
        later.insert(1u64, Fraction::new(1, 2));
        for (t, p) in &star {
            if !p.is_zero() {
                later.insert(*t, p / Fraction::from(2i64));
            }
        }
        let law = product_law(8, 2, &star, &later);
        assert_eq!(law.values().sum::<Fraction>(), Fraction::one());
    }
}
