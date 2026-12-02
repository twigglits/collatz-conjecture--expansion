//! Finite checks for the written stationary odd-record law: a fresh Lean build and axiom audit of
//! `lean/RecordStationarity.lean`, the maximum-split convolution over valuation words, the exact
//! stationary block kernel, the depth-256 renewal comparison and the actual central-word
//! continuation and joint forgetting bounds. Every finite missing hit is censored, not called
//! infinite.
//!
//! Reproduces the output of the Python script `verify_record_stationarity.py`, which it replaces.

#[path = "../record_renewal.rs"]
mod record_renewal;
#[path = "../record_stationarity.rs"]
mod record_stationarity;
#[path = "../record_waiting_law.rs"]
mod record_waiting_law;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use record_renewal::joint_distance;
use record_stationarity::{compositions, first_drop};
use record_waiting_law::{CENSORED, COMMIT, T, central_records, coefficient_model, comb};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-stationarity";
const SOURCE: &str = "lean/RecordStationarity.lean";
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
    for name in ["record-renewal", "record-waiting-law", "record-correction-tail", "horizon-transfer", "coefficient-stopping"] {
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
    fresh_modules: [&'static str; 4],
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
    assert!(roots.len() == 14);
    let modules = [
        ("CollatzAffine.lean", "CollatzAffine"),
        ("lean/RecordWaitingLaw.lean", "RecordWaitingLaw"),
        ("lean/RecordRenewal.lean", "RecordRenewal"),
        ("lean/RecordStationarity.lean", "RecordStationarity"),
    ];
    for (file, _) in modules {
        let contents = text(fs::read(root(file)).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{file} {token}");
        }
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-stationarity-");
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
        let body: String = roots.iter().map(|name| format!("#print axioms RecordStationarity.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordStationarity\n{body}")).unwrap();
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
        fresh_modules: ["CollatzAffine", "RecordWaitingLaw", "RecordRenewal", "RecordStationarity"],
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

fn pow_u128(base: u128, exponent: u64) -> u128 {
    base.checked_pow(u32::try_from(exponent).expect("small")).expect("no overflow")
}

/// `base^exponent mod q`.
fn pow_mod(base: u128, exponent: u64, q: u128) -> u128 {
    (0..exponent).fold(1 % q, |acc, _| acc.checked_mul(base).expect("no overflow") % q)
}

/// The inverse of `a` modulo `q` (Python's `pow(a, -1, q)`), by search.
fn inverse(a: u128, q: u128) -> u128 {
    let a = a % q;
    (1..q).find(|x| a * x % q == 1).expect("invertible")
}

fn big(n: u128) -> BigInt {
    BigInt::from(n)
}

/// The multipliers `3^i / 2^(a_1+...+a_i)` of the word and the sum of the multipliers over 3.
fn outer_data(word: &[u64]) -> (Vec<Fraction>, Fraction) {
    let mut total = 0u64;
    let mut correction = Fraction::zero();
    let mut multipliers = Vec::new();
    for (i, a) in word.iter().enumerate() {
        total += a;
        let multiplier = Fraction::new(BigInt::from(3u8).pow(u32::try_from(i + 1).unwrap()), BigInt::from(1u8) << total);
        correction += &multiplier / Fraction::from(3i64);
        multipliers.push(multiplier);
    }
    (multipliers, correction)
}

#[derive(Serialize)]
struct WordSplits {
    valuation_words: u64,
    maximum_splits: u64,
    retained_total_residue_cells: usize,
    convolution_pairs: u64,
    max_total: u64,
    modulus: u64,
}

fn finite_word_checks(t_max: u64, m: u32) -> WordSplits {
    let q = 3u128.pow(m);
    let mut records: HashMap<(u64, u64, u64), u64> = HashMap::new();
    records.insert((0, 0, 0), 1);
    let mut blocks: HashMap<(u64, u64, u64), u64> = HashMap::new();
    let (mut words, mut splits) = (0u64, 0u64);
    for total in 1..=t_max {
        for word in compositions(u32::try_from(total).unwrap()) {
            let n = word.len();
            let (multipliers, correction) = outer_data(&word);
            if multipliers.iter().all(|v| *v < Fraction::one()) {
                let numerator = u128::try_from(correction.numerator() % big(q)).expect("positive");
                let denominator = u128::try_from(correction.denominator() % big(q)).expect("positive");
                let residue = u64::try_from(numerator * inverse(denominator, q) % q).unwrap();
                *records.entry((u64::try_from(n).unwrap(), total, residue)).or_insert(0) += 1;
                let mut k = 0;
                for (i, v) in multipliers.iter().enumerate() {
                    if *v > multipliers[k] {
                        k = i;
                    }
                }
                let k = k + 1;
                assert!(multipliers.iter().filter(|v| **v == multipliers[k - 1]).count() == 1);
                let block: Vec<u64> = word[..k].iter().rev().copied().collect();
                let tail = &word[k..];
                assert!(first_drop(&block));
                let (tail_multipliers, tail_correction) = outer_data(tail);
                assert!(tail_multipliers.iter().all(|v| *v < Fraction::one()));
                let (_, prefix_correction) = outer_data(&word[..k]);
                assert!(correction == prefix_correction + &multipliers[k - 1] * tail_correction);
                splits += 1;
            }
            if first_drop(&word) {
                let (mut b, mut t) = (0u128, 0u64);
                for a in &word {
                    b = (3 * b + (pow_u128(2, t) % q)) % q;
                    t += a;
                }
                *blocks.entry((u64::try_from(n).unwrap(), total, u64::try_from(b).unwrap())).or_insert(0) += 1;
            }
            words += 1;
        }
    }
    let mut tails_by_total: HashMap<u64, Vec<(u64, u64, u64)>> = HashMap::new();
    for (&(n, t, residue), &count) in &records {
        tails_by_total.entry(t).or_default().push((n, residue, count));
    }
    let mut convolution: HashMap<(u64, u64, u64), u64> = HashMap::new();
    let mut pairs = 0u64;
    for (&(k, u, b), &count) in &blocks {
        let inv = inverse(pow_mod(2, u, q), q);
        for t in 0..=(t_max - u) {
            if let Some(tails) = tails_by_total.get(&t) {
                for &(n, residue, number) in tails {
                    let cell = (pow_u128(3, k) * u128::from(residue) + u128::from(b)) * inv % q;
                    *convolution.entry((k + n, u + t, u64::try_from(cell).unwrap())).or_insert(0) += count * number;
                    pairs += 1;
                }
            }
        }
    }
    let mut expected = records.clone();
    expected.remove(&(0, 0, 0));
    assert!(convolution == expected);
    WordSplits {
        valuation_words: words,
        maximum_splits: splits,
        retained_total_residue_cells: expected.len(),
        convolution_pairs: pairs,
        max_total: t_max,
        modulus: u64::try_from(q).unwrap(),
    }
}

#[derive(Serialize)]
struct FiniteKernel {
    clock_cutoff: u64,
    modulus: u128,
    first_drop_block_cells: usize,
    clock_identity_checks: u64,
    missing_block_mass: String,
    forgetting_rows: usize,
    stationarity_cells: usize,
    sharp_depth_checks: u64,
    stationary_probabilities: Vec<String>,
    scope: &'static str,
}

type Matrix = Vec<Vec<BigUint>>;

fn multiply(a: &Matrix, b: &Matrix) -> Matrix {
    let q = a.len();
    (0..q)
        .map(|x| {
            (0..q)
                .map(|y| {
                    let mut total = BigUint::zero();
                    for u in 0..q {
                        total += &a[x][u] * &b[u][y];
                    }
                    total
                })
                .collect()
        })
        .collect()
}

fn block_kernel(
    star: &BTreeMap<u64, Fraction>,
    h: u64,
    m: u32,
) -> (FiniteKernel, Vec<Fraction>, Fraction, BTreeMap<u64, Fraction>) {
    let q = 3u128.pow(m);
    let qn = usize::try_from(q).unwrap();
    let mut alive: HashMap<(u64, u128), u128> = HashMap::new();
    alive.insert((0, 0), 1);
    let mut blocks: HashMap<(u64, u64, u128), u128> = HashMap::new();
    for k in 1..=h {
        let mut next: HashMap<(u64, u128), u128> = HashMap::new();
        for (&(t, b), &count) in &alive {
            let new_b = (3 * b + pow_u128(2, t) % q) % q;
            for u in (t + 1)..=h {
                if pow_u128(3, k) < pow_u128(2, u) {
                    *blocks.entry((k, u, new_b)).or_insert(0) += count;
                } else {
                    *next.entry((u, new_b)).or_insert(0) += count;
                }
            }
        }
        alive = next;
    }
    let mut clocks: HashMap<u64, u128> = HashMap::new();
    let mut matrix: Matrix = vec![vec![BigUint::zero(); qn]; qn];
    for (&(k, t, b), &count) in &blocks {
        *clocks.entry(t).or_insert(0) += count;
        let weight = BigUint::from(count) << (h - t);
        let inv = inverse(pow_mod(2, t, q), q);
        for x in 0..q {
            let y = (pow_u128(3, k) % q * x + b) * inv % q;
            matrix[usize::try_from(x).unwrap()][usize::try_from(y).unwrap()] += &weight;
        }
    }
    let mut clock_law = BTreeMap::new();
    let mut cumulative = BigInt::zero();
    for t in 2..=h {
        let a = star.get(&t).cloned().unwrap_or_else(Fraction::zero) * Fraction::from(BigInt::from(1u8) << (t - 1));
        assert!(a.denominator().is_one());
        cumulative += a.numerator();
        let seen = clocks.get(&t).copied().unwrap_or(0);
        assert!(big(seen) == cumulative);
        clock_law.insert(t, Fraction::new(big(seen), BigInt::from(1u8) << t));
    }
    let w: BigUint = matrix[0].iter().sum();
    assert!(matrix.iter().all(|row| row.iter().sum::<BigUint>() == w) && !w.is_zero() && w < (BigUint::one() << h));
    let mut power = matrix.clone();
    for _ in 1..m {
        power = multiply(&power, &matrix);
    }
    assert!(power.iter().all(|row| *row == power[0]));
    let stationary_counts = power[0].clone();
    for y in 0..qn {
        let lhs: BigUint = (0..qn).map(|x| &stationary_counts[x] * &matrix[x][y]).sum();
        assert!(lhs == &w * &stationary_counts[y]);
    }
    let w_m = w.pow(m);
    let stationary: Vec<Fraction> =
        stationary_counts.iter().map(|c| Fraction::new(BigInt::from(c.clone()), BigInt::from(w_m.clone()))).collect();
    let missing = Fraction::one() - Fraction::new(BigInt::from(w.clone()), BigInt::from(1u8) << h);
    assert!(clock_law.values().sum::<Fraction>() == Fraction::one() - &missing);
    // The universal m-block requirement is sharp for degree-one blocks.
    let mut sharp_checks = 0u64;
    for depth in 1..=8u32 {
        let modulus = 3u128.pow(depth);
        let inv = inverse(4, modulus);
        let (mut x, mut y) = (0u128, 1u128);
        for _ in 0..depth - 1 {
            (x, y) = ((3 * x + 1) * inv % modulus, (3 * y + 1) * inv % modulus);
        }
        assert!(x != y);
        assert!((3 * x + 1) * inv % modulus == (3 * y + 1) * inv % modulus);
        sharp_checks += 1;
    }
    let result = FiniteKernel {
        clock_cutoff: h,
        modulus: q,
        first_drop_block_cells: blocks.len(),
        clock_identity_checks: h - 1,
        missing_block_mass: missing.to_string(),
        forgetting_rows: qn,
        stationarity_cells: qn,
        sharp_depth_checks: sharp_checks,
        stationary_probabilities: stationary.iter().map(|p| p.to_string()).collect(),
        scope: "Exact kernel conditioned on a block clock at most the stated cutoff",
    };
    (result, stationary, missing, clock_law)
}

#[derive(Serialize)]
struct RecordDp {
    depth: u64,
    total_cutoff: u64,
    modulus: u128,
    exact_renewal_mass: String,
    truncated_record_mass: String,
    omitted_total_probability: String,
    normalization_lower: String,
    normalization_upper: String,
    stationary_comparison_tv: String,
    comparison_bound: String,
    tv_decimal_illustration: PyFloat,
    bound_decimal_illustration: PyFloat,
    scalar_renewal_steps: u64,
}

fn record_dp(star: &BTreeMap<u64, Fraction>, stationary: &[Fraction], missing: &Fraction, n_max: u64, t_max: u64, m: u32) -> RecordDp {
    let q = 3u128.pow(m);
    let qn = usize::try_from(q).unwrap();
    let tn = usize::try_from(t_max).unwrap();
    let mut dp: Vec<Vec<BigUint>> = vec![vec![BigUint::zero(); qn]; tn + 1];
    dp[0][0] = BigUint::one();
    let inverses: Vec<u128> = (0..=t_max).map(|t| inverse(pow_mod(2, t, q), q)).collect();
    for n in 1..=n_max {
        let mut prefix = vec![BigUint::zero(); qn];
        let mut next: Vec<Vec<BigUint>> = vec![vec![BigUint::zero(); qn]; tn + 1];
        let threshold = BigUint::from(3u8).pow(u32::try_from(n).unwrap());
        for t in 1..=tn {
            for (x, y) in prefix.iter_mut().zip(&dp[t - 1]) {
                *x += y;
            }
            if (BigUint::one() << t) > threshold {
                let shift = if n <= u64::from(m) { pow_u128(3, n - 1) * inverses[t] % q } else { 0 };
                if shift != 0 {
                    for (r, count) in prefix.iter().enumerate() {
                        next[t][(r + usize::try_from(shift).unwrap()) % qn] = count.clone();
                    }
                } else {
                    next[t] = prefix.clone();
                }
            }
        }
        dp = next;
    }
    let counts: Vec<BigUint> = (0..qn)
        .map(|r| (usize::try_from(n_max).unwrap()..=tn).map(|t| &dp[t][r] << (tn - t)).sum())
        .collect();
    let count_total: BigUint = counts.iter().sum();
    let two_t = BigInt::from(1u8) << t_max;
    let mass = Fraction::new(BigInt::from(count_total.clone()), two_t.clone());
    let tail_sum: BigUint = (0..n_max).map(|k| comb(t_max, k)).sum();
    let total_tail = Fraction::new(BigInt::from(tail_sum), two_t);
    let powers3: Vec<BigUint> = (0..1026u32).map(|j| BigUint::from(3u8).pow(j)).collect();
    let mut length_law: BTreeMap<usize, Fraction> = BTreeMap::new();
    for (t, p) in star {
        if !p.is_zero() {
            let two_power = BigUint::one() << *t;
            let k = powers3.partition_point(|x| *x < two_power) - 1;
            *length_law.entry(k).or_insert_with(Fraction::zero) += p;
        }
    }
    let mut renewal_mass = vec![Fraction::one()];
    for n in 1..=usize::try_from(n_max).unwrap() {
        let mut total = Fraction::zero();
        for k in 1..=n {
            if let Some(law) = length_law.get(&k) {
                total += law * &renewal_mass[n - k];
            }
        }
        renewal_mass.push(total);
    }
    let exact = renewal_mass[usize::try_from(n_max).unwrap()].clone();
    let gap = &exact - &mass;
    assert!(!gap.is_negative() && gap <= total_tail);
    let distribution: Vec<Fraction> =
        counts.iter().map(|c| Fraction::new(BigInt::from(c.clone()), BigInt::from(count_total.clone()))).collect();
    let distance: Fraction =
        distribution.iter().zip(stationary).map(|(a, b)| (a - b).abs()).sum::<Fraction>() / Fraction::from(2i64);
    let qlo = Fraction::new(2863153965297u64, 10u64.pow(13));
    let qhi = Fraction::new(2863153965302u64, 10u64.pow(13));
    let two = Fraction::from(2i64);
    assert!(qlo < &two / (Fraction::one() + Fraction::new(598530370438u64, 10u64.pow(11))));
    assert!(&two / (Fraction::one() + Fraction::new(598530370437u64, 10u64.pow(11))) < qhi);
    assert!(exact >= qlo);
    let record_error = (&two * &exact - &mass - &qlo) / &exact;
    let bound = Fraction::from(i64::from(m)) * missing + record_error;
    assert!(distance <= bound);
    RecordDp {
        depth: n_max,
        total_cutoff: t_max,
        modulus: q,
        exact_renewal_mass: exact.to_string(),
        truncated_record_mass: mass.to_string(),
        omitted_total_probability: total_tail.to_string(),
        normalization_lower: qlo.to_string(),
        normalization_upper: qhi.to_string(),
        stationary_comparison_tv: distance.to_string(),
        comparison_bound: bound.to_string(),
        tv_decimal_illustration: PyFloat(distance.to_f64()),
        bound_decimal_illustration: PyFloat(bound.to_f64()),
        scalar_renewal_steps: n_max,
    }
}

/// The records `(t, z)` of the shortcut orbit of `y` within `h` steps: odd values below all earlier ones.
fn actual_records(y: &BigUint, h: u64) -> Vec<(u64, BigUint)> {
    if y.is_one() {
        return Vec::new();
    }
    let (mut z, mut best) = (y.clone(), y.clone());
    let mut result = Vec::new();
    for t in 1..=h {
        z = T(&z);
        if z.bit(0) && z < best {
            result.push((t, z.clone()));
            best = z.clone();
            if z.is_one() {
                break;
            }
        }
    }
    result
}

#[derive(Serialize)]
struct Empty {
    old_depth: u64,
    extension: u64,
    retained_words: u64,
}

#[derive(Serialize)]
struct Continuation {
    old_depth: u64,
    extension: u64,
    retained_words: u64,
    distinct_endpoints: usize,
    fresh_words: u64,
    conditional_subset_mass: String,
    tv_to_fresh: String,
    tv_decimal_illustration: PyFloat,
    density_energy: String,
    energy_floor: u128,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Row {
    Empty(Empty),
    Full(Continuation),
}

#[derive(Serialize)]
struct JointCheck {
    depth: u64,
    records_and_modulus_depth: u64,
    clock: u64,
    joint_tv: String,
    finite_bound: String,
    bound_below_one: bool,
}

#[derive(Serialize)]
struct Actual {
    central_words: u64,
    continuation_cases: usize,
    nonempty_continuations: usize,
    joint_forgetting_checks: usize,
    informative_bounds: usize,
    continuations: Vec<Row>,
    joint_checks: Vec<JointCheck>,
}

fn u(y: &BigUint) -> u128 {
    u128::try_from(y).expect("small endpoint")
}

fn actual_checks(stationary: &[Fraction], missing: &Fraction, clocks: &BTreeMap<u64, Fraction>, max_depth: u64) -> Actual {
    let mut cache: BTreeMap<u64, Vec<(u128, u64)>> = BTreeMap::new();
    let mut paths_source: BTreeMap<u64, Vec<(BigUint, u64)>> = BTreeMap::new();
    let mut words = 0u64;
    for n in 2..=max_depth {
        let (counts, count, _) = central_records(n);
        words += count;
        cache.insert(n, counts.iter().map(|(y, c)| (u(y), *c)).collect());
        paths_source.insert(n, counts);
    }
    let mut continuation_rows: Vec<Row> = Vec::new();
    for n in 2..max_depth {
        for j in 1..=std::cmp::min(4, max_depth - n) {
            let mut updated: BTreeMap<u128, u64> = BTreeMap::new();
            for (y, count) in &cache[&n] {
                let (mut z, mut best) = (*y, *y);
                let mut total = 0u64;
                let mut record = false;
                for _ in 0..j {
                    let v = 3 * z + 1;
                    let a = u64::from(v.trailing_zeros());
                    total += a;
                    z = v >> a;
                    record = z < best;
                    best = best.min(z);
                }
                if total == 2 * j && record {
                    *updated.entry(z).or_insert(0) += count;
                }
            }
            if updated.is_empty() {
                continuation_rows.push(Row::Empty(Empty { old_depth: n, extension: j, retained_words: 0 }));
                continue;
            }
            let big_n = n + j;
            let fresh: BTreeMap<u128, u64> = cache[&big_n].iter().copied().collect();
            assert!(updated.iter().all(|(y, count)| *count <= fresh[y]));
            let total: u64 = updated.values().sum();
            let fresh_total: u64 = fresh.values().sum();
            let cap = (6 * pow_u128(3, big_n) + u128::from(big_n) * pow_u128(4, j) - 1) / (3 * pow_u128(4, j));
            let max_updated = *updated.keys().next_back().unwrap();
            assert!(max_updated < 2 * pow_u128(3, n) && max_updated <= cap);
            let squares: u128 = updated.values().map(|c| u128::from(*c) * u128::from(*c)).sum();
            let energy = Fraction::new(big(pow_u128(3, big_n) * squares), big(u128::from(total) * u128::from(total)));
            assert!(energy >= Fraction::from(big(pow_u128(3, j))) && energy >= Fraction::new(big(pow_u128(3, big_n)), big((cap + 1) / 2)));
            let keys: BTreeSet<u128> = updated.keys().chain(fresh.keys()).copied().collect();
            let tv: Fraction = keys
                .iter()
                .map(|y| {
                    (Fraction::new(updated.get(y).copied().unwrap_or(0), total)
                        - Fraction::new(fresh.get(y).copied().unwrap_or(0), fresh_total))
                    .abs()
                })
                .sum::<Fraction>()
                / Fraction::from(2i64);
            let support: u64 = fresh.iter().filter(|(y, _)| **y < 2 * pow_u128(3, n)).map(|(_, c)| *c).sum();
            let support_mass = Fraction::new(support, fresh_total);
            assert!(tv >= Fraction::one() - support_mass);
            continuation_rows.push(Row::Full(Continuation {
                old_depth: n,
                extension: j,
                retained_words: total,
                distinct_endpoints: updated.len(),
                fresh_words: fresh_total,
                conditional_subset_mass: Fraction::new(total, fresh_total).to_string(),
                tv_to_fresh: tv.to_string(),
                tv_decimal_illustration: PyFloat(tv.to_f64()),
                density_energy: energy.to_string(),
                energy_floor: pow_u128(3, j),
            }));
        }
    }
    let mut clock_tails: BTreeMap<(u64, u64), Fraction> = BTreeMap::new();
    let mut poly: BTreeMap<u64, Fraction> = BTreeMap::new();
    poly.insert(0, Fraction::one());
    for r in 1..=3u64 {
        let mut next: BTreeMap<u64, Fraction> = BTreeMap::new();
        for (s, p) in &poly {
            for (t, q) in clocks {
                if s + t <= 16 {
                    *next.entry(s + t).or_insert_with(Fraction::zero) += p * q;
                }
            }
        }
        poly = next;
        for h in [8u64, 12, 16] {
            let inside: Fraction = poly.iter().filter(|(t, _)| **t <= h).map(|(_, p)| p).sum();
            clock_tails.insert((r, h), Fraction::one() - inside);
        }
    }
    let mut rows: Vec<JointCheck> = Vec::new();
    for (&n, counts) in &paths_source {
        let total: u64 = counts.iter().map(|(_, c)| *c).sum();
        let paths: Vec<Vec<(u64, BigUint)>> = counts.iter().map(|(y, _)| actual_records(y, 16)).collect();
        for m in 1..=std::cmp::min(3, n / 2) {
            let q = pow_u128(3, m);
            let big_n = pow_u128(3, n - m);
            let mut coarse: BTreeMap<u64, u64> = BTreeMap::new();
            let mut occupied: BTreeMap<u64, u64> = BTreeMap::new();
            let mut reference: BTreeMap<i64, Fraction> = BTreeMap::new();
            for (y, p) in stationary.iter().enumerate() {
                *reference.entry(i64::try_from(u128::try_from(y).unwrap() % q).unwrap()).or_insert_with(Fraction::zero) += p;
            }
            for (y, count) in counts {
                let a = u64::try_from(u(y) % q).unwrap();
                *coarse.entry(a).or_insert(0) += count;
                *occupied.entry(a).or_insert(0) += 1;
            }
            let mut fine_num = BigInt::zero();
            for (y, count) in counts {
                let a = u64::try_from(u(y) % q).unwrap();
                fine_num += BigInt::from((big(big_n * u128::from(*count)) - big(u128::from(coarse[&a]))).magnitude().clone());
            }
            for (a, count) in &coarse {
                fine_num += (big(big_n) - big(u128::from(occupied[a]))) * big(u128::from(*count));
            }
            let fine = Fraction::new(fine_num, big(2 * big_n * u128::from(total)));
            for h in [8u64, 12, 16] {
                let mut joint: BTreeMap<(u64, i64), u64> = BTreeMap::new();
                for ((y, count), path) in counts.iter().zip(&paths) {
                    let mu = usize::try_from(m).unwrap();
                    let endpoint = if path.len() >= mu && path[mu - 1].0 <= h {
                        i64::try_from(u(&path[mu - 1].1) % q).unwrap()
                    } else {
                        CENSORED
                    };
                    *joint.entry((u64::try_from(u(y) % q).unwrap(), endpoint)).or_insert(0) += count;
                }
                let distance = joint_distance(&joint, total, &coarse, &reference);
                let big_m = pow_u128(2, h);
                let rem = big_n % big_m;
                let delta = Fraction::new(big(rem * (big_m - rem)), big(big_m * big_n));
                let small: u64 = counts.iter().filter(|(y, _)| u(y) <= pow_u128(3, h)).map(|(_, c)| *c).sum();
                let small = Fraction::new(small, total);
                let bound = fine.clone() + delta + small + &clock_tails[&(m, h)] + Fraction::from(i64::try_from(m).unwrap()) * missing;
                assert!(distance <= bound);
                rows.push(JointCheck {
                    depth: n,
                    records_and_modulus_depth: m,
                    clock: h,
                    joint_tv: distance.to_string(),
                    finite_bound: bound.to_string(),
                    bound_below_one: bound < Fraction::one(),
                });
            }
        }
    }
    let nonempty = continuation_rows.iter().filter(|r| matches!(r, Row::Full(_))).count();
    Actual {
        central_words: words,
        continuation_cases: continuation_rows.len(),
        nonempty_continuations: nonempty,
        joint_forgetting_checks: rows.len(),
        informative_bounds: rows.iter().filter(|r| r.bound_below_one).count(),
        continuations: continuation_rows,
        joint_checks: rows,
    }
}

#[derive(Serialize)]
struct Finite<'a> {
    word_splits: &'a WordSplits,
    finite_kernel: &'a FiniteKernel,
    record_density_dp: &'a RecordDp,
    actual_continuation: &'a Actual,
}

#[derive(Serialize)]
struct Summary {
    kernel_roots: usize,
    valuation_words: u64,
    maximum_splits: u64,
    retained_total_residue_cells: usize,
    finite_modulus: u128,
    block_clock_cutoff: u64,
    forgetting_rows: usize,
    renewal_depth: u64,
    central_words: u64,
    nonempty_continuations: usize,
    joint_forgetting_checks: usize,
}

#[derive(Serialize)]
struct Dependencies {
    stationarity_and_normalization: [&'static str; 1],
    actual_independent_gap_population: [&'static str; 2],
    actual_central_population: [&'static str; 3],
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
    not_kernel_formalized: [&'static str; 4],
    not_proved: [&'static str; 3],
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
    let words = finite_word_checks(16, 3);
    println!("Kernel and finite maximum-split convolution passed.");
    let (_, star, _) = coefficient_model(record_waiting_law::DEFAULT_CLOCK);
    let (model, stationary, missing, clocks) = block_kernel(&star, 48, 3);
    let dp = record_dp(&star, &stationary, &missing, 256, 768, 3);
    println!("Stationary finite kernel, exact forgetting and depth-256 renewal comparison passed.");
    let actual = actual_checks(&stationary, &missing, &clocks, 10);
    let finite =
        Finite { word_splits: &words, finite_kernel: &model, record_density_dp: &dp, actual_continuation: &actual };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let summary = Summary {
        kernel_roots: build.roots,
        valuation_words: words.valuation_words,
        maximum_splits: words.maximum_splits,
        retained_total_residue_cells: words.retained_total_residue_cells,
        finite_modulus: model.modulus,
        block_clock_cutoff: model.clock_cutoff,
        forgetting_rows: model.forgetting_rows,
        renewal_depth: dp.depth,
        central_words: actual.central_words,
        nonempty_continuations: actual.nonempty_continuations,
        joint_forgetting_checks: actual.joint_forgetting_checks,
    };
    let mut files: Vec<String> = [
        "docs/RECORD-STATIONARITY.md",
        "lean/RecordStationarity.lean",
        "src/bin/verify-record-stationarity.rs",
        "CollatzAffine.lean",
        "lean/RecordWaitingLaw.lean",
        "lean/RecordRenewal.lean",
        "src/record_waiting_law.rs",
        "src/record_renewal.rs",
        "docs/RECORD-CORRECTION-TAIL.md",
        "docs/RECORD-RENEWAL.md",
        "results/record-stationarity/axioms.txt",
        "results/record-stationarity/finite-checks.json",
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
            "Unique stationary ternary law for stochastic odd-record blocks",
            "Exact normalization q_infinity=2/(1+E tau_star)",
            "Conditional actual coarse-address forgetting",
            "Full canonical endpoint-law restart fails at the extended depth",
        ],
        analytic_dependencies: Dependencies {
            stationarity_and_normalization: ["Written probability and limits; no mixing"],
            actual_independent_gap_population: ["Tao mixing", "written record-density arguments"],
            actual_central_population: ["Tao mixing", "written premise (J)", "written record-density arguments"],
        },
        not_kernel_formalized: [
            "Infinite maximum partition and renewal limit",
            "Probability normalization and clock expectations",
            "Stationary measure and uniqueness",
            "Density bounds and asymptotic actual transfer",
        ],
        not_proved: [
            "Fresh full endpoint law after a record",
            "Control at the changing real height",
            "Exclusion of individual infinite waits or all cycles and divergence",
        ],
        censoring: "Finite nonentry is censored, never classified as infinite",
        commands: [format!("cargo run --release --locked --bin verify-record-stationarity -- --threads {threads}")],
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
