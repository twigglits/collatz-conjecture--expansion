//! Exact support for written fair-record transfer and central mass asymptotics: a fresh Lean build
//! and axiom audit of `lean/RecordFairTransfer.lean`, the exit counts of the gap and binary
//! recurrences with their geometric enclosures, the central record probabilities, the likelihood
//! remainders, all valuation words of total at most 16 and the explicit transfer budgets.
//! Infinite probability limits remain written.
//!
//! Reproduces the output of the Python script `verify_record_fair_transfer.py`, which it replaces.

#[path = "../record_fair_transfer.rs"]
mod record_fair_transfer;
#[path = "../record_stationarity.rs"]
mod record_stationarity;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use record_fair_transfer::{COMMIT, GEOM, comb, r, tail_moment};
use record_stationarity::compositions;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-fair-transfer";
const SOURCE: &str = "lean/RecordFairTransfer.lean";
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


/// A big integer, written to JSON as a number of all its digits.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).expect("a JSON number").serialize(serializer)
    }
}

/// An index from a count.
fn ix(x: u64) -> usize {
    usize::try_from(x).expect("index")
}

fn big(n: i64) -> BigInt {
    BigInt::from(n)
}

fn frac(n: i64) -> Fraction {
    Fraction::from_int(n)
}

fn ratio(n: i64, d: i64) -> Fraction {
    Fraction::new(n, d)
}

fn pow3(n: u64) -> BigUint {
    BigUint::from(3u8).pow(u32::try_from(n).expect("small"))
}

/// Python's `int.bit_length()` of a positive number.
fn bit_length(x: &BigUint) -> u64 {
    x.bits()
}

#[derive(Serialize)]
struct Parent {
    manifest_entries: usize,
    record_sha256: String,
}

/// The five parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in
        ["record-tilt-singularity", "record-stationarity", "record-correction-tail", "central-bridge-density", "syracuse-energy"]
    {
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
    new_roots: usize,
    reused_roots_audited: [&'static str; 3],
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
    assert!(roots.len() == 19);
    let modules = ["RecordCorrectionTail", "SyracuseEnergy", "RecordTiltSingularity", "RecordFairTransfer"];
    for name in modules {
        let contents = text(fs::read(root(&format!("lean/{name}.lean"))).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{name} {token}");
        }
    }
    let reused = [
        "SyracuseEnergy.fixed_total_injective",
        "RecordTiltSingularity.rank_record_fibre",
        "RecordCorrectionTail.record_from_coarse_bounds",
    ];
    let names: Vec<String> =
        roots.iter().map(|name| format!("RecordFairTransfer.{name}")).chain(reused.iter().map(|s| s.to_string())).collect();
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-fair-transfer-");
        for name in modules {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{name}.olean")))
                .arg(root(&format!("lean/{name}.lean")))
                .current_dir(ROOT)
                .env("LEAN_PATH", &tmp.0)
                .output()
                .expect("could not start lean");
            let (out, err) = (text(build.stdout), text(build.stderr));
            assert!(build.status.code() == Some(0) && format!("{out}{err}").trim().is_empty(), "{out}{err}");
        }
        let body: String = names.iter().map(|name| format!("#print axioms {name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordFairTransfer\n{body}")).unwrap();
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
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == name) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((name, used)),
        }
    }
    let found: BTreeSet<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    assert!(found == names.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        new_roots: roots.len(),
        reused_roots_audited: reused,
        axioms: Ordered(axioms),
        native_evaluation: false,
        fresh_modules: modules,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// One exit row: odd count `j`, clock `H` and the number of exiting words.
struct Row {
    j: u64,
    h: u64,
    count: BigUint,
}

fn gap_exit_counts(n_max: u64) -> Vec<Row> {
    let cap = bit_length(&pow3(n_max)) - 1;
    let mut dp = vec![BigUint::zero(); ix(cap) + 1];
    dp[0] = BigUint::one();
    let mut power = BigUint::one();
    let mut rows = Vec::new();
    for j in 1..=n_max {
        power *= 3u8;
        let h = bit_length(&power) - 1;
        assert!(power.trailing_zeros() != Some(h));
        let mut next = vec![BigUint::zero(); ix(cap) + 1];
        let (mut total, mut exit_count) = (BigUint::zero(), BigUint::zero());
        for t in 1..=cap {
            total += &dp[ix(t) - 1];
            if t <= h {
                assert!(total.is_zero() || t == h);
                exit_count += &total;
            } else {
                next[ix(t)] = total.clone();
            }
        }
        dp = next;
        let (j_i, d) = (i64::try_from(j).unwrap(), 2 * i64::try_from(j).unwrap() - i64::try_from(h).unwrap());
        assert!(2 * j_i < 5 * d && d <= j_i);
        let h4 = 2 * j_i - 3 * d - d * d;
        assert!(h4 <= 0 && h4.abs() <= 4 * j_i * j_i);
        rows.push(Row { j, h, count: exit_count });
    }
    rows
}

fn binary_exit_counts(n_max: u64, cap: u64) -> Vec<BigUint> {
    // `3^(j+1) < 2^t` holds exactly when `3^(j+1)` has at most `t` bits.
    let bits: Vec<u64> = (0..n_max + 2).map(|j| bit_length(&pow3(j))).collect();
    let mut dp = vec![BigUint::zero(); ix(n_max) + 1];
    dp[0] = BigUint::one();
    let mut exits = vec![BigUint::zero(); ix(n_max) + 2];
    for t in 1..=cap {
        let mut next = vec![BigUint::zero(); ix(n_max) + 1];
        for (j, count) in dp.iter().enumerate() {
            if count.is_zero() {
                continue;
            }
            next[j] += count;
            if bits[j + 1] <= t {
                assert!(j + 1 <= ix(n_max));
                next[j + 1] += count;
            } else {
                assert!(t == bits[j + 1] - 1);
                exits[j + 1] += count;
            }
        }
        dp = next;
    }
    exits
}

#[derive(Serialize)]
struct Count {
    odd_count: u64,
    clock: u64,
    count: Big,
}

#[derive(Serialize)]
struct Certificate {
    max_exit_odd_count: u64,
    max_exit_clock: u64,
    independent_gap_binary_matches: usize,
    positive_exit_counts: usize,
    q_partial: String,
    q_remainder_upper: String,
    q_interval: [String; 2],
    coefficient_partial: String,
    coefficient_remainder_upper: String,
    coefficient_interval: [String; 2],
    fourth_moment_partial: String,
    fourth_moment_remainder_upper: String,
    fourth_moment_upper: u64,
    geometric_moments: [u64; 5],
    counts: Vec<Count>,
    scope: &'static str,
}

type Interval = (Fraction, Fraction);

fn exit_certificate() -> (Certificate, Vec<Row>, Interval, Interval) {
    let n_max = 2048u64;
    let rows = gap_exit_counts(n_max);
    let binary = binary_exit_counts(n_max, rows.last().unwrap().h);
    assert!(rows.iter().all(|row| binary[ix(row.j)] == row.count));
    // The sums over the rows are taken over the common denominator 2^(last clock).
    let hmax = rows.last().unwrap().h;
    let (mut sq, mut sc, mut s4) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
    let (mut p36, mut p35) = (BigUint::one(), BigUint::one());
    for row in &rows {
        p36 *= 36u8;
        p35 *= 35u8;
        // weight <= R^j
        assert!(&row.count * &p36 <= (&p35 << row.h));
        let (j, d) = (i64::try_from(row.j).unwrap(), 2 * i64::try_from(row.j).unwrap() - i64::try_from(row.h).unwrap());
        let scaled = BigInt::from(row.count.clone()) << (hmax - row.h);
        sq += &scaled;
        sc += big(d * d + 3 * d - 2 * j) * &scaled;
        s4 += big(j.checked_pow(4).expect("no overflow")) * scaled;
    }
    let top = BigInt::one() << hmax;
    let q = Fraction::new(&top - sq, top.clone());
    let c = Fraction::new(sc, big(4) << hmax);
    let fourth = Fraction::new(s4, top);
    let (q_tail, c_tail, fourth_tail) = (tail_moment(n_max, 0), tail_moment(n_max, 2), tail_moment(n_max, 4));
    let e16 = 10i64.pow(16);
    let (q_lo, q_hi) = (ratio(2863153965300013, e16), ratio(2863153965300015, e16));
    let (c_lo, c_hi) = (ratio(6789045671350545, e16), ratio(6789045671350547, e16));
    let q_low_end = &q - &q_tail;
    assert!(ratio(1, 4) < q_lo && q_lo < q_low_end && q_low_end <= q && q < q_hi);
    let c_high_end = &c + &c_tail;
    assert!(ratio(1, 4) < c_lo && c_lo < c && c <= c_high_end && c_high_end < c_hi);
    assert!(&fourth + &fourth_tail < frac(15080));
    assert!(Fraction::from_int(GEOM[0]) == Fraction::one() + r() * Fraction::from_int(GEOM[0]));
    for k in 1..5u64 {
        let total: Fraction =
            (0..=k).map(|ell| Fraction::from_int(BigInt::from(comb(k, ell)) * BigInt::from(GEOM[ix(ell)]))).sum();
        assert!(Fraction::from_int(GEOM[ix(k)]) == r() * total);
    }
    let info = Certificate {
        max_exit_odd_count: n_max,
        max_exit_clock: hmax,
        independent_gap_binary_matches: rows.len(),
        positive_exit_counts: rows.iter().filter(|row| !row.count.is_zero()).count(),
        q_partial: q.to_string(),
        q_remainder_upper: q_tail.to_string(),
        q_interval: [q_lo.to_string(), q_hi.to_string()],
        coefficient_partial: c.to_string(),
        coefficient_remainder_upper: c_tail.to_string(),
        coefficient_interval: [c_lo.to_string(), c_hi.to_string()],
        fourth_moment_partial: fourth.to_string(),
        fourth_moment_remainder_upper: fourth_tail.to_string(),
        fourth_moment_upper: 15080,
        geometric_moments: GEOM,
        counts: rows.iter().map(|row| Count { odd_count: row.j, clock: row.h, count: Big(row.count.clone()) }).collect(),
        scope: "Finite counts checked by two recurrences; infinite remainders use the written envelope and geometric sums",
    };
    (info, rows, (q_low_end, q), (c, c_high_end))
}

/// The probability that a central word of depth `n` is a coefficient record. The binomials
/// `C(2n-H-1, n-j-1)` of consecutive rows are obtained from each other by exact steps.
fn central_probability(n: u64, exits: &[Row]) -> Fraction {
    let total = comb(2 * n - 1, n - 1);
    let mut failed = BigUint::zero();
    let used = &exits[..ix(n - 1)];
    let mut binomial = BigUint::zero();
    for (i, row) in used.iter().enumerate() {
        let (a, b) = (2 * n - row.h - 1, n - row.j - 1);
        if i == 0 {
            binomial = comb(a, b);
        } else {
            // From C(a0, b0) with b0 = b + 1 and a0 - a in {1, 2}.
            let (a0, b0) = (2 * n - used[i - 1].h - 1, b + 1);
            assert!(a0 - a == 1 || a0 - a == 2);
            // C(a0-1, b0-1) = C(a0, b0) * b0 / a0
            binomial = binomial * b0 / a0;
            if a0 - a == 2 {
                // C(a0-2, b0-1) = C(a0-1, b0-1) * (a0-b0) / (a0-1)
                binomial = binomial * (a0 - b0) / (a0 - 1);
            }
        }
        failed += &row.count * &binomial;
    }
    Fraction::new(BigInt::from(total.clone()) - BigInt::from(failed), BigInt::from(total))
}

#[derive(Serialize)]
struct CentralRow {
    depth: u64,
    surviving_words: Big,
    central_record_probability: String,
}

#[derive(Serialize)]
struct Sample {
    depth: u64,
    central_record_probability: String,
    scaled_difference_interval: [String; 2],
    second_scaled_remainder_interval: [String; 2],
}

#[derive(Serialize)]
struct Central {
    independent_central_count_matches: usize,
    rows: Vec<CentralRow>,
    asymptotic_samples: Vec<Sample>,
    scope: &'static str,
}

fn central_counts(exits: &[Row], q_interval: &Interval, c_interval: &Interval) -> Central {
    let max_n = 256u64;
    // Direct surviving-composition count at total 2n, independent of the exit decomposition.
    let cap = 2 * max_n;
    let mut dp = vec![BigUint::zero(); ix(cap) + 1];
    dp[0] = BigUint::one();
    let mut power = BigUint::one();
    let mut checks = Vec::new();
    for n in 1..=max_n {
        power *= 3u8;
        let h = bit_length(&power) - 1;
        let mut next = vec![BigUint::zero(); ix(cap) + 1];
        let mut total = BigUint::zero();
        for t in 1..=cap {
            total += &dp[ix(t) - 1];
            if t > h {
                next[ix(t)] = total.clone();
            }
        }
        dp = next;
        let mass = Fraction::new(BigInt::from(dp[ix(2 * n)].clone()), BigInt::from(comb(2 * n - 1, n - 1)));
        assert!(mass == central_probability(n, exits));
        checks.push(CentralRow {
            depth: n,
            surviving_words: Big(dp[ix(2 * n)].clone()),
            central_record_probability: mass.to_string(),
        });
    }
    let mut sample = Vec::new();
    for n in [4u64, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] {
        let mass = central_probability(n, exits);
        assert!(mass > q_interval.1);
        let (nf, n2) = (Fraction::from_int(n), Fraction::from_int(n * n));
        let high = &n2 * (&mass - &q_interval.1 - &c_interval.1 / &nf);
        let low = &n2 * (&mass - &q_interval.0 - &c_interval.0 / &nf);
        sample.push(Sample {
            depth: n,
            central_record_probability: mass.to_string(),
            scaled_difference_interval: [(&nf * (&mass - &q_interval.1)).to_string(), (&nf * (&mass - &q_interval.0)).to_string()],
            second_scaled_remainder_interval: [high.to_string(), low.to_string()],
        });
    }
    Central {
        independent_central_count_matches: checks.len(),
        rows: checks,
        asymptotic_samples: sample,
        scope: "Exact coefficient-record probabilities; samples do not prove the asymptotic expansion",
    }
}

#[derive(Serialize)]
struct Likelihood {
    n: u64,
    prefix_length: u64,
    prefix_total: u64,
    scaled_second_order_error: String,
    upper: u64,
}

#[derive(Serialize)]
struct Likelihoods {
    likelihood_remainder_checks: usize,
    independent_binomial_matches: u64,
    finite_martingale_checks: u64,
    rows: Vec<Likelihood>,
}

fn likelihood_checks() -> Likelihoods {
    let mut rows = Vec::new();
    let mut binomial_matches = 0u64;
    for j in 1..=64u64 {
        let mut totals = BTreeSet::new();
        totals.extend([j, bit_length(&pow3(j)) - 1, 2 * j]);
        for s in totals {
            let (ji, si) = (i64::try_from(j).unwrap(), i64::try_from(s).unwrap());
            let d = si - 2 * ji;
            let h = ratio(2 * ji + 3 * d - d * d, 4);
            let linear = ratio(si * (si + 1), 4) - ratio(ji * (ji + 1) + (si - ji) * (si - ji - 1), 2);
            assert!(linear == h && h.abs() <= frac(ji * ji));
            for factor in [16u64, 32, 64] {
                let n = factor * j * j;
                let ni = i64::try_from(n).unwrap();
                // The product of the factors (n-i)/n for i in 1..=j and in 0..s-j, divided by
                // the factors (2n-i)/(2n) for i in 1..=s, in one fraction.
                let mut numerator = BigInt::one();
                let mut denominator = BigInt::one();
                for i in 1..=ji {
                    numerator *= big(ni - i);
                    denominator *= big(ni);
                }
                for i in 0..(si - ji) {
                    numerator *= big(ni - i);
                    denominator *= big(ni);
                }
                for i in 1..=si {
                    numerator *= big(2 * ni);
                    denominator *= big(2 * ni - i);
                }
                let value = Fraction::new(numerator, denominator);
                let error = (&value - Fraction::one() - &h / frac(ni)).abs();
                let upper = 8 * j.pow(4);
                assert!(error <= Fraction::new(i64::try_from(upper).unwrap(), ni * ni));
                if n <= 2048 {
                    let top = (BigInt::one() << s) * BigInt::from(comb(2 * n - s - 1, n - j - 1));
                    assert!(value == Fraction::new(top, BigInt::from(comb(2 * n - 1, n - 1))));
                    binomial_matches += 1;
                }
                rows.push(Likelihood {
                    n,
                    prefix_length: j,
                    prefix_total: s,
                    scaled_second_order_error: (Fraction::from_int(n * n) * error).to_string(),
                    upper,
                });
            }
        }
    }
    // Finite rational increment laws with mean zero and variance two.
    let mut martingale_checks = 0u64;
    for a in 1..=16i64 {
        let inc = [(frac(-a), ratio(2, a * a + 2)), (ratio(2, a), ratio(a * a, a * a + 2))];
        assert!(inc.iter().map(|(_, w)| w).sum::<Fraction>() == Fraction::one());
        assert!(inc.iter().map(|(d, w)| d * w).sum::<Fraction>() == Fraction::zero());
        assert!(inc.iter().map(|(d, w)| d * d * w).sum::<Fraction>() == frac(2));
        for j in [1i64, 4, 16] {
            for dd in [-8i64, -1, 0, 5] {
                let score = ratio(2 * j + 3 * dd - dd * dd, 4);
                let mean: Fraction = inc
                    .iter()
                    .map(|(d, w)| {
                        let x = frac(dd) + d;
                        w * ((frac(2 * (j + 1)) + frac(3) * &x - x.pow(2)) / frac(4))
                    })
                    .sum();
                assert!(mean == score);
                martingale_checks += 1;
            }
        }
    }
    Likelihoods {
        likelihood_remainder_checks: rows.len(),
        independent_binomial_matches: binomial_matches,
        finite_martingale_checks: martingale_checks,
        rows,
    }
}

#[derive(Serialize)]
struct CentralActual {
    depth: u64,
    central_words: Big,
    coefficient_record_words: u64,
    actual_record_words: u64,
    conditional_event_difference: String,
}

#[derive(Serialize)]
struct FairTruncation {
    depth: u64,
    full_coefficient_record_mass: String,
    truncated_record_mass: String,
    omitted_clock_mass: String,
}

#[derive(Serialize)]
struct ActualWords {
    max_total: u64,
    valuation_words: u64,
    coefficient_record_words: u64,
    actual_record_words: u64,
    fixed_total_atom_cells: usize,
    truncated_atom_depths: usize,
    margin_checks: u64,
    sufficient_margin_witnesses: u64,
    central_actual_rows: Vec<CentralActual>,
    fair_truncation_rows: Vec<FairTruncation>,
    scope: &'static str,
}

/// The inverse of the odd `a` modulo `m` (Python's `pow(a, -1, m)`).
fn inverse(a: i128, m: i128) -> i128 {
    let (mut old, mut cur) = (a.rem_euclid(m), m);
    let (mut x0, mut x1) = (1i128, 0i128);
    while cur != 0 {
        let q = old / cur;
        (old, cur) = (cur, old - q * cur);
        (x0, x1) = (x1, x0 - q * x1);
    }
    assert!(old == 1, "invertible");
    x0.rem_euclid(m)
}

fn actual_word_checks(exits: &[Row]) -> ActualWords {
    let max_total = 16u64;
    let p2 = |e: u64| 1i128.checked_shl(u32::try_from(e).unwrap()).expect("no overflow");
    let p3 = |e: u64| 3i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow");
    // Selected words by (depth, total, last value) and by (depth, total); the atoms are masses in
    // units of 2^-max_total.
    let mut counts: HashMap<(u64, u64, i128), u64> = HashMap::new();
    let mut counts_total: HashMap<(u64, u64), u64> = HashMap::new();
    let mut atoms: HashMap<u64, HashMap<i128, u128>> = HashMap::new();
    let mut actual_counts: HashMap<(u64, u64), u64> = HashMap::new();
    let mut first_exits: HashMap<u64, u64> = HashMap::new();
    let mut fair_record: HashMap<u64, u128> = HashMap::new();
    let (mut words, mut records, mut actual, mut margin_checks, mut witnesses) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for t in 1..=max_total {
        for word in compositions(u32::try_from(t).unwrap()) {
            let n = u64::try_from(word.len()).unwrap();
            let (mut b, mut a_sum) = (0i128, 0u64);
            let mut prefixes: Vec<(u64, u64)> = Vec::new();
            let mut first_failure: Option<u64> = None;
            for (j0, a) in word.iter().enumerate() {
                let j = u64::try_from(j0).unwrap() + 1;
                b = p2(*a) * b + p3(j - 1);
                a_sum += a;
                prefixes.push((j, a_sum));
                if first_failure.is_none() && p2(a_sum) < p3(j) {
                    first_failure = Some(j);
                    assert!(*a == 1 && a_sum == bit_length(&pow3(j)) - 1);
                }
            }
            if first_failure == Some(n) {
                *first_exits.entry(n).or_insert(0) += 1;
            }
            let modulus = p2(a_sum + 1);
            let x = ((p2(a_sum) - b) * inverse(p3(n), modulus)).rem_euclid(modulus);
            assert!(0 < x && x < modulus && x % 2 == 1);
            let mut states = vec![x];
            for a in word.iter().rev() {
                let v = 3 * states[states.len() - 1] + 1;
                assert!(v % p2(*a) == 0 && (v / p2(*a)) % 2 == 1);
                states.push(v / p2(*a));
            }
            let y = states[states.len() - 1];
            assert!(0 < y && y < 2 * p3(n) && y % 2 == 1 && p2(a_sum) * y == p3(n) * x + b);
            let selected = first_failure.is_none();
            let is_actual = y < *states[..states.len() - 1].iter().min().unwrap();
            assert!(!is_actual || selected);
            if selected {
                assert!(3 * b <= i128::from(n) * p2(a_sum));
                *counts.entry((n, t, y)).or_insert(0) += 1;
                *counts_total.entry((n, t)).or_insert(0) += 1;
                *fair_record.entry(n).or_insert(0) += 1u128 << (max_total - t);
                if t <= 4 * n {
                    *atoms.entry(n).or_default().entry(y).or_insert(0) += 1u128 << (max_total - t);
                }
                records += 1;
                for s in 0..=n {
                    let sufficient = y > 2 * i128::from(n) * p3(s)
                        && prefixes.iter().filter(|(j, _)| *j > s).all(|(j, a)| 2 * p3(*j) <= p2(*a));
                    assert!(!sufficient || is_actual);
                    margin_checks += 1;
                    witnesses += u64::from(sufficient);
                }
            }
            if is_actual {
                *actual_counts.entry((n, t)).or_insert(0) += 1;
                actual += 1;
            }
            if word.iter().all(|a| *a == 3) {
                assert!(is_actual);
            }
            words += 1;
        }
    }
    // F(number, 2^t) <= F(1, 2^t) + F(n, 3*3^n), multiplied by 2^t * 3^(n+1).
    for (&(n, t, _), &number) in &counts {
        let q = p3(n + 1);
        assert!(i128::from(u64::try_from(number).unwrap()) * q <= q + i128::from(n) * p2(t));
    }
    let atom_cells = counts.len();
    let unit = BigInt::one() << max_total;
    for (&n, fibres) in &atoms {
        let top = *fibres.values().max().unwrap();
        let bound = (frac(2) + ratio(4 * i64::try_from(n * n).unwrap(), 3)) / Fraction::from_int(BigInt::from(pow3(n)));
        assert!(Fraction::new(BigInt::from(top), unit.clone()) <= bound);
    }
    let mut central_rows = Vec::new();
    for n in 1..=max_total / 2 {
        let total = comb(2 * n - 1, n - 1);
        let selected = counts_total.get(&(n, 2 * n)).copied().unwrap_or(0);
        let actual_here = actual_counts.get(&(n, 2 * n)).copied().unwrap_or(0);
        assert!(Fraction::new(BigInt::from(selected), BigInt::from(total.clone())) == central_probability(n, exits));
        central_rows.push(CentralActual {
            depth: n,
            central_words: Big(total.clone()),
            coefficient_record_words: selected,
            actual_record_words: actual_here,
            conditional_event_difference: Fraction::new(
                BigInt::from(selected) - BigInt::from(actual_here),
                BigInt::from(total),
            )
            .to_string(),
        });
    }
    let mut fair_rows = Vec::new();
    for n in 1..=max_total {
        let qn = Fraction::one()
            - exits[..ix(n)]
                .iter()
                .map(|row| Fraction::new(BigInt::from(row.count.clone()), BigInt::one() << row.h))
                .sum::<Fraction>();
        let tail = Fraction::one()
            - (n..=max_total)
                .map(|t| Fraction::new(BigInt::from(comb(t - 1, n - 1)), BigInt::one() << t))
                .sum::<Fraction>();
        let truncated = Fraction::new(BigInt::from(fair_record.get(&n).copied().unwrap_or(0)), unit.clone());
        let gap = &qn - &truncated;
        assert!(!gap.is_negative() && gap <= tail);
        fair_rows.push(FairTruncation {
            depth: n,
            full_coefficient_record_mass: qn.to_string(),
            truncated_record_mass: truncated.to_string(),
            omitted_clock_mass: tail.to_string(),
        });
    }
    for row in exits {
        if row.h > max_total {
            break;
        }
        assert!(BigUint::from(first_exits.get(&row.j).copied().unwrap_or(0)) == row.count);
    }
    ActualWords {
        max_total,
        valuation_words: words,
        coefficient_record_words: records,
        actual_record_words: actual,
        fixed_total_atom_cells: atom_cells,
        truncated_atom_depths: atoms.len(),
        margin_checks,
        sufficient_margin_witnesses: witnesses,
        central_actual_rows: central_rows,
        fair_truncation_rows: fair_rows,
        scope: "All positive words with total at most 16; canonical trajectories are replayed exactly",
    }
}

#[derive(Serialize)]
struct Instance {
    n: u64,
    exit_cutoff: u64,
    remainder_upper: String,
    comparison: &'static str,
    event: &'static str,
}

#[derive(Serialize)]
struct Budgets {
    polynomial_parameter_cases: u64,
    explicit_fair_transfer_depth: u64,
    explicit_fair_tv_upper: String,
    explicit_comparison: &'static str,
    central_asymptotic_instance: Instance,
    scope: &'static str,
}

fn budget_checks() -> Budgets {
    let four_thirds = ratio(4, 3);
    assert!(&four_thirds / frac(2) / (Fraction::one() - &four_thirds / frac(2)) == frac(2));
    assert!(frac(2) / four_thirds.pow(4) == ratio(81, 128));
    assert!(r().pow(35) < ratio(3, 8) && ratio(81, 128).pow(36) < ratio(3, 8));
    assert!(Fraction::new(BigInt::from(3u8).pow(35), BigInt::from(4u8).pow(36)) < ratio(3, 8));
    let mut polynomial_cases = 0u64;
    for n in 36..=4096i64 {
        let m = n + 1;
        assert!(frac(m) * (frac(2) + ratio(4 * n * n, 3)) + frac(73) <= frac(2 * m * m * m));
        assert!(frac(m) * (Fraction::one() + ratio(n, 3)) + frac(72) <= frac(m * m));
        assert!(8 * m * m * m + 144 <= 12 * m * m * m);
        polynomial_cases += 1;
    }
    let n = 4608u64;
    let bound = Fraction::from_int(12 * BigInt::from(n + 1).pow(3)) * ratio(3, 8).pow(i64::try_from(n / 36).unwrap());
    assert!(bound < Fraction::new(BigInt::one(), BigInt::one() << 128u32));
    // A finite nonvacuous instance of the written central asymptotic bound.
    let (n2, m) = (1u64 << 26, 2048u64);
    assert!(16 * m * m == n2);
    let n2i = i64::try_from(n2).unwrap();
    let remainder = ratio(8 * 15080, n2i * n2i) + frac(4 * n2i + 1) * tail_moment(m, 0) + tail_moment(m, 2) / frac(n2i);
    assert!(remainder < Fraction::new(BigInt::one(), BigInt::one() << 35u32));
    Budgets {
        polynomial_parameter_cases: polynomial_cases,
        explicit_fair_transfer_depth: n,
        explicit_fair_tv_upper: bound.to_string(),
        explicit_comparison: "<2^-128",
        central_asymptotic_instance: Instance {
            n: n2,
            exit_cutoff: m,
            remainder_upper: remainder.to_string(),
            comparison: "<2^-35",
            event: "Coefficient record",
        },
        scope: "Constants for written probability bounds; neither large canonical population is enumerated",
    }
}

#[derive(Serialize)]
struct Finite<'a> {
    exit_certificate: &'a Certificate,
    central_counts: &'a Central,
    likelihood_checks: &'a Likelihoods,
    actual_words: &'a ActualWords,
    budgets: &'a Budgets,
}

#[derive(Serialize)]
struct Summary {
    new_kernel_roots: usize,
    reused_kernel_roots: usize,
    independent_exit_matches: usize,
    max_exit_clock: u64,
    central_count_matches: usize,
    likelihood_remainder_checks: usize,
    binomial_likelihood_matches: u64,
    finite_martingale_checks: u64,
    valuation_words: u64,
    actual_record_words: u64,
    fixed_total_atom_cells: usize,
    margin_checks: u64,
    explicit_transfer_depth: u64,
}

#[derive(Serialize)]
struct Report<'a> {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: &'a Summary,
    written_claims: [&'static str; 3],
    external_mixing_used: bool,
    analytic_dependencies: [&'static str; 4],
    not_kernel_formalized: [&'static str; 3],
    not_proved: [&'static str; 4],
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
    println!("Kernel arithmetic and reused roots passed.");
    let (certificate, exits, q_interval, c_interval) = exit_certificate();
    println!("Independent gap/binary exit counts and geometric enclosures passed.");
    let central = central_counts(&exits, &q_interval, &c_interval);
    let likelihood = likelihood_checks();
    let words = actual_word_checks(&exits);
    let budgets = budget_checks();
    let finite = Finite {
        exit_certificate: &certificate,
        central_counts: &central,
        likelihood_checks: &likelihood,
        actual_words: &words,
        budgets: &budgets,
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let summary = Summary {
        new_kernel_roots: build.new_roots,
        reused_kernel_roots: build.reused_roots_audited.len(),
        independent_exit_matches: certificate.independent_gap_binary_matches,
        max_exit_clock: certificate.max_exit_clock,
        central_count_matches: central.independent_central_count_matches,
        likelihood_remainder_checks: likelihood.likelihood_remainder_checks,
        binomial_likelihood_matches: likelihood.independent_binomial_matches,
        finite_martingale_checks: likelihood.finite_martingale_checks,
        valuation_words: words.valuation_words,
        actual_record_words: words.actual_record_words,
        fixed_total_atom_cells: words.fixed_total_atom_cells,
        margin_checks: words.margin_checks,
        explicit_transfer_depth: budgets.explicit_fair_transfer_depth,
    };
    let mut files: Vec<String> = [
        "docs/RECORD-FAIR-TRANSFER.md",
        "lean/RecordFairTransfer.lean",
        "src/bin/verify-record-fair-transfer.rs",
        "lean/RecordCorrectionTail.lean",
        "lean/SyracuseEnergy.lean",
        "lean/RecordTiltSingularity.lean",
        "src/record_stationarity.rs",
        "docs/RECORD-CORRECTION-TAIL.md",
        "docs/RECORD-STATIONARITY.md",
        "docs/RECORD-TILT-SINGULARITY.md",
        "docs/CENTRAL-BRIDGE-DENSITY.md",
        "results/record-fair-transfer/axioms.txt",
        "results/record-fair-transfer/finite-checks.json",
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
            "Exponential coefficient/actual record comparison for fair and central canonical populations",
            "Exponential full-depth fair actual approximation to the stationary record projection",
            "Central actual record probability is q_infinity+c/n+O(n^-2), with the stated positive c",
        ],
        external_mixing_used: false,
        analytic_dependencies: [
            "Written rational multiplier envelope and record margin",
            "Kernel numerator injection and rank arithmetic",
            "Written geometric sums, finite-product logarithmic expansion and conditioning",
            "Written maximum-split identification of the stationary law",
        ],
        not_kernel_formalized: [
            "Probability/counting interpretation of finite words",
            "Infinite remainder bounds and asymptotic expansion",
            "Total-variation and actual probability theorems",
        ],
        not_proved: [
            "Fine-scale uniformity from a coarse address without mixing inputs",
            "A full-depth central stationary limit without premise (J)",
            "Occurrence of the next record on every deterministic orbit",
            "Exclusion of all cycles or divergence",
        ],
        commands: [format!("cargo run --release --locked --bin verify-record-fair-transfer -- --threads {threads}")],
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
