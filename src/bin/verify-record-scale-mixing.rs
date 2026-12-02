//! Exact finite support for the written square-root record-scale mixing: a fresh Lean build and
//! axiom audit of `lean/RecordScaleMixing.lean`, the two moment recurrences with their rational
//! enclosures, the stopped fair-bit identities, the negative-binomial translation checks, the
//! enumeration of first-record blocks, the exact scale/residue convolutions with full-model lower
//! bounds, and the replayed actual odd records against a censored correlated model. Infinite
//! remainder bounds stay written; finite nonentry is censored, never called infinite.
//!
//! Reproduces the output of the Python script `verify_record_scale_mixing.py`, which it replaces.

#[path = "../record_height_transport.rs"]
mod record_height_transport;
#[path = "../record_scale_mixing.rs"]
mod record_scale_mixing;
#[path = "../record_stationarity.rs"]
mod record_stationarity;
#[path = "../record_waiting_law.rs"]
mod record_waiting_law;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};
use record_height_transport::actual_records;
use record_scale_mixing::shape_recurrence;
use record_stationarity::{compositions, first_drop};
use record_waiting_law::{CENSORED, COMMIT, comb};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-scale-mixing";
const SOURCE: &str = "lean/RecordScaleMixing.lean";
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

/// The seven parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in ["record-height-transport", "record-stationarity", "record-renewal", "record-waiting-law", "record-correction-tail", "horizon-transfer", "coefficient-stopping"] {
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
    fresh_modules: [&'static str; 6],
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
    let modules = [
        ("CollatzAffine.lean", "CollatzAffine"),
        ("lean/RecordWaitingLaw.lean", "RecordWaitingLaw"),
        ("lean/RecordRenewal.lean", "RecordRenewal"),
        ("lean/RecordStationarity.lean", "RecordStationarity"),
        ("lean/RecordHeightTransport.lean", "RecordHeightTransport"),
        ("lean/RecordScaleMixing.lean", "RecordScaleMixing"),
    ];
    for (file, _) in modules {
        let contents = text(fs::read(root(file)).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{file} {token}");
        }
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-scale-mixing-");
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
        let body: String = roots.iter().map(|name| format!("#print axioms RecordScaleMixing.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordScaleMixing\n{body}")).unwrap();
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
        fresh_modules: ["CollatzAffine", "RecordWaitingLaw", "RecordRenewal", "RecordStationarity", "RecordHeightTransport", "RecordScaleMixing"],
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}


fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn int(n: i64) -> Fraction {
    Fraction::from(n)
}

fn bi(n: u64) -> BigInt {
    BigInt::from(n)
}

fn bu(n: &BigUint) -> BigInt {
    BigInt::from(n.clone())
}

fn two_pow(n: u64) -> BigInt {
    BigInt::one() << n
}

fn pow_big(base: u8, exponent: u64) -> BigInt {
    BigInt::from(base).pow(u32::try_from(exponent).expect("small"))
}

fn signed(n: u64) -> i64 {
    i64::try_from(n).expect("small")
}

/// Python's `Fraction(text)` for the texts of the records: an integer or `a/b`.
fn parse_fraction(s: &str) -> Fraction {
    match s.split_once('/') {
        Some((n, d)) => fr(n.parse::<BigInt>().unwrap(), d.parse::<BigInt>().unwrap()),
        None => Fraction::from(s.parse::<BigInt>().unwrap()),
    }
}

fn read_json(path: &str) -> serde_json::Value {
    serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap()
}

#[derive(Serialize)]
struct Illustrations {
    #[serde(rename = "variance_K_upper")]
    variance_k_upper: PyFloat,
    #[serde(rename = "covariance_D_interval")]
    covariance_d_interval: [PyFloat; 2],
    #[serde(rename = "covariance_K_interval")]
    covariance_k_interval: [PyFloat; 2],
}

#[derive(Serialize)]
struct Moments {
    clock_cutoff: u64,
    shape_depths: usize,
    independent_shape_bit_matches: usize,
    authenticated_clock_rows_reused: u64,
    finite_survival_checks: u64,
    truncated_mass: String,
    written_tail_mass_bound: String,
    written_first_moment_tail_bound: String,
    written_second_moment_tail_bound: String,
    #[serde(rename = "mean_K_interval")]
    mean_k_interval: [String; 2],
    #[serde(rename = "variance_K_upper")]
    variance_k_upper: String,
    #[serde(rename = "variance_D_identity")]
    variance_d_identity: &'static str,
    rho_one_interval: [String; 2],
    #[serde(rename = "covariance_D_indicator_interval")]
    covariance_d_indicator_interval: [String; 2],
    #[serde(rename = "covariance_K_indicator_interval")]
    covariance_k_indicator_interval: [String; 2],
    decimal_illustrations: Illustrations,
    scope: &'static str,
}

type Shapes = Vec<(u64, u64, BigUint, BigUint)>;

fn moment_certificate() -> (Moments, Shapes) {
    let clock = 512u64;
    let shapes = shape_recurrence(clock);
    let masses: BTreeMap<u64, Fraction> =
        shapes.iter().map(|(k, h, even, odd)| (*k, fr(bu(&(even + odd)), two_pow(h - 1)))).collect();
    assert!(masses[&1] == fr(1, 2) && masses[&2] == fr(1, 8));
    // Independent fair-bit first-hit recurrence, retaining the odd count.
    let mut alive: BTreeMap<u64, BigUint> = BTreeMap::from([(1, BigUint::one())]);
    let mut bit_masses: BTreeMap<u64, Fraction> = BTreeMap::new();
    let p3: Vec<BigUint> = (0..clock + 2).map(|k| BigUint::from(3u8).pow(u32::try_from(k).expect("small"))).collect();
    let mut survival_checks = 0u64;
    let old = read_json("results/record-waiting-law/finite-checks.json");
    let old_rows: BTreeMap<u64, Fraction> = old["comparison_model"]["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| (row["clock"].as_u64().unwrap(), parse_fraction(row["first_drop_mass"].as_str().unwrap())))
        .collect();
    let mut comparisons = 0u64;
    for t in 2..=clock {
        let mut next: BTreeMap<u64, BigUint> = BTreeMap::new();
        let mut dead = BigUint::zero();
        for (k, count) in &alive {
            for j in [*k, k + 1] {
                let jj = usize::try_from(j).expect("small");
                if p3[jj] < (BigUint::one() << t) {
                    assert!((BigUint::one() << (t - 1)) < p3[jj] && p3[jj].bits() == t);
                    *bit_masses.entry(j).or_insert_with(Fraction::zero) += fr(bu(count), two_pow(t - 1));
                    dead += count;
                } else {
                    *next.entry(j).or_insert_with(BigUint::zero) += count;
                }
            }
        }
        alive = next;
        let alive_total: BigUint = alive.values().sum();
        if t % 8 == 0 {
            assert!(fr(bu(&alive_total), two_pow(t - 1)) <= fr(3, 4) * fr(7, 9).pow(signed(t / 8)));
            survival_checks += 1;
        }
        if let Some(row) = old_rows.get(&t) {
            assert!(fr(bu(&dead), two_pow(t - 1)) == *row);
            comparisons += 1;
        }
    }
    assert!(bit_masses == masses);
    let mass: Fraction = masses.values().sum();
    let alive_total: BigUint = alive.values().sum();
    assert!(Fraction::one() - &mass == fr(bu(&alive_total), two_pow(clock - 1)));
    let (mut k2, mut rho, mut cross, mut covd, mut d2) =
        (Fraction::zero(), Fraction::zero(), Fraction::zero(), Fraction::zero(), Fraction::zero());
    for (k, h, even, odd) in &shapes {
        let pk = &masses[k];
        let signed_count = if h % 2 == 0 { bu(even) - bu(odd) } else { bu(odd) - bu(even) };
        let s = fr(signed_count, two_pow(h - 1));
        let (kk, d) = (signed(*k), signed(*h) - 2 * signed(*k));
        let pi = pk / int(2) + &s / int(6);
        assert!(!pi.is_negative() && pi <= *pk);
        k2 += int(kk * kk) * pk;
        rho += &pi;
        cross += int(kk) * &pi;
        covd += &s * fr(3 * d - 1, 18);
        d2 += int(d * d + 2 * d + 3) * pk;
    }
    let (q, b) = (fr(7, 9), signed(clock / 8));
    let hh = signed(clock);
    let one_minus_q = Fraction::one() - &q;
    let tail = fr(3, 4) * q.pow(b);
    let t1 = int(hh) * &tail + int(6) * q.pow(b) / &one_minus_q;
    let t2 = int(hh * hh) * &tail
        + q.pow(b) * (int(96 * b + 48) / &one_minus_q + int(96) * &q / one_minus_q.pow(2));
    assert!(Fraction::one() - &mass <= tail);
    let (mu_lo, mu_hi) = (fr(3492651852185i64, 10i64.pow(12)), fr(3492651852190i64, 10i64.pow(12)));
    assert!(int(2) * &mu_hi < int(7));
    let var_k_hi = &k2 + &t2 - &mu_lo * &mu_lo;
    let cov_d_lo = &covd - &t1 / int(6) - &tail / int(18);
    let cov_d_hi = &covd + &t1 / int(6) + &tail / int(18);
    let cov_k_lo = &cross - &mu_hi * (&rho + &tail);
    let cov_k_hi = &cross + &t1 - &mu_lo * &rho;
    assert!(var_k_hi < int(29) && cov_d_hi < -fr(1, 100) && cov_k_hi < -fr(1, 10));
    assert!(d2 < int(2) * &mu_hi && int(2) * &mu_lo < &d2 + &t2 + int(2) * &t1 + int(3) * &tail);
    assert!(var_k_hi < fr(28548169, 10i64.pow(6)));
    assert!(-fr(14855420, 10i64.pow(9)) < cov_d_lo && cov_d_hi < -fr(14841237, 10i64.pow(9)));
    assert!(-fr(185636413, 10i64.pow(9)) < cov_k_lo && cov_k_hi < -fr(185593621, 10i64.pow(9)));
    let result = Moments {
        clock_cutoff: clock,
        shape_depths: shapes.len(),
        independent_shape_bit_matches: masses.len(),
        authenticated_clock_rows_reused: comparisons,
        finite_survival_checks: survival_checks,
        truncated_mass: mass.to_string(),
        written_tail_mass_bound: tail.to_string(),
        written_first_moment_tail_bound: t1.to_string(),
        written_second_moment_tail_bound: t2.to_string(),
        mean_k_interval: [mu_lo.to_string(), mu_hi.to_string()],
        variance_k_upper: var_k_hi.to_string(),
        variance_d_identity: "Var(D)=E(A)=2E(K)<7; written infinite stopping argument",
        rho_one_interval: [rho.to_string(), (&rho + &tail).to_string()],
        covariance_d_indicator_interval: [cov_d_lo.to_string(), cov_d_hi.to_string()],
        covariance_k_indicator_interval: [cov_k_lo.to_string(), cov_k_hi.to_string()],
        decimal_illustrations: Illustrations {
            variance_k_upper: PyFloat(var_k_hi.to_f64()),
            covariance_d_interval: [PyFloat(cov_d_lo.to_f64()), PyFloat(cov_d_hi.to_f64())],
            covariance_k_interval: [PyFloat(cov_k_lo.to_f64()), PyFloat(cov_k_hi.to_f64())],
        },
        scope: "Exact finite inputs and rational enclosure arithmetic; infinite remainder is written",
    };
    (result, shapes)
}

#[derive(Serialize)]
struct StoppedRow {
    clock_cutoff: u64,
    fair_words: u64,
    odd_record_hits: u64,
    stopped_sum_numerator: i64,
    square_and_clock_numerator: u64,
}

#[derive(Serialize)]
struct Stopped {
    fair_words: u64,
    stopped_mean_square_identities: usize,
    rows: Vec<StoppedRow>,
}

fn stopped_bit_checks() -> Stopped {
    let max_h = 16u64;
    let mut rows = Vec::new();
    for h in 1..=max_h {
        let (mut sum_d, mut sum_d2, mut sum_clock, mut hits) = (0i64, 0u64, 0u64, 0u64);
        for bits in 0..1u64 << h {
            let (mut k, mut d, mut a) = (1u32, 0i64, h);
            for t in 1..=h {
                let bit = bits >> (t - 1) & 1;
                d += 1 - 2 * signed(bit);
                if 3u64.checked_pow(k).expect("no overflow") < 1u64 << t && bit == 1 {
                    a = t;
                    assert!(d == signed(a) - 2 * i64::from(k));
                    hits += 1;
                    break;
                }
                k += u32::try_from(bit).expect("a bit");
            }
            sum_d += d;
            sum_d2 += d.unsigned_abs() * d.unsigned_abs();
            sum_clock += a;
        }
        assert!(sum_d == 0 && sum_d2 == sum_clock);
        rows.push(StoppedRow {
            clock_cutoff: h,
            fair_words: 1u64 << h,
            odd_record_hits: hits,
            stopped_sum_numerator: sum_d,
            square_and_clock_numerator: sum_clock,
        });
    }
    Stopped { fair_words: rows.iter().map(|r| r.fair_words).sum(), stopped_mean_square_identities: rows.len(), rows }
}

#[derive(Serialize)]
struct TranslationRow {
    summands: u64,
    shift: i64,
    observed_cutoff: u64,
    coarsened_translation_tv: String,
    bound_below_one: bool,
}

#[derive(Serialize)]
struct Translations {
    binomial_peak_cases: u64,
    binomial_reciprocal_identities: u64,
    negative_binomial_translation_checks: usize,
    informative_translation_bounds: usize,
    tail_handling: &'static str,
    rows: Vec<TranslationRow>,
}

fn translation_checks() -> Translations {
    let mut peak_cases = 0u64;
    for l in 0..257u64 {
        let counts: Vec<BigInt> = (0..=l).map(|k| BigInt::from(comb(l, k))).collect();
        let peak = counts.iter().max().unwrap().clone();
        let mut variation = &counts[0] + counts.last().unwrap();
        for pair in counts.windows(2) {
            variation += (&pair[0] - &pair[1]).abs();
        }
        assert!(variation == BigInt::from(2) * &peak);
        assert!(&peak * &peak * bi(l + 1) <= pow_big(4, l));
        peak_cases += 1;
    }
    let mut reciprocal_cases = 0u64;
    for n in 1..129u64 {
        let mut value = Fraction::zero();
        for l in 0..=n {
            value += fr(BigInt::from(comb(n, l)) * pow_big(3, n - l), pow_big(4, n) * bi(l + 1));
        }
        assert!(value == int(4) * (Fraction::one() - fr(3, 4).pow(signed(n + 1))) / fr(bi(n + 1), 1));
        reciprocal_cases += 1;
    }
    let mut rows = Vec::new();
    for n in [1u64, 2, 4, 8, 16, 32, 64] {
        let cutoff = 4 * n + 32;
        let masses: Vec<Fraction> = (0..cutoff + 9).map(|t| fr(BigInt::from(comb(n + t - 1, t)), two_pow(n + t))).collect();
        for d in -8i64..=8 {
            let (mut pa, mut pb, mut dist) = (Fraction::zero(), Fraction::zero(), Fraction::zero());
            for x in d.min(0)..=signed(cutoff) {
                let a = if x >= 0 { masses[usize::try_from(x).unwrap()].clone() } else { Fraction::zero() };
                let b = if x - d >= 0 { masses[usize::try_from(x - d).unwrap()].clone() } else { Fraction::zero() };
                pa += &a;
                pb += &b;
                dist += (&a - &b).abs();
            }
            let distance = (dist + (pa - pb).abs()) / int(2);
            assert!(&distance * &distance * int(4) * int(2 * signed(n) - 1) <= int(d * d));
            rows.push(TranslationRow {
                summands: n,
                shift: d,
                observed_cutoff: cutoff,
                coarsened_translation_tv: distance.to_string(),
                bound_below_one: d * d < 4 * (2 * signed(n) - 1),
            });
        }
    }
    Translations {
        binomial_peak_cases: peak_cases,
        binomial_reciprocal_identities: reciprocal_cases,
        negative_binomial_translation_checks: rows.len(),
        informative_translation_bounds: rows.iter().filter(|r| r.bound_below_one).count(),
        tail_handling: "Common observation map collapses the unbounded upper tail to a separate mark",
        rows,
    }
}

type Blocks = BTreeMap<(i64, u8), BigInt>;

fn truncated_block_counts(shapes: &Shapes, h_max: u64) -> Blocks {
    let mut counts: Blocks = BTreeMap::new();
    for (k, h, even, odd) in shapes {
        if *h > h_max {
            break;
        }
        for a in *h..=h_max {
            let d = signed(a) - 2 * signed(*k);
            let (c1, c2) = if a % 2 == 0 { (even, odd) } else { (odd, even) };
            let scale = two_pow(h_max - a);
            *counts.entry((d, 1)).or_insert_with(BigInt::zero) += bu(c1) * &scale;
            *counts.entry((d, 2)).or_insert_with(BigInt::zero) += bu(c2) * &scale;
        }
    }
    counts.retain(|_, count| !count.is_zero());
    counts
}

#[derive(Serialize)]
struct Words {
    valuation_words: u64,
    first_record_words: u64,
    #[serde(rename = "joint_D_residue_cells")]
    joint_d_residue_cells: usize,
    max_total_clock: u64,
}

fn block_enumeration_check(shapes: &Shapes) -> Words {
    let h = 16u64;
    let mut observed: Blocks = BTreeMap::new();
    let (mut words, mut blocks) = (0u64, 0u64);
    for total in 1..=h {
        for word in compositions(u32::try_from(total).expect("small")) {
            words += 1;
            if first_drop(&word) {
                blocks += 1;
                let z = if word.last().unwrap() % 2 == 0 { 1u8 } else { 2 };
                let d = signed(total) - 2 * i64::try_from(word.len()).expect("small");
                *observed.entry((d, z)).or_insert_with(BigInt::zero) += two_pow(h - total);
            }
        }
    }
    assert!(observed == truncated_block_counts(shapes, h));
    Words { valuation_words: words, first_record_words: blocks, joint_d_residue_cells: observed.len(), max_total_clock: h }
}

#[derive(Serialize)]
struct DependenceRow {
    records: u64,
    #[serde(rename = "total_D_cells")]
    total_d_cells: usize,
    truncated_model_joint_tv: String,
    full_model_comparison_error: String,
    #[serde(rename = "full_model_D_residue_tv_lower")]
    full_model_d_residue_tv_lower: String,
    sqrt_r_times_truncated_tv_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct Dependence {
    block_clock_cutoff: u64,
    missing_one_block_mass: String,
    #[serde(rename = "joint_D_residue_cells")]
    joint_d_residue_cells: usize,
    positive_full_model_lower_bounds: usize,
    rows: Vec<DependenceRow>,
    scope: &'static str,
}

fn dependence_checks(shapes: &Shapes) -> Dependence {
    let (h, max_r) = (192u64, 16u64);
    let joint = truncated_block_counts(shapes, h);
    let mut marginal: BTreeMap<i64, BigInt> = BTreeMap::new();
    let mut c1 = BigInt::zero();
    for ((d, z), count) in &joint {
        *marginal.entry(*d).or_insert_with(BigInt::zero) += count;
        if *z == 1 {
            c1 += count;
        }
    }
    let w: BigInt = marginal.values().sum();
    let missing = Fraction::one() - fr(w.clone(), two_pow(h));
    assert!(missing.is_positive() && missing < Fraction::one());
    let selected = [1u64, 2, 4, 8, 16];
    let mut dp: BTreeMap<i64, BigInt> = BTreeMap::from([(0, BigInt::one())]);
    let mut rows = Vec::new();
    let items: Vec<(i64, &BigInt)> = marginal.iter().map(|(d, c)| (*d, c)).collect();
    let ones: Vec<(i64, &BigInt)> = joint.iter().filter(|((_, z), _)| *z == 1).map(|((d, _), c)| (*d, c)).collect();
    let w_pow = |e: u64| w.pow(u32::try_from(e).expect("small"));
    for r in 1..=max_r {
        let mut next: BTreeMap<i64, BigInt> = BTreeMap::new();
        for (s, count) in &dp {
            for (d, number) in &items {
                *next.entry(s + d).or_insert_with(BigInt::zero) += count * *number;
            }
        }
        assert!(next.values().sum::<BigInt>() == w_pow(r));
        if selected.contains(&r) {
            let mut joint_one: BTreeMap<i64, BigInt> = BTreeMap::new();
            for (s, count) in &dp {
                for (d, number) in &ones {
                    *joint_one.entry(s + d).or_insert_with(BigInt::zero) += count * *number;
                }
            }
            assert!(joint_one.values().sum::<BigInt>() == &c1 * w_pow(r - 1));
            let zero = BigInt::zero();
            let mut numerator = BigInt::zero();
            for (s, count) in &next {
                let one = joint_one.get(s).unwrap_or(&zero);
                numerator += (&w * one - count * &c1).abs();
            }
            let distance = fr(numerator, w_pow(r + 1));
            let error = int(2 * signed(r) + 1) * &missing;
            let lower = &distance - &error;
            assert!(lower.is_positive());
            let sqrt_r = f64::from(u32::try_from(r).expect("small")).sqrt();
            rows.push(DependenceRow {
                records: r,
                total_d_cells: next.len(),
                truncated_model_joint_tv: distance.to_string(),
                full_model_comparison_error: error.to_string(),
                full_model_d_residue_tv_lower: lower.to_string(),
                sqrt_r_times_truncated_tv_decimal_illustration: PyFloat(sqrt_r * distance.to_f64()),
            });
        }
        dp = next;
    }
    Dependence {
        block_clock_cutoff: h,
        missing_one_block_mass: missing.to_string(),
        joint_d_residue_cells: joint.len(),
        positive_full_model_lower_bounds: rows.len(),
        rows,
        scope: "Exact truncated convolutions and explicit coupling error; no empirical asymptotic extrapolation",
    }
}

type State = BTreeMap<(u64, u64, u64), u128>;

/// The inverse of `a` modulo `q` (Python's `pow(a, -1, q)`), by search.
fn inverse(a: u128, q: u128) -> u128 {
    let a = a % q;
    (1..q).find(|x| a * x % q == 1).expect("invertible")
}

fn finite_record_models() -> BTreeMap<u64, State> {
    let h = 12u64;
    let mut models = BTreeMap::new();
    for m in [1u64, 2] {
        let q = 3u128.pow(u32::try_from(m).expect("small"));
        let mut blocks: BTreeMap<(u64, u64, u64), u128> = BTreeMap::new();
        for total in 1..=h {
            for word in compositions(u32::try_from(total).expect("small")) {
                if !first_drop(&word) {
                    continue;
                }
                let (mut a_sum, mut b) = (0u64, 0u128);
                for a in &word {
                    b = b.checked_mul(3).expect("no overflow") + (1u128 << a_sum);
                    a_sum += a;
                }
                let key = (u64::try_from(word.len()).expect("small"), a_sum, u64::try_from(b % q).expect("small"));
                *blocks.entry(key).or_insert(0) += 1;
            }
        }
        let mut state: State = BTreeMap::from([((0, 0, 0), 1)]);
        for _ in 0..m {
            let mut next: State = BTreeMap::new();
            for ((a_sum, k_sum, z), count) in &state {
                for ((k, a, b), number) in &blocks {
                    if a_sum + a <= h {
                        let endpoint = (3u128.pow(u32::try_from(*k).expect("small")) * u128::from(*z) + u128::from(*b))
                            * inverse(1u128 << a, q)
                            % q;
                        let key = (a_sum + a, k_sum + k, u64::try_from(endpoint).expect("small"));
                        *next.entry(key).or_insert(0) += count.checked_mul(*number).expect("no overflow");
                    }
                }
            }
            state = next;
        }
        models.insert(m, state);
    }
    models
}

type Law = BTreeMap<(i64, i64), Fraction>;

fn binned_model(state: &State, h: u64, j: u64) -> Law {
    let mut law: Law = BTreeMap::new();
    let mut mass = Fraction::zero();
    for ((a, k, z), count) in state {
        if *a > h {
            continue;
        }
        let p = fr(BigInt::from(*count), two_pow(*a));
        let lam = fr(pow_big(3, *k), two_pow(*a));
        assert!(lam.is_positive() && lam < Fraction::one());
        mass += &p;
        for b in 0..j {
            let top = fr(bi(b + 1), bi(j));
            let length = (if lam < top { lam.clone() } else { top }) - fr(bi(b), bi(j));
            if length.is_positive() {
                *law.entry((signed(b), signed(*z))).or_insert_with(Fraction::zero) += &p * length / &lam;
            }
        }
    }
    assert!(mass.is_positive() && mass <= Fraction::one());
    law.insert((CENSORED, CENSORED), Fraction::one() - &mass);
    assert!(law.values().sum::<Fraction>() == Fraction::one());
    law
}

#[derive(Serialize)]
struct PhysicalRow {
    depth: u64,
    initial_and_final_residue_depth: u64,
    records: u64,
    clock: u64,
    physical_height_bins: u64,
    joint_cells: usize,
    censored_correlated_model_tv: String,
    finite_bound: String,
    bound_below_one: bool,
}

#[derive(Serialize)]
struct Physical {
    uniform_odd_sources: u64,
    replayed_odd_records: u64,
    censored_physical_transfer_checks: usize,
    informative_bounds: usize,
    observed_joint_cells: usize,
    population: &'static str,
    comparison: &'static str,
    rows: Vec<PhysicalRow>,
}

fn actual_physical_checks() -> Physical {
    let models = finite_record_models();
    let mut reference: BTreeMap<(u64, u64, u64), Law> = BTreeMap::new();
    for (m, state) in &models {
        for h in [4u64, 8, 12] {
            for j in [2u64, 8, 32] {
                reference.insert((*m, h, j), binned_model(state, h, j));
            }
        }
    }
    let (mut sources, mut records) = (0u64, 0u64);
    let mut rows = Vec::new();
    for n in 4..11u64 {
        let total = 3u64.pow(u32::try_from(n).expect("small"));
        let s = 2 * total;
        let paths: Vec<(u64, Vec<(u64, u64, BigUint, BigUint)>)> =
            (1..s).step_by(2).map(|y| (y, actual_records(&BigUint::from(y), 12))).collect();
        sources += u64::try_from(paths.len()).expect("small");
        records += paths.iter().map(|(_, p)| u64::try_from(p.len()).expect("small")).sum::<u64>();
        for m in [1u64, 2] {
            let q = 3u64.pow(u32::try_from(m).expect("small"));
            let big_n = 3u64.pow(u32::try_from(n - m).expect("small"));
            for h in [4u64, 8, 12] {
                let mm = 1u64 << h;
                let u = big_n % mm;
                let delta = fr(bi(u * (mm - u)), bi(mm * big_n));
                let small_mass = fr(bi(total.min((3u64.pow(u32::try_from(h).expect("small")) + 1) / 2)), bi(total));
                let error = fr(bi(mm + 1), bi(big_n)) + fr(bi(h), bi(6 * total));
                for j in [2u64, 8, 32] {
                    let mut observed: BTreeMap<(u64, i64, i64), u64> = BTreeMap::new();
                    let model = &reference[&(m, h, j)];
                    for (y, path) in &paths {
                        let (b, z) = if path.len() >= usize::try_from(m).expect("small")
                            && path[usize::try_from(m - 1).expect("small")].0 <= h
                        {
                            let endpoint = path[usize::try_from(m - 1).expect("small")].2.to_u64().expect("small");
                            let b = j.checked_mul(endpoint).expect("no overflow") / s;
                            assert!(b < j);
                            (signed(b), signed(endpoint % q))
                        } else {
                            (CENSORED, CENSORED)
                        };
                        *observed.entry((y % q, b, z)).or_insert(0) += 1;
                    }
                    let mut adjustment = Fraction::zero();
                    for ((_, b, z), count) in &observed {
                        let p = fr(bi(*count), bi(total));
                        let reference_mass = model.get(&(*b, *z)).cloned().unwrap_or_else(Fraction::zero) / fr(bi(q), 1);
                        adjustment += (&p - &reference_mass).abs() - &reference_mass;
                    }
                    let distance = (Fraction::one() + adjustment) / int(2);
                    let bound = &delta + &small_mass + int(2 * signed(j + 1)) * fr(bi(mm), bi(q)) * &error;
                    assert!(!distance.is_negative() && distance <= Fraction::one() && distance <= bound);
                    rows.push(PhysicalRow {
                        depth: n,
                        initial_and_final_residue_depth: m,
                        records: m,
                        clock: h,
                        physical_height_bins: j,
                        joint_cells: observed.len(),
                        censored_correlated_model_tv: distance.to_string(),
                        finite_bound: bound.to_string(),
                        bound_below_one: bound < Fraction::one(),
                    });
                }
            }
        }
    }
    Physical {
        uniform_odd_sources: sources,
        replayed_odd_records: records,
        censored_physical_transfer_checks: rows.len(),
        informative_bounds: rows.iter().filter(|r| r.bound_below_one).count(),
        observed_joint_cells: rows.iter().map(|r| r.joint_cells).sum(),
        population: "Complete uniform odd intervals below 2*3^n for 4<=n<=10; not canonical word sampling",
        comparison: "Both laws censored at the same clock; correlated model retains scale/residue dependence",
        rows,
    }
}

#[derive(Serialize)]
struct Finite<'a> {
    moment_certificate: &'a Moments,
    stopped_fair_bits: &'a Stopped,
    translation_kernels: &'a Translations,
    block_enumeration: &'a Words,
    finite_dependence: &'a Dependence,
    actual_physical_transfer: &'a Physical,
}

#[derive(Serialize)]
struct Summary {
    kernel_roots: usize,
    moment_clock_cutoff: u64,
    shape_bit_matches: usize,
    stopped_fair_words: u64,
    translation_checks: usize,
    valuation_words: u64,
    positive_full_model_dependence_bounds: usize,
    uniform_odd_sources: u64,
    censored_physical_transfer_checks: usize,
    informative_actual_bounds: usize,
}

#[derive(Serialize)]
struct Dependencies {
    stochastic_model: [&'static str; 1],
    actual_independent_gap_law: [&'static str; 2],
    actual_central_law: [&'static str; 3],
}

#[derive(Serialize)]
struct Report<'a> {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: &'a Summary,
    written_claims: [&'static str; 5],
    analytic_dependencies: Dependencies,
    not_kernel_formalized: [&'static str; 4],
    not_proved: [&'static str; 4],
    finite_evidence_limits: [&'static str; 3],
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
    let (moments, shapes) = moment_certificate();
    let stopped = stopped_bit_checks();
    let translations = translation_checks();
    let words = block_enumeration_check(&shapes);
    println!("Kernel, two moment recurrences, finite stopping identities and translation checks passed.");
    let dependence = dependence_checks(&shapes);
    println!("Exact scale-statistic/residue convolutions and full-model lower bounds passed.");
    let actual = actual_physical_checks();
    let finite = Finite {
        moment_certificate: &moments,
        stopped_fair_bits: &stopped,
        translation_kernels: &translations,
        block_enumeration: &words,
        finite_dependence: &dependence,
        actual_physical_transfer: &actual,
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let summary = Summary {
        kernel_roots: build.roots,
        moment_clock_cutoff: moments.clock_cutoff,
        shape_bit_matches: moments.independent_shape_bit_matches,
        stopped_fair_words: stopped.fair_words,
        translation_checks: translations.negative_binomial_translation_checks,
        valuation_words: words.valuation_words,
        positive_full_model_dependence_bounds: dependence.positive_full_model_lower_bounds,
        uniform_odd_sources: actual.uniform_odd_sources,
        censored_physical_transfer_checks: actual.censored_physical_transfer_checks,
        informative_actual_bounds: actual.informative_bounds,
    };
    let mut files: Vec<String> = [
        "docs/RECORD-SCALE-MIXING.md",
        "lean/RecordScaleMixing.lean",
        "src/bin/verify-record-scale-mixing.rs",
        "CollatzAffine.lean",
        "lean/RecordWaitingLaw.lean",
        "lean/RecordRenewal.lean",
        "lean/RecordStationarity.lean",
        "lean/RecordHeightTransport.lean",
        "src/record_waiting_law.rs",
        "src/record_stationarity.rs",
        "src/record_height_transport.rs",
        "docs/RECORD-WAITING-LAW.md",
        "docs/RECORD-STATIONARITY.md",
        "docs/RECORD-HEIGHT-TRANSPORT.md",
        "results/record-waiting-law/finite-checks.json",
        "results/record-scale-mixing/axioms.txt",
        "results/record-scale-mixing/finite-checks.json",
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
            "Independent geometric excess clock and Var(A-2K)=E(A)",
            "Explicit two-dimensional translation smoothing of accumulated record marks",
            "Scale/residue and physical-height/residue dependence is Theta(r^-1/2) at fixed depth",
            "Conditional coarse residue control after selecting actual physical height bins",
            "Actual binned physical-height/residue dependence is Theta(n^-1/2) at fixed depth under the stated inputs",
        ],
        analytic_dependencies: Dependencies {
            stochastic_model: ["Written stopping limit, moment remainders, couplings and characteristic expansions"],
            actual_independent_gap_law: ["Tao mixing", "previous written density and height-transport results"],
            actual_central_law: [
                "Tao mixing",
                "written premise (J)",
                "previous written density and height-transport results",
            ],
        },
        not_kernel_formalized: [
            "Infinite moment and covariance bounds",
            "Translation-coupling probability theorem",
            "Characteristic-function lower limit",
            "Actual-population asymptotic and conditional claims",
        ],
        not_proved: [
            "Fresh canonical restart at the smaller physical height",
            "Control of all finer integer digits",
            "Unrestricted rare-event conditioning",
            "Exclusion of individual infinite waits, all cycles or divergence",
        ],
        finite_evidence_limits: [
            "Truncated dependence calculations retain their comparison error",
            "Actual finite transfer uses uniform odd intervals and a correlated censored model",
            "Finite numerical laws do not establish the infinite square-root theorem",
        ],
        censoring: "Finite nonentry is censored, never classified as infinite",
        commands: [format!("cargo run --release --locked --bin verify-record-scale-mixing -- --threads {threads}")],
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
