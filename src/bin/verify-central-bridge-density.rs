//! Exact finite checks for fixed-total energy and central Syracuse densities: a fresh Lean build and
//! axiom audit of `lean/CentralBridgeDensity.lean`, then exact rational and integer replays of the
//! fixed-total coefficient identities, the negative-binomial ratios, the prefix couplings, the
//! central fixed-total laws and the first-digit laws. The joint-mixing input, interpolation and
//! limits are written arguments; these computations are not a proof of those analytic statements
//! or of Collatz.
//!
//! Reproduces the output of the Python script `verify_central_bridge_density.py`, which it replaces.

use collatz_search::python_float::{PyFloat, quotient, round};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/central-bridge-density";
const SOURCE: &str = "lean/CentralBridgeDensity.lean";
const SELF_PATH: &str = "src/bin/verify-central-bridge-density.rs";
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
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

/// An exact fraction like Python's `Fraction`, except that it is reduced only when printed or
/// asked for its parts. The denominator is always positive. Comparisons cross-multiply.
#[derive(Clone)]
struct Frac {
    n: BigInt,
    d: BigInt,
}

impl Frac {
    fn new(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Frac {
        let (n, d) = (n.into(), d.into());
        assert!(!d.is_zero(), "zero denominator");
        if d < BigInt::zero() { Frac { n: -n, d: -d } } else { Frac { n, d } }
    }

    fn int(n: impl Into<BigInt>) -> Frac {
        Frac { n: n.into(), d: BigInt::one() }
    }

    fn add(&self, o: &Frac) -> Frac {
        Frac { n: &self.n * &o.d + &o.n * &self.d, d: &self.d * &o.d }
    }

    fn sub(&self, o: &Frac) -> Frac {
        Frac { n: &self.n * &o.d - &o.n * &self.d, d: &self.d * &o.d }
    }

    fn mul(&self, o: &Frac) -> Frac {
        Frac { n: &self.n * &o.n, d: &self.d * &o.d }
    }

    fn pow(&self, e: u32) -> Frac {
        Frac { n: self.n.pow(e), d: self.d.pow(e) }
    }

    /// The reduced numerator and denominator (non-negative values only are reduced here).
    fn parts(&self) -> (BigUint, BigUint) {
        assert!(self.n >= BigInt::zero(), "negative fraction");
        let (mut a, mut b) = (self.n.magnitude().clone(), self.d.magnitude().clone());
        if a.is_zero() {
            return (a, BigUint::one());
        }
        let shift = a.trailing_zeros().unwrap().min(b.trailing_zeros().unwrap());
        a >>= shift;
        b >>= shift;
        // A power of two next to an odd numerator (or 1) has no common factor left.
        if b.trailing_zeros() != Some(b.bits() - 1) {
            let (mut x, mut y) = (a.clone(), b.clone());
            while !y.is_zero() {
                let r = &x % &y;
                x = y;
                y = r;
            }
            a /= &x;
            b /= &x;
        }
        (a, b)
    }

    fn to_f64(&self) -> f64 {
        quotient(&self.n, &self.d)
    }
}

impl PartialEq for Frac {
    fn eq(&self, o: &Frac) -> bool {
        &self.n * &o.d == &o.n * &self.d
    }
}

impl PartialOrd for Frac {
    fn partial_cmp(&self, o: &Frac) -> Option<Ordering> {
        Some((&self.n * &o.d).cmp(&(&o.n * &self.d)))
    }
}

/// Python's `str(Fraction)`: `n/d`, or `n` when the denominator is 1.
impl std::fmt::Display for Frac {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let (n, d) = self.parts();
        if d.is_one() { write!(f, "{n}") } else { write!(f, "{n}/{d}") }
    }
}

fn fr(n: u64, d: u64) -> Frac {
    Frac::new(n, d)
}

fn two_pow(e: u64) -> BigInt {
    BigInt::one() << e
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

/// `math.comb(n, k)`, exactly.
fn comb(n: u64, k: u64) -> BigUint {
    if k > n {
        return BigUint::zero();
    }
    let k = k.min(n - k);
    let mut result = BigUint::one();
    for i in 1..=k {
        result = result * (n - k + i) / i;
    }
    result
}

/// `a * x / y`, which must be exact.
fn exact_ratio(a: &BigUint, x: u64, y: u64) -> BigUint {
    let top = a * x;
    let q = &top / y;
    assert!(&q * y == top, "inexact binomial step");
    q
}

/// C(n-1, k) from C(n, k), for n > k.
fn comb_down(c: &BigUint, n: u64, k: u64) -> BigUint {
    assert!(n > k);
    exact_ratio(c, n - k, n)
}

/// `math.isqrt`, with the defining inequality checked.
fn isqrt(n: &BigUint) -> BigUint {
    let r = n.sqrt();
    assert!(&r * &r <= *n && *n < (&r + 1u8) * (&r + 1u8));
    r
}

/// `pow(2, -exponent, modulus)` for an odd modulus.
fn inverse_power_of_two(exponent: u64, modulus: &BigUint) -> BigUint {
    assert!(modulus.bit(0), "modulus must be odd");
    ((modulus + 1u8) >> 1u32).modpow(&BigUint::from(exponent), modulus)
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

fn pow3(e: u64) -> u64 {
    3u64.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

/// The three parent records must have passed and every file they pin must still match.
#[derive(Serialize)]
struct Parent {
    files: usize,
    record_sha256: String,
}

fn authenticate() -> Ordered<Parent> {
    let mut counts = Vec::new();
    for name in ["central-moment-barrier", "integer-horizon-transition", "syracuse-energy"] {
        let p = root(&format!("results/{name}/verification.json"));
        let rec: serde_json::Value = serde_json::from_str(&fs::read_to_string(&p).unwrap()).unwrap();
        assert!(rec["status"] == "passed");
        let pinned = rec["sha256"].as_object().expect("sha256 is a map");
        for (file, digest) in pinned {
            assert!(sha(&root(file)) == digest.as_str().unwrap(), "{name} {file}");
        }
        counts.push((name.to_string(), Parent { files: pinned.len(), record_sha256: sha(&p) }));
    }
    Ordered(counts)
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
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
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 17);
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("central-bridge-density-");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(tmp.0.join("CentralBridgeDensity.olean"))
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let body: String = roots.iter().map(|name| format!("#print axioms CentralBridgeDensity.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import CentralBridgeDensity\n{body}")).unwrap();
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
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// `central(n)` = C(2n-1, n-1) / 4^n.
fn central(n: u64) -> Frac {
    Frac::new(BigInt::from(comb(2 * n - 1, n - 1)), BigInt::one() << (2 * n))
}

#[derive(Serialize)]
struct CoefficientRow {
    n: u64,
    t: u64,
    words: u64,
    coefficient_from_integer_numerators: String,
    unnormalized_collision_energy: String,
}

#[derive(Serialize)]
struct FixedTotal {
    max_total: u64,
    enumerated_words: u64,
    coefficient_identities: usize,
    fibre_rank_checks: u64,
    largest_coefficient_in_finite_range: String,
    rows: Vec<CoefficientRow>,
}

/// Enumerate the integer numerator directly, appending the innermost gap.
fn walk(buckets: &mut HashMap<(u64, u64), Vec<u64>>, max_total: u64, n: u64, t: u64, numerator: u64) {
    if n > 0 {
        buckets.entry((n, t)).or_default().push(numerator);
    }
    for a in 1..=max_total - t {
        let next = (numerator.checked_mul(1u64 << a).expect("no overflow")).checked_add(pow3(n)).expect("no overflow");
        walk(buckets, max_total, n + 1, t + a, next);
    }
}

fn fixed_total_coefficients() -> FixedTotal {
    let max_total = 18u64;
    let mut buckets: HashMap<(u64, u64), Vec<u64>> = HashMap::new();
    walk(&mut buckets, max_total, 0, 0, 0);
    // Every fraction below is an integer multiple of 1 / 4^max_total.
    let scale = 1i128 << (2 * max_total);
    let at = |x: u128, t: u64| -> i128 {
        i128::try_from(x).expect("fits").checked_mul(1i128 << (2 * (max_total - t))).expect("no overflow")
    };
    let mut rows = Vec::new();
    let (mut words, mut fibres) = (0u64, 0u64);
    let mut max_h = 0i128;
    for n in 1..=max_total {
        let q = u128::from(pow3(n));
        let mut difference = 0i128;
        for t in n..=max_total {
            let nums = &buckets[&(n, t)];
            let count = u64::try_from(comb(t - 1, n - 1)).expect("fits");
            let distinct: BTreeSet<u64> = nums.iter().copied().collect();
            assert!(u64::try_from(nums.len()).unwrap() == count && distinct.len() == nums.len());
            let mut residue_counts: HashMap<u128, u128> = HashMap::new();
            let mut residue_sums: HashMap<u128, u128> = HashMap::new();
            for &x in nums {
                let x = u128::from(x);
                *residue_counts.entry(x % q).or_insert(0) += 1;
                *residue_sums.entry(x % q).or_insert(0) += x;
            }
            for (r, &c) in &residue_counts {
                assert!(q * c * c <= q * c + 2 * residue_sums[r]);
                fibres += 1;
            }
            let total: u128 = nums.iter().map(|&x| u128::from(x)).sum();
            let g = at(q * u128::from(count), t);
            let v = i128::try_from(count).unwrap() * (1i128 << (2 * max_total - t));
            let previous = difference;
            difference += g - v;
            let by_words = at(q * u128::from(count) + 2 * total, t);
            let by_cdfs = difference + 2 * g - v;
            assert!(by_words == by_cdfs && by_cdfs == g + 2 * difference - previous);
            assert!(difference <= scale && g <= scale && v >= 0);
            let energy = at(q * residue_counts.values().map(|c| c * c).sum::<u128>(), t);
            assert!(0 <= energy && energy <= by_words && by_words <= 3 * scale);
            max_h = max_h.max(by_words);
            rows.push(CoefficientRow {
                n,
                t,
                words: count,
                coefficient_from_integer_numerators: Frac::new(by_words, scale).to_string(),
                unnormalized_collision_energy: Frac::new(energy, scale).to_string(),
            });
            words += count;
        }
    }
    assert!(words == (1u64 << max_total) - 1);
    FixedTotal {
        max_total,
        enumerated_words: words,
        coefficient_identities: rows.len(),
        fibre_rank_checks: fibres,
        largest_coefficient_in_finite_range: Frac::new(max_h, scale).to_string(),
        rows,
    }
}

#[derive(Serialize)]
struct Probabilities {
    negative_binomial_ratio_checks: u64,
    point_mass_mode_checks: u64,
    central_recurrence_and_lower_bounds: u64,
    prefix_likelihood_checks: u64,
    largest_prefix_likelihood: String,
}

fn probability_ratios() -> Probabilities {
    let (mut ratios, mut modes, mut prefixes) = (0u64, 0u64, 0u64);
    let mut worst_prefix = Frac::int(0);
    for r in 1..=128u64 {
        let mut p = Frac::new(1, two_pow(r));
        let mode = Frac::new(BigInt::from(comb(2 * r - 2, r - 1)), two_pow(2 * r - 1));
        assert!(mode <= Frac::int(2).mul(&central(r)));
        for t in r..=4 * r {
            assert!(p == Frac::new(BigInt::from(comb(t - 1, r - 1)), two_pow(t)));
            assert!(p <= mode);
            let next = p.mul(&fr(t, 2 * (t + 1 - r)));
            assert!(Frac::int(2 * (t + 1 - r)).mul(&next) == Frac::int(t).mul(&p));
            p = next;
            ratios += 1;
            modes += 1;
        }
    }
    for n in 1..=2048u64 {
        assert!(Frac::int(2 * (n + 1)).mul(&central(n + 1)) == Frac::int(2 * n + 1).mul(&central(n)));
        assert!(Frac::int(4 * n).mul(&central(n)) >= Frac::int(1));
    }
    let mut sizes: Vec<u64> = (2..65).collect();
    sizes.extend([128, 256, 512, 1024]);
    for n in sizes {
        let ms: Vec<u64> = if n <= 64 {
            (1..=n / 2).collect()
        } else {
            BTreeSet::from([1, 2, 8, 16, n / 4, n / 2]).into_iter().collect()
        };
        let den = comb(2 * n - 1, n - 1);
        for m in ms {
            // comb(2n-s-1, n-m-1), stepped along s from the first value.
            let k = n - m - 1;
            let mut c = comb(2 * n - m - 1, k);
            for s in m..=n + m {
                let num = BigInt::from(&c << s);
                assert!(num <= BigInt::from(&den * 4u8));
                let ratio = Frac::new(num, BigInt::from(den.clone()));
                if ratio > worst_prefix {
                    worst_prefix = ratio;
                }
                prefixes += 1;
                if s < n + m {
                    c = comb_down(&c, 2 * n - s - 1, k);
                }
            }
        }
    }
    Probabilities {
        negative_binomial_ratio_checks: ratios,
        point_mass_mode_checks: modes,
        central_recurrence_and_lower_bounds: 2048,
        prefix_likelihood_checks: prefixes,
        largest_prefix_likelihood: worst_prefix.to_string(),
    }
}

#[derive(Serialize)]
struct CouplingRow {
    n: u64,
    m: u64,
    prefix_total_variation: String,
    coupling_upper_bound: String,
    nontrivial_upper_bound: bool,
}

#[derive(Serialize)]
struct Couplings {
    exact_comparisons: usize,
    nontrivial_bounds: usize,
    rows: Vec<CouplingRow>,
}

fn prefix_couplings() -> Couplings {
    let mut rows = Vec::new();
    for n in [4u64, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] {
        for m in [1u64, 2, 4, 8, 16] {
            if 2 * m + 1 > n {
                continue;
            }
            let den = comb(2 * n - 1, n - 1);
            // All masses are integer multiples of 1 / (2^(n+m) den).
            let scale = &den << (n + m);
            let (mut independent, mut conditional, mut variation) = (BigUint::zero(), BigUint::zero(), BigUint::zero());
            let k = n - m - 1;
            let mut tail = comb(2 * n - m - 1, k);
            for s in m..=n + m {
                let prefix_count = comb(s - 1, m - 1);
                let old = &prefix_count * &den << (n + m - s);
                let new = &prefix_count * &tail << (n + m);
                independent += &old;
                conditional += &new;
                variation += if new > old { &new - &old } else { &old - &new };
                if s < n + m {
                    tail = comb_down(&tail, 2 * n - s - 1, k);
                }
            }
            assert!(conditional == scale && independent <= scale);
            let variation = Frac::new(BigInt::from(variation + &scale - independent), BigInt::from(&scale * 2u8));
            let cap = fr(8 * m * m, 2 * n - 1).add(&Frac::int(5).mul(&fr(81, 128).pow(u32::try_from(m).unwrap())));
            assert!(variation <= cap);
            rows.push(CouplingRow {
                n,
                m,
                prefix_total_variation: variation.to_string(),
                coupling_upper_bound: cap.to_string(),
                nontrivial_upper_bound: cap < Frac::int(1),
            });
        }
    }
    Couplings {
        exact_comparisons: rows.len(),
        nontrivial_bounds: rows.iter().filter(|r| r.nontrivial_upper_bound).count(),
        rows,
    }
}

/// The counts of the residues mod 3^n of the central fixed-total words.
fn fixed_total_law(n: u64) -> HashMap<u64, u64> {
    let q = pow3(n);
    let modulus = BigUint::from(q);
    let inv: Vec<u64> =
        (0..=2 * n).map(|s| u64::try_from(inverse_power_of_two(s, &modulus)).expect("fits")).collect();
    let three: Vec<u64> = (0..n).map(pow3).collect();
    let mut counts = HashMap::new();
    #[allow(clippy::too_many_arguments)]
    fn go(counts: &mut HashMap<u64, u64>, inv: &[u64], three: &[u64], n: u64, q: u64, i: u64, s: u64, value: u64) {
        let (iu, step) = (usize::try_from(i).unwrap(), |value: u64, i: usize, s: u64| {
            value + three[i].checked_mul(inv[usize::try_from(s).unwrap()]).expect("no overflow")
        });
        if i == n - 1 {
            *counts.entry(step(value, iu, 2 * n) % q).or_insert(0) += 1;
            return;
        }
        for a in 1..=2 * n - s - (n - i - 1) {
            go(counts, inv, three, n, q, i + 1, s + a, step(value, iu, s + a) % q);
        }
    }
    go(&mut counts, &inv, &three, n, q, 0, 0, 0);
    assert!(BigUint::from(counts.values().sum::<u64>()) == comb(2 * n - 1, n - 1));
    counts
}

fn short_prefix_projection(n: u64, m: u64) -> BTreeMap<u64, BigUint> {
    let q = pow3(m);
    let modulus = BigUint::from(q);
    let inv: Vec<u64> =
        (0..=n + m).map(|s| u64::try_from(inverse_power_of_two(s, &modulus)).expect("fits")).collect();
    let three: Vec<u64> = (0..m).map(pow3).collect();
    let mut counts = BTreeMap::new();
    #[allow(clippy::too_many_arguments)]
    fn go(counts: &mut BTreeMap<u64, BigUint>, inv: &[u64], three: &[u64], p: (u64, u64, u64), i: u64, s: u64, v: u64) {
        let (n, m, q) = p;
        if i == m {
            *counts.entry(v).or_insert_with(BigUint::zero) += comb(2 * n - s - 1, n - m - 1);
            return;
        }
        for a in 1..=n + m - s - (m - i - 1) {
            let inc = three[usize::try_from(i).unwrap()].checked_mul(inv[usize::try_from(s + a).unwrap()]).expect("no overflow");
            go(counts, inv, three, p, i + 1, s + a, (v + inc) % q);
        }
    }
    go(&mut counts, &inv, &three, (n, m, q), 0, 0, 0);
    counts
}

/// The integer a and the interval end a or a+1 with a^2 <= n scale^2 <= end^2.
fn root_interval(n: &BigUint, scale: &BigUint) -> (BigUint, BigUint) {
    let target = n * scale * scale;
    let a = isqrt(&target);
    let high = if &a * &a == target { a.clone() } else { &a + 1u8 };
    (a, high)
}

/// Rigorous rational enclosure of q sum(c^(3/2)) / D^(3/2).
fn moment_3_over_2(counts: &HashMap<u64, u64>, q: u64, den: &BigUint) -> (Frac, Frac) {
    let scale = BigUint::one() << 40u32;
    let (mut lo, mut hi) = (BigUint::zero(), BigUint::zero());
    for &c in counts.values() {
        let c = BigUint::from(c);
        let (a, b) = root_interval(&c, &scale);
        lo += &c * a;
        hi += &c * b;
    }
    let (qlo, qhi) = root_interval(&BigUint::from(q), &scale);
    let (dlo, dhi) = root_interval(den, &scale);
    (
        Frac::new(BigInt::from(qlo * lo), BigInt::from(&scale * den * dhi)),
        Frac::new(BigInt::from(qhi * hi), BigInt::from(&scale * den * dlo)),
    )
}

#[derive(Serialize)]
struct LawRow {
    n: u64,
    word_count: u64,
    nonzero_residues: usize,
    mark_mass: String,
    conditional_second_moment: String,
    #[serde(rename = "conditional_3_over_2_moment_lower")]
    lower: String,
    #[serde(rename = "conditional_3_over_2_moment_upper")]
    upper: String,
    first_ternary_class_one_mass: String,
}

#[derive(Serialize)]
struct CentralLaws {
    max_depth: u64,
    enumerated_words: u64,
    independent_prefix_projection_checks: u64,
    rows: Vec<LawRow>,
}

fn central_laws(max_n: u64) -> CentralLaws {
    let mut rows = Vec::new();
    let (mut words, mut projection_checks) = (0u64, 0u64);
    for n in 1..=max_n {
        let (q, den) = (pow3(n), comb(2 * n - 1, n - 1));
        let counts = fixed_total_law(n);
        assert!(counts.keys().all(|r| r % 3 != 0));
        let squares: BigUint = counts.values().map(|&c| BigUint::from(c) * c).sum();
        let second = Frac::new(BigInt::from(q) * BigInt::from(squares), BigInt::from(&den * &den));
        assert!(central(n).pow(2).mul(&second) <= Frac::int(3));
        assert!(second <= Frac::int(48 * n * n));
        let (lo, hi) = moment_3_over_2(&counts, q, &den);
        assert!(lo <= hi && hi.sub(&lo) < Frac::new(1, 100_000_000));
        if n >= 2 {
            let m = n / 2;
            let mut projection: BTreeMap<u64, BigUint> = BTreeMap::new();
            for (r, &c) in &counts {
                *projection.entry(r % pow3(m)).or_insert_with(BigUint::zero) += c;
            }
            assert!(projection == short_prefix_projection(n, m));
            projection_checks += 1;
        }
        let one: u64 = counts.iter().filter(|(r, _)| *r % 3 == 1).map(|(_, c)| c).sum();
        let word_count = u64::try_from(&den).expect("fits");
        rows.push(LawRow {
            n,
            word_count,
            nonzero_residues: counts.len(),
            mark_mass: central(n).to_string(),
            conditional_second_moment: second.to_string(),
            lower: lo.to_string(),
            upper: hi.to_string(),
            first_ternary_class_one_mass: Frac::new(BigInt::from(one), BigInt::from(den)).to_string(),
        });
        words += word_count;
    }
    CentralLaws { max_depth: max_n, enumerated_words: words, independent_prefix_projection_checks: projection_checks, rows }
}

#[derive(Serialize)]
struct BiasRow {
    n: u64,
    n_times_bias_decimal_illustration: PyFloat,
    n_squared_remainder_decimal_illustration: PyFloat,
    exact_positive_remainder_below_one_sixteenth: bool,
}

#[derive(Serialize)]
struct FirstDigit {
    exact_first_digit_laws: u64,
    max_depth: u64,
    note: &'static str,
    illustrations: Vec<BiasRow>,
}

fn first_digit_bias() -> FirstDigit {
    let mut rows = Vec::new();
    let mut cases = 0u64;
    let mut sizes: Vec<u64> = (2..513).collect();
    sizes.extend([1024, 2048, 4096, 8192]);
    for n in sizes {
        let den = comb(2 * n - 1, n - 1);
        let mut count = comb(2 * n - 2, n - 2);
        let (mut even, mut total) = (BigUint::zero(), BigUint::zero());
        for k in 1..=n + 1 {
            total += &count;
            if k % 2 == 0 {
                even += &count;
            }
            if k < n + 1 {
                // count * (n-k+1) / (2n-k-1), which must be exact
                count = exact_ratio(&count, n - k + 1, 2 * n - k - 1);
            }
        }
        assert!(total == den);
        let p = Frac::new(BigInt::from(even), BigInt::from(den));
        let scaled = Frac::int(n).mul(&p.sub(&fr(1, 3)));
        let remainder = Frac::int(n * n).mul(&p.sub(&fr(1, 3)).sub(&fr(4, 27 * n)));
        if n >= 16 {
            assert!(Frac::int(0) < remainder && remainder < fr(1, 16));
        }
        if n & (n - 1) == 0 {
            rows.push(BiasRow {
                n,
                n_times_bias_decimal_illustration: PyFloat(scaled.to_f64()),
                n_squared_remainder_decimal_illustration: PyFloat(remainder.to_f64()),
                exact_positive_remainder_below_one_sixteenth: n >= 16,
            });
        }
        cases += 1;
    }
    FirstDigit {
        exact_first_digit_laws: cases,
        max_depth: 8192,
        note: "finite inequalities do not prove the asymptotic expansion",
        illustrations: rows,
    }
}

#[derive(Serialize)]
struct Finite {
    fixed_total_coefficients: FixedTotal,
    probabilities: Probabilities,
    couplings: Couplings,
    central_laws: CentralLaws,
    first_digit_bias: FirstDigit,
}

#[derive(Serialize)]
struct FiniteSummary {
    negative_binomial_ratio_checks: u64,
    point_mass_mode_checks: u64,
    central_recurrence_and_lower_bounds: u64,
    prefix_likelihood_checks: u64,
    largest_prefix_likelihood: String,
    all_total_words: u64,
    coefficient_identities: usize,
    fibre_rank_checks: u64,
    prefix_coupling_comparisons: usize,
    nontrivial_prefix_coupling_bounds: usize,
    central_words: u64,
    max_central_depth: u64,
    prefix_projection_checks: u64,
    first_digit_laws: u64,
    max_first_digit_depth: u64,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: FiniteSummary,
    written_claim: &'static str,
    unconditional_written_claim: &'static str,
    analytic_dependencies: [&'static str; 2],
    analytic_dependencies_scope: &'static str,
    not_kernel_formalized: [&'static str; 7],
    not_proved: [&'static str; 4],
    commands: [String; 1],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_summary: &'a FiniteSummary,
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
    while let Some(arg) = args.next() {
        if arg == "--lean" {
            lean = Some(args.next().expect("--lean needs a value"));
        } else if let Some(v) = arg.strip_prefix("--lean=") {
            lean = Some(v.to_string());
        } else if arg == "--threads" {
            threads = args.next().expect("--threads needs a value").parse().expect("--threads needs an integer");
        } else if let Some(v) = arg.strip_prefix("--threads=") {
            threads = v.parse().expect("--threads needs an integer");
        } else if arg == "--max-depth" {
            max_depth = args.next().expect("--max-depth needs a value").parse().expect("--max-depth needs an integer");
        } else if let Some(v) = arg.strip_prefix("--max-depth=") {
            max_depth = v.parse().expect("--max-depth needs an integer");
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    assert!((2..=16).contains(&max_depth));
    let max_depth = u64::try_from(max_depth).unwrap();
    fs::create_dir_all(root(OUT)).unwrap();
    let parents = authenticate();
    let build = kernel(&lean, threads);
    let finite = Finite {
        fixed_total_coefficients: fixed_total_coefficients(),
        probabilities: probability_ratios(),
        couplings: prefix_couplings(),
        central_laws: central_laws(max_depth),
        first_digit_bias: first_digit_bias(),
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let mut files: Vec<String> = [
        "docs/CENTRAL-BRIDGE-DENSITY.md", "lean/CentralBridgeDensity.lean", SELF_PATH,
        "results/central-bridge-density/axioms.txt", "results/central-bridge-density/finite-checks.json",
        "docs/CENTRAL-MOMENT-BARRIER.md", "docs/INTEGER-HORIZON-TRANSITION.md",
        "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/PROFINITE-ERGODICITY.md",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    files.extend(parents.0.iter().map(|(name, _)| format!("results/{name}/verification.json")));
    let p = &finite.probabilities;
    let summary = FiniteSummary {
        negative_binomial_ratio_checks: p.negative_binomial_ratio_checks,
        point_mass_mode_checks: p.point_mass_mode_checks,
        central_recurrence_and_lower_bounds: p.central_recurrence_and_lower_bounds,
        prefix_likelihood_checks: p.prefix_likelihood_checks,
        largest_prefix_likelihood: p.largest_prefix_likelihood.clone(),
        all_total_words: finite.fixed_total_coefficients.enumerated_words,
        coefficient_identities: finite.fixed_total_coefficients.coefficient_identities,
        fibre_rank_checks: finite.fixed_total_coefficients.fibre_rank_checks,
        prefix_coupling_comparisons: finite.couplings.exact_comparisons,
        nontrivial_prefix_coupling_bounds: finite.couplings.nontrivial_bounds,
        central_words: finite.central_laws.enumerated_words,
        max_central_depth: max_depth,
        prefix_projection_checks: finite.central_laws.independent_prefix_projection_checks,
        first_digit_laws: finite.first_digit_bias.exact_first_digit_laws,
        max_first_digit_depth: 8192,
    };
    let roots = build.roots;
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        conjecture_status: "unresolved",
        kernel: build,
        authenticated_inputs: parents,
        finite_summary: summary,
        written_claim: "Conditional central densities converge in every Lp, 1<=p<2; transfer below exponent 1/2 has constant normalized cost",
        unconditional_written_claim: "Every fixed-total unnormalized collision energy is at most 3, by an exact coefficient identity",
        analytic_dependencies: [
            "WRITTEN joint fixed-total fine-scale mixing (J)",
            "WRITTEN unconditioned subcritical Lp convergence using Tao's external mixing",
        ],
        analytic_dependencies_scope: "Central-density convergence only; the fixed-total energy bound has no mixing premise",
        not_kernel_formalized: [
            "formal power series identification and coefficient extraction",
            "fixed-total fibre probability assembly",
            "binomial table identification",
            "probability coupling",
            "Lp interpolation and limits",
            "first-digit Taylor expansion",
            "integer-mark probability assembly",
        ],
        not_proved: [
            "mixing under ascent conditioning",
            "critical weak L2 transfer",
            "linear minimum-tail bound",
            "Collatz convergence or divergence",
        ],
        commands: [format!("cargo run --release --locked --bin verify-central-bridge-density -- --threads {threads} --max-depth {max_depth}")],
        sha256: Ordered(files.iter().map(|f| (f.clone(), sha(&root(f)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&record) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: "passed",
            kernel_roots: roots,
            finite_summary: &record.finite_summary,
            manifest_entries: files.len(),
            conjecture_status: "unresolved",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stepped_binomials_match_comb() {
        let (n, k) = (12u64, 4u64);
        let mut c = comb(n, k);
        for top in (k + 1..=n).rev() {
            c = comb_down(&c, top, k);
        }
        assert!(c == comb(k, k));
    }

    #[test]
    fn fractions_print_like_python() {
        assert_eq!(Frac::new(6, 8).to_string(), "3/4");
        assert_eq!(Frac::new(8, 4).to_string(), "2");
        assert_eq!(Frac::new(0, 5).to_string(), "0");
    }

    #[test]
    fn small_laws_agree() {
        let counts = fixed_total_law(2);
        assert_eq!(counts.values().sum::<u64>(), 3);
        let projection: BTreeMap<u64, BigUint> = short_prefix_projection(2, 1);
        assert_eq!(projection.values().sum::<BigUint>(), BigUint::from(3u8));
    }
}
