//! Exact finite checks for the written central-mark transfer obstruction: a fresh Lean build and
//! axiom audit of `lean/CentralMomentBarrier.lean`, then exact rational and integer replays of the
//! bounded-gap moments, the central binomial tails, the central marginals and the embedded
//! prefixes. No finite enumeration establishes the real moment theorem or the large target set's
//! existence; those arguments are supplied in the companion note.
//!
//! Reproduces the output of the Python script `verify_central_moment_barrier.py`, which it replaces.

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
const OUT: &str = "results/central-moment-barrier";
const SOURCE: &str = "lean/CentralMomentBarrier.lean";
const SELF_PATH: &str = "src/bin/verify-central-moment-barrier.rs";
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

/// SHA-256 of the big-endian bytes of `n`, with no bytes at all for zero (Python's `to_bytes`).
fn integer_sha(n: &BigUint) -> String {
    hex(&if n.is_zero() { Vec::new() } else { n.to_bytes_be() })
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

    fn div(&self, o: &Frac) -> Frac {
        Frac::new(&self.n * &o.d, &self.d * &o.n)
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

/// C(n+1, k) from C(n, k).
fn comb_up(c: &BigUint, n: u64, k: u64) -> BigUint {
    assert!(n + 1 > k);
    exact_ratio(c, n + 1, n + 1 - k)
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

/// `pow(a, -1, m)`, by the extended Euclidean algorithm.
fn inverse_mod(a: &BigInt, m: &BigInt) -> BigInt {
    let (mut r0, mut r1) = (m.clone(), a % m);
    let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
    while !r1.is_zero() {
        let q = &r0 / &r1;
        (r0, r1) = (r1.clone(), &r0 - &q * &r1);
        (t0, t1) = (t1.clone(), &t0 - &q * &t1);
    }
    assert!(r0.is_one(), "not invertible");
    ((t0 % m) + m) % m
}

fn outer_residue(word: &[u64], modulus: &BigUint) -> BigUint {
    let (mut total, mut value, mut power) = (0u64, BigUint::zero(), BigUint::one());
    for &a in word {
        total = total.checked_add(a).expect("no overflow");
        value += &power * inverse_power_of_two(total, modulus);
        power *= 3u8;
    }
    value % modulus
}

/// `itertools.product(range(1, b + 1), repeat=m)`: the last position varies fastest.
fn product(b: u64, m: u64) -> Vec<Vec<u64>> {
    let mut words = vec![Vec::new()];
    for _ in 0..m {
        words = words.iter().flat_map(|w| (1..=b).map(move |a| [w.clone(), vec![a]].concat())).collect();
    }
    words
}

fn compositions(total: u64, n: u64) -> Vec<Vec<u64>> {
    if n == 1 {
        return vec![vec![total]];
    }
    let mut all = Vec::new();
    for a in 1..=total - n + 1 {
        for rest in compositions(total - a, n - 1) {
            all.push([vec![a], rest].concat());
        }
    }
    all
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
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

/// The two parent records must have passed and every file they pin must still match.
fn parents() -> Ordered<usize> {
    let mut counts = Vec::new();
    for name in ["power-saving-descent", "coefficient-stopping"] {
        let p: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(root(&format!("results/{name}/verification.json"))).unwrap())
                .unwrap();
        assert!(p["status"] == "passed");
        let pinned = p["sha256"].as_object().expect("sha256 is a map");
        for (path, digest) in pinned {
            assert!(sha(&root(path)) == digest.as_str().unwrap(), "{path}");
        }
        counts.push((name.to_string(), pinned.len()));
    }
    Ordered(counts)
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
    assert!(roots.len() == 10);
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("central-moment-barrier-");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(tmp.0.join("CentralMomentBarrier.olean"))
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let body: String = roots.iter().map(|name| format!("#print axioms CentralMomentBarrier.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import CentralMomentBarrier\n{body}")).unwrap();
        // Unlike the sibling checks, this audit run keeps the whole environment and sets LEAN_PATH.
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
    assert!(axioms.iter().find(|(k, _)| k == "explicit_polynomial_failure").unwrap().1.is_empty());
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: roots.len(),
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// For each depth m, the counts of (sum of the word, residue mod 3^m) over bounded words.
type Profile = BTreeMap<(u64, u64), u64>;

fn bounded_profiles(b: u64, depth: u64) -> Vec<Profile> {
    let mut profile: Profile = BTreeMap::from([((0, 0), 1)]);
    let mut profiles = vec![profile.clone()];
    for m in 1..=depth {
        let q = 3u64.checked_pow(u32::try_from(m).unwrap()).expect("no overflow");
        let modulus = BigUint::from(q);
        let inv: Vec<u64> =
            (1..=b).map(|a| u64::try_from(inverse_power_of_two(a, &modulus)).expect("fits")).collect();
        let mut next: Profile = BTreeMap::new();
        for (&(u, r), &count) in &profile {
            for a in 1..=b {
                let residue = (3 * r + 1).checked_mul(inv[usize::try_from(a - 1).unwrap()]).expect("no overflow") % q;
                *next.entry((u + a, residue)).or_insert(0) += count;
            }
        }
        profile = next;
        profiles.push(profile.clone());
    }
    profiles
}

/// The integer y and the interval end y or y+1 with y^4 <= x * scale^4 <= end^4.
fn fourth_root_interval(x: &BigUint, scale: &BigUint) -> (BigUint, BigUint) {
    let target = x * scale.pow(4);
    let y = isqrt(&isqrt(&target));
    let high = if y.pow(4) == target { y.clone() } else { &y + 1u8 };
    (y, high)
}

/// Rigorous rational enclosure of q^(5/4) sum(w^(9/4))/D^(9/4).
fn moment_9_over_4(weights: &[u64], q: u64, denominator: &BigInt) -> (Frac, Frac) {
    let scale = BigUint::one() << 40u32;
    let (mut low, mut high) = (BigUint::zero(), BigUint::zero());
    for &w in weights {
        let w = BigUint::from(w);
        let (a, b) = fourth_root_interval(&w, &scale);
        low += &w * &w * a;
        high += &w * &w * b;
    }
    let (qlow, qhigh) = fourth_root_interval(&BigUint::from(q).pow(5), &scale);
    let (dlow, dhigh) = fourth_root_interval(&denominator.magnitude().pow(9), &scale);
    (
        Frac::new(BigInt::from(qlow * low), BigInt::from(&scale * dhigh)),
        Frac::new(BigInt::from(qhigh * high), BigInt::from(&scale * dlow)),
    )
}

#[derive(Serialize)]
struct MomentRow {
    depth: u64,
    bounded_words: u64,
    nonzero_residues: usize,
    mass: String,
    third_moment: String,
    p_9_over_4_lower: String,
    p_9_over_4_upper: String,
    p_9_over_4_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct Moments {
    gap_cap: u64,
    max_depth: u64,
    independently_enumerated_words: u64,
    rows: Vec<MomentRow>,
}

fn bounded_moments(b: u64, depth: u64) -> (Vec<Profile>, Moments) {
    let profiles = bounded_profiles(b, depth);
    let mut rows = Vec::new();
    let mut total_words = 0u64;
    let (mut prior_third, mut prior_hi) = (Frac::int(1), Frac::int(1));
    let mut r3 = Frac::int(0);
    for a in 1..=b {
        r3 = r3.add(&Frac::new(1, two_pow(3 * a)));
    }
    r3 = Frac::int(9).mul(&r3);
    let thirty_three_32 = fr(33, 32);
    for m in 1..=depth {
        let q = 3u64.pow(u32::try_from(m).unwrap());
        let modulus = BigUint::from(q);
        let denominator = two_pow(b * m);
        let mut independent: Profile = BTreeMap::new();
        for word in product(b, m) {
            let residue = u64::try_from(outer_residue(&word, &modulus)).expect("fits");
            *independent.entry((word.iter().sum(), residue)).or_insert(0) += 1;
        }
        assert!(independent == profiles[usize::try_from(m).unwrap()]);
        total_words += b.pow(u32::try_from(m).unwrap());
        let mut weights = vec![0u64; usize::try_from(q).unwrap()];
        for (&(u, r), &count) in &profiles[usize::try_from(m).unwrap()] {
            let slot = &mut weights[usize::try_from(r).unwrap()];
            *slot = slot.checked_add(count.checked_mul(1u64 << (b * m - u)).expect("no overflow")).expect("no overflow");
        }
        let weight_sum: BigInt = weights.iter().map(|&w| BigInt::from(w)).sum();
        assert!(Frac::new(weight_sum.clone(), denominator.clone()) == fr((1 << b) - 1, 1 << b).pow(u32::try_from(m).unwrap()));
        let cubes: BigInt = weights.iter().map(|&w| BigInt::from(w).pow(3)).sum();
        let third = Frac::new(BigInt::from(q) * BigInt::from(q) * cubes, denominator.pow(3));
        assert!(third >= r3.mul(&prior_third));
        let (lo, hi) = moment_9_over_4(&weights, q, &denominator);
        assert!(lo >= thirty_three_32.mul(&prior_hi));
        assert!(lo >= thirty_three_32.pow(u32::try_from(m).unwrap()));
        rows.push(MomentRow {
            depth: m,
            bounded_words: b.pow(u32::try_from(m).unwrap()),
            nonzero_residues: weights.iter().filter(|&&w| w > 0).count(),
            mass: Frac::new(weight_sum, denominator).to_string(),
            third_moment: third.to_string(),
            p_9_over_4_lower: lo.to_string(),
            p_9_over_4_upper: hi.to_string(),
            p_9_over_4_decimal_illustration: PyFloat(lo.add(&hi).div(&Frac::int(2)).to_f64()),
        });
        prior_third = third;
        prior_hi = hi;
    }
    (profiles, Moments { gap_cap: b, max_depth: depth, independently_enumerated_words: total_words, rows })
}

#[derive(Serialize)]
struct Tails {
    exact_central_total_checks: u64,
    exact_ratio_checks: u64,
    minimum_scaled_tail: String,
    minimum_scaled_tail_decimal_illustration: PyFloat,
}

fn central_tails() -> Tails {
    let (mut cases, mut ratios) = (0u64, 0u64);
    let mut minimum_scaled: Option<Frac> = None;
    for b in 2..=6u64 {
        for m in 2..=16u64 {
            for extra in [0, m] {
                let n = b * b * m * m + extra;
                let (r, d) = (n - m, b * m);
                assert!(2 * (d + 1) <= r && d * d + 3 * d <= 2 * r);
                let center_comb = comb(2 * r - 1, r - 1);
                let center = Frac::new(BigInt::from(center_comb.clone()), two_pow(2 * r));
                assert!(center >= Frac::new(1, 4 * r + 2));
                for h in 0..d {
                    let forward = fr(2 * r + h, 2 * r + 2 * h + 2);
                    let backward = fr(2 * (r - h), 2 * r - h - 1);
                    let lower = Frac::int(1).sub(&fr(h + 2, r));
                    assert!(lower >= fr(1, 2));
                    assert!(forward >= lower && backward >= lower);
                    ratios += 2;
                }
                // comb(v - 1, r - 1) with v = 2n - u, stepped along u from the central binomial.
                let k = r - 1;
                let mut c = center_comb;
                for top in 2 * r - 1..2 * r + m - 1 {
                    c = comb_up(&c, top, k);
                }
                for u in m..=b * m {
                    let v = 2 * n - u;
                    let mass_num = BigInt::from(c.clone());
                    // mass = c / 2^v > 1 / (9 (4n + 2))
                    assert!(&mass_num * BigInt::from(9 * (4 * n + 2)) > two_pow(v));
                    let scaled = Frac::new(&mass_num * BigInt::from(4 * n + 2), two_pow(v));
                    minimum_scaled = Some(match minimum_scaled {
                        Some(best) if best <= scaled => best,
                        _ => scaled,
                    });
                    cases += 1;
                    if u < b * m {
                        c = comb_down(&c, v - 1, k);
                    }
                }
            }
        }
    }
    let minimum_scaled = minimum_scaled.unwrap();
    Tails {
        exact_central_total_checks: cases,
        exact_ratio_checks: ratios,
        minimum_scaled_tail: minimum_scaled.to_string(),
        minimum_scaled_tail_decimal_illustration: PyFloat(minimum_scaled.to_f64()),
    }
}

#[derive(Serialize)]
struct LinearTails {
    linear_scale_pairs: u64,
    two_sided_tail_comparisons: u64,
    scale_rule: &'static str,
    scope: &'static str,
}

/// Check the rational product behind the exponential-cost estimate.
fn linear_scale_tails() -> LinearTails {
    let (mut scales, mut comparisons) = (0u64, 0u64);
    for b in 2..=6u64 {
        for m in 1..=16u64 {
            let n = (4 * b + 4) * m;
            let (r, d) = (n - m, b * m);
            assert!(2 * (d + 1) <= r);
            let center = Frac::new(BigInt::from(comb(2 * r - 1, r - 1)), two_pow(2 * r));
            let mut lower_product = Frac::int(1);
            for h in 0..d {
                lower_product = lower_product.mul(&Frac::int(1).sub(&fr(h + 2, r)));
                let forward = Frac::new(BigInt::from(comb(2 * r + h, r - 1)), two_pow(2 * r + h + 1));
                let backward = Frac::new(BigInt::from(comb(2 * r - h - 2, r - 1)), two_pow(2 * r - h - 1));
                let floor = center.mul(&lower_product);
                assert!(forward >= floor);
                assert!(backward >= floor);
                assert!(floor >= lower_product.div(&Frac::int(4 * n + 2)));
                comparisons += 2;
            }
            scales += 1;
        }
    }
    LinearTails {
        linear_scale_pairs: scales,
        two_sided_tail_comparisons: comparisons,
        scale_rule: "B=2..6, m=1..16, n=(4B+4)m",
        scope: "Exact rational products. Their logarithmic bound and the exponential-in-depth conclusion remain written.",
    }
}

/// `x % m` with a non-negative result, as Python's `%` gives for a positive `m`.
fn floor_mod(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Construct the chronological word, then replay the actual integer: (sum of the word, bit length of
/// the start, the end value).
fn canonical_replay(outer_word: &[u64]) -> (u64, u64, BigInt) {
    let word: Vec<u64> = outer_word.iter().rev().copied().collect();
    let t: u64 = word.iter().sum();
    let (mut g, mut total) = (BigInt::zero(), 0u64);
    for &a in &word {
        g = BigInt::from(3) * g + (BigInt::one() << total);
        total += a;
    }
    let q = BigInt::from(3).pow(u32::try_from(word.len()).unwrap());
    let modulus = BigInt::one() << (t + 1);
    let x = floor_mod(&(((BigInt::one() << t) - &g) * inverse_mod(&q, &modulus)), &modulus);
    assert!(x > BigInt::zero() && x < modulus && x.magnitude().bit(0));
    let top = &q * &x + &g;
    assert!((&top % (BigInt::one() << t)).is_zero());
    let y = &top >> t;
    assert!(y.magnitude().bit(0) && y < BigInt::from(2) * &q);
    assert!(&y % &q == BigInt::from(outer_residue(outer_word, q.magnitude())));
    let mut z = x.clone();
    for &a in &word {
        assert!(z.magnitude().bit(0));
        z = (BigInt::from(3) * z + 1) >> 1u32;
        for _ in 0..a - 1 {
            assert!(!z.magnitude().bit(0));
            z >>= 1u32;
        }
        assert!(z.magnitude().bit(0));
    }
    assert!(z == y);
    (t, x.bits(), y)
}

#[derive(Serialize)]
struct MarginalRow {
    n: u64,
    coarse_depth: u64,
    central_words: u64,
}

#[derive(Serialize)]
struct Marginals {
    enumerated_central_words: u64,
    coarse_residue_identities: usize,
    actual_shortcut_steps: u64,
    rows: Vec<MarginalRow>,
}

fn central_marginals() -> Marginals {
    let (mut words, mut identities, mut steps) = (0u64, 0usize, 0u64);
    let mut rows = Vec::new();
    for n in 2..10u64 {
        let (t, m) = (2 * n, 4.min(n - 1));
        let q = BigUint::from(3u8).pow(u32::try_from(m).unwrap());
        let mut full: BTreeMap<BigUint, BigUint> = BTreeMap::new();
        for word in compositions(t, n) {
            let residue = outer_residue(&word, &q);
            *full.entry(residue.clone()).or_default() += 1u8;
            let (count, _, y) = canonical_replay(&word);
            assert!(&y % BigInt::from(q.clone()) == BigInt::from(residue));
            words += 1;
            steps += count;
        }
        let mut factored: BTreeMap<BigUint, BigUint> = BTreeMap::new();
        let r = n - m;
        for u in m..=t - r {
            let extension_count = comb(t - u - 1, r - 1);
            for prefix in compositions(u, m) {
                *factored.entry(outer_residue(&prefix, &q)).or_default() += &extension_count;
            }
        }
        assert!(factored == full);
        let total: BigUint = full.values().sum();
        assert!(total == comb(2 * n - 1, n - 1));
        identities += full.len();
        rows.push(MarginalRow { n, coarse_depth: m, central_words: u64::try_from(total).expect("fits") });
    }
    Marginals { enumerated_central_words: words, coarse_residue_identities: identities, actual_shortcut_steps: steps, rows }
}

#[derive(Serialize)]
struct EmbeddedRow {
    m: u64,
    n: u64,
    source_bits: u64,
    embedded_mass: String,
    central_mark_mass: String,
    selected_target_classes: usize,
    coarse_classes: u64,
    target_sha256: String,
    #[serde(rename = "transfer_K_power_5_lower_numerator_sha256")]
    transfer_k_power_5_lower_numerator_sha256: String,
    #[serde(rename = "transfer_K_power_5_lower_denominator_sha256")]
    transfer_k_power_5_lower_denominator_sha256: String,
    #[serde(rename = "transfer_K_lower_decimal_illustration")]
    transfer_k_lower_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct Embedded {
    pointwise_embedding_checks: u64,
    selected_actual_replays: u64,
    selected_actual_shortcut_steps: u64,
    rows: Vec<EmbeddedRow>,
}

fn embedded_prefixes(profiles: &[Profile], b: u64) -> Embedded {
    let mut rows = Vec::new();
    let (mut inequalities, mut replays, mut steps) = (0u64, 0u64, 0u64);
    for m in 2..u64::try_from(profiles.len()).unwrap() {
        let n = b * b * m * m + m;
        let (r, q) = (n - m, 3u64.pow(u32::try_from(m).unwrap()));
        let denominator = BigInt::one() << (2 * n);
        let qi = usize::try_from(q).unwrap();
        let (mut weights, mut embedded) = (vec![BigUint::zero(); qi], vec![BigUint::zero(); qi]);
        let mut combs: HashMap<u64, BigUint> = HashMap::new();
        for (&(u, residue), &count) in &profiles[usize::try_from(m).unwrap()] {
            let slot = usize::try_from(residue).unwrap();
            weights[slot] += BigUint::from(count) * (BigUint::one() << (b * m - u));
            let c = combs.entry(u).or_insert_with(|| comb(2 * n - u - 1, r - 1));
            embedded[slot] += BigUint::from(count) * &*c;
        }
        let embedded_total: BigUint = embedded.iter().sum();
        let central = comb(2 * n - 1, n - 1);
        assert!(embedded_total <= central);
        for (w, count) in weights.iter().zip(&embedded) {
            assert!(count * (9 * (4 * n + 2)) * (BigUint::one() << (b * m)) >= w * denominator.magnitude());
            inequalities += 1;
        }
        // An explicit target set for each small sample: the best initial segment after sorting the
        // rigorous embedded mass lower bounds.
        let mut ordered: Vec<usize> = (0..qi).collect();
        ordered.sort_by(|&x, &y| embedded[y].cmp(&embedded[x]).then(x.cmp(&y)));
        let (mut cumulative, mut best_num, mut best_k) = (BigUint::zero(), BigUint::zero(), 0usize);
        let mut best_den = BigUint::one();
        for (k, &a) in ordered.iter().enumerate() {
            let k = k + 1;
            cumulative += &embedded[a];
            let numerator = cumulative.pow(5);
            let kcubed = BigUint::from(k).pow(3);
            if &numerator * &best_den > &best_num * &kcubed {
                (best_num, best_den, best_k) = (numerator, kcubed, k);
            }
        }
        let lower_k5 = Frac::new(
            BigInt::from(BigUint::from(q).pow(3) * &best_num),
            BigInt::from(denominator.magnitude().pow(5) * &best_den),
        );
        let target = &ordered[..best_k];
        // Selected ordinary starts can be hundreds of bits long. Their tail compositions are
        // explicit, rather than inferred from a law.
        let mut prefixes: BTreeSet<Vec<u64>> = BTreeSet::new();
        for a in 1..=b {
            prefixes.insert(vec![a; usize::try_from(m).unwrap()]);
        }
        for shift in 0..b {
            prefixes.insert((0..m).map(|i| 1 + (i + shift) % b).collect());
        }
        for prefix in &prefixes {
            let mut tail = vec![2u64; usize::try_from(r).unwrap()];
            let difference = i64::try_from(2 * m).unwrap() - i64::try_from(prefix.iter().sum::<u64>()).unwrap();
            for slot in tail.iter_mut().take(usize::try_from(difference.unsigned_abs()).unwrap()) {
                *slot = if difference > 0 { *slot + 1 } else { *slot - 1 };
            }
            let word = [prefix.clone(), tail].concat();
            assert!(u64::try_from(word.len()).unwrap() == n && word.iter().sum::<u64>() == 2 * n);
            let (count, _, y) = canonical_replay(&word);
            assert!(&y % BigInt::from(q) == BigInt::from(outer_residue(prefix, &BigUint::from(q))));
            replays += 1;
            steps += count;
        }
        let (k5_num, k5_den) = lower_k5.parts();
        let listing: Vec<String> = target.iter().map(usize::to_string).collect();
        rows.push(EmbeddedRow {
            m,
            n,
            source_bits: 2 * n + 1,
            embedded_mass: Frac::new(BigInt::from(embedded_total), denominator.clone()).to_string(),
            central_mark_mass: Frac::new(BigInt::from(central), denominator).to_string(),
            selected_target_classes: best_k,
            coarse_classes: q,
            target_sha256: hex(format!("[{}]", listing.join(", ")).as_bytes()),
            transfer_k_power_5_lower_numerator_sha256: integer_sha(&k5_num),
            transfer_k_power_5_lower_denominator_sha256: integer_sha(&k5_den),
            // float(x)**0.2 is the C library's pow, as is f64::powf here; the bits agree on this machine.
            transfer_k_lower_decimal_illustration: PyFloat(lower_k5.to_f64().powf(0.2)),
        });
    }
    Embedded {
        pointwise_embedding_checks: inequalities,
        selected_actual_replays: replays,
        selected_actual_shortcut_steps: steps,
        rows,
    }
}

#[derive(Serialize)]
struct Constants {
    rational_moment_multiplier_lower: String,
    chosen_lower: &'static str,
    explicit_m: u64,
    explicit_n: u64,
    source_horizon: u64,
    large_integer_left_bits: u64,
    large_integer_right_bits: u64,
    large_integer_left_sha256: String,
    large_integer_right_sha256: String,
    scope: &'static str,
}

fn constants() -> Constants {
    assert!(119u64.pow(4) > 2 * 100u64.pow(4) && 131u64.pow(4) < 3 * 100u64.pow(4));
    let w = fr(25, 119);
    let r = fr(393, 100).mul(&w.add(&w.mul(&w)).add(&w.mul(&w).mul(&w)));
    assert!(r == fr(6980073, 6740636) && r > fr(33, 32));
    assert!(10u64.pow(4) < 3u64.pow(9));
    let (m, n) = (4096u64, 150999040u64);
    assert!(n == 9 * m * m + m);
    let left = BigUint::from(32u8).pow(u32::try_from(4 * m).unwrap())
        * (BigUint::from(27u8) * (4 * n + 2) * n).pow(9);
    let right = BigUint::from(33u8).pow(u32::try_from(4 * m).unwrap());
    assert!(left < right);
    Constants {
        rational_moment_multiplier_lower: r.to_string(),
        chosen_lower: "33/32",
        explicit_m: m,
        explicit_n: n,
        source_horizon: 2 * n + 1,
        large_integer_left_bits: left.bits(),
        large_integer_right_bits: right.bits(),
        large_integer_left_sha256: integer_sha(&left),
        large_integer_right_sha256: integer_sha(&right),
        scope: "Arithmetic margins only. The existence of a target set violating the 3/5 estimate follows from the written moment argument, not enumeration.",
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    kernel: Kernel,
    authenticated_context_records: Ordered<usize>,
    native_inputs_to_new_theorem: bool,
    constants: Constants,
    bounded_moments: Moments,
    central_tails: Tails,
    linear_scale_tails: LinearTails,
    central_marginals: Marginals,
    embedded_prefixes: Embedded,
    verified_at_utc: String,
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    bounded_words: u64,
    central_words: u64,
    central_tail_checks: u64,
    linear_tail_checks: u64,
    embedding_checks: u64,
    actual_shortcut_steps: u64,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads) = (None, 16i64);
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
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let authenticated = parents();
    let build = kernel(&lean, threads);
    println!("Ten kernel arithmetic roots passed; no native evaluation.");
    let margins = constants();
    let (profiles, moments) = bounded_moments(3, 8);
    let tails = central_tails();
    let linear_tails = linear_scale_tails();
    println!("Bounded-gap moments and exact central-total bounds passed.");
    let central = central_marginals();
    let embedded = embedded_prefixes(&profiles, 3);
    let paths = [
        "lean/CentralMomentBarrier.lean", SELF_PATH, "docs/CENTRAL-MOMENT-BARRIER.md",
        "results/central-moment-barrier/axioms.txt", "lean/SyracuseEnergy.lean", "lean/ProfiniteErgodicity.lean",
        "results/power-saving-descent/verification.json", "results/coefficient-stopping/verification.json",
    ];
    let summary = Summary {
        status: "passed",
        kernel_roots: build.roots,
        bounded_words: moments.independently_enumerated_words,
        central_words: central.enumerated_central_words,
        central_tail_checks: tails.exact_central_total_checks,
        linear_tail_checks: linear_tails.two_sided_tail_comparisons,
        embedding_checks: embedded.pointwise_embedding_checks,
        actual_shortcut_steps: central.actual_shortcut_steps + embedded.selected_actual_shortcut_steps,
    };
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Finite exact checks for a written arbitrary-target transfer obstruction. The real moment proof and the asymptotic theorem are not kernel formalized.",
        kernel: build,
        authenticated_context_records: authenticated,
        native_inputs_to_new_theorem: false,
        constants: margins,
        bounded_moments: moments,
        central_tails: tails,
        linear_scale_tails: linear_tails,
        central_marginals: central,
        embedded_prefixes: embedded,
        verified_at_utc: utc_now(),
        sha256: Ordered(paths.iter().map(|p| (p.to_string(), sha(&root(p)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!("{}", pretty(&summary));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stepped_binomials_match_comb() {
        let (r, k) = (7u64, 6u64);
        let mut c = comb(2 * r - 1, k);
        for top in 2 * r - 1..2 * r + 3 {
            c = comb_up(&c, top, k);
        }
        assert!(c == comb(2 * r + 3, k));
        for top in [2 * r + 3, 2 * r + 2] {
            c = comb_down(&c, top, k);
        }
        assert!(c == comb(2 * r + 1, k));
    }

    #[test]
    fn fractions_print_like_python() {
        assert_eq!(Frac::new(6, 8).to_string(), "3/4");
        assert_eq!(Frac::new(8, 4).to_string(), "2");
        assert_eq!(Frac::new(0, 5).to_string(), "0");
        assert_eq!(Frac::new(96, 36).parts(), (BigUint::from(8u8), BigUint::from(3u8)));
        assert!(Frac::new(1, 3) == Frac::new(2, 6) && Frac::new(1, 3) < Frac::new(1, 2));
    }

    #[test]
    fn integer_digest_of_zero_is_the_digest_of_nothing() {
        assert_eq!(integer_sha(&BigUint::zero()), hex(&[]));
        assert_eq!(integer_sha(&BigUint::from(256u32)), hex(&[1, 0]));
    }

    #[test]
    fn roots_and_inverses() {
        for n in [0u32, 1, 2, 15, 16, 17, 1 << 20] {
            let r = isqrt(&BigUint::from(n));
            assert!(&r * &r <= BigUint::from(n));
        }
        let m = BigInt::one() << 20u32;
        assert!((inverse_mod(&BigInt::from(3), &m) * 3) % &m == BigInt::one());
        assert_eq!(outer_residue(&[1, 2], &BigUint::from(9u8)), BigUint::from(2u8));
    }
}
