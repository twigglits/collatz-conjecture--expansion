//! Kernel arithmetic and exact finite certificates for the Fourier obstruction: a fresh Lean build
//! and axiom audit of `lean/ConditionalFourier.lean`, exact rational replays of the tail bounds,
//! small weak compositions and the large phase-error families, and a census of the actual
//! survivors of odd starts up to a given height. Probability, geometric series and complex
//! analysis remain written proofs; no floating-point sum decides anything.
//!
//! Reproduces the output of the Python script `verify_conditional_fourier.py`, which it replaces.

#[path = "../integer_horizon_transition.rs"]
mod integer_horizon_transition;

use collatz_search::python_dict::Counter;
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::{Fraction, gcd_magnitude};
use integer_horizon_transition::{authenticate, parity_code_u64, sha, shortcut_u64, uniform_distance};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/conditional-fourier";
const SOURCE: &str = "lean/ConditionalFourier.lean";
const SELF_PATH: &str = "src/bin/verify-conditional-fourier.rs";
const SHARED_PATH: &str = "src/integer_horizon_transition.rs";
const ROOTS: [&str; 9] = [
    "tail_factor_cross", "falling_ratio", "total_ge_length", "numerator_baseline",
    "phase_congruence", "endpoint_not_below", "small_excess_denominator",
    "baseline_tail", "probability_margin",
];
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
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

/// The text with the line ends that Python's text mode gives.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

/// Python's `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s, re.M)`.
fn axiom_roots(output: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < output.len() {
        let line = &output[at..];
        let next = line.find('\n').map_or(output.len(), |i| at + i + 1);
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
struct Kernel {
    version: String,
    sequential_builds: Vec<&'static str>,
    new_roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = fs::read_to_string(root(SOURCE)).unwrap();
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let start = Instant::now();
    let mut builds = Vec::new();
    let stdout = {
        let tmp = TempDir::new("conditional-fourier-");
        for name in ["SyracuseEnergy", "ConditionalFourier"] {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{name}.olean")))
                .arg(root(&format!("lean/{name}.lean")))
                .env("LEAN_PATH", &tmp.0)
                .current_dir(ROOT)
                .output()
                .expect("could not start lean");
            let both = text([build.stdout.clone(), build.stderr.clone()].concat());
            assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
            builds.push(name);
        }
        let audit = tmp.0.join("Audit.lean");
        let body: String = ROOTS.iter().map(|name| format!("#print axioms ConditionalFourier.{name}\n")).collect();
        fs::write(&audit, format!("import ConditionalFourier\n{body}")).unwrap();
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
    assert!(names == ROOTS.iter().copied().collect::<BTreeSet<_>>());
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        sequential_builds: builds,
        new_roots: ROOTS.len(),
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow2(e: u64) -> BigInt {
    BigInt::one() << e
}

fn pow3(e: u64) -> BigInt {
    BigInt::from(3u8).pow(u32::try_from(e).expect("small exponent"))
}

fn frac(a: impl Into<BigInt>, b: impl Into<BigInt>) -> Fraction {
    Fraction::new(a, b)
}

/// `math.comb(n, k)`, exactly.
fn comb(n: u64, k: u64) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let mut r = BigInt::one();
    for i in 1..=k {
        r = r * (n - k + i) / i;
    }
    r
}

/// `math.prod(a - j for j in range(r)) if r <= a else 0`.
fn falling(a: u64, r: u64) -> BigInt {
    if r > a {
        return BigInt::zero();
    }
    (0..r).fold(BigInt::one(), |p, j| p * (a - j))
}

#[derive(Serialize)]
struct Tails {
    falling_ratio_and_tail_count_checks: u64,
}

fn tail_checks() -> Tails {
    let mut ratios = 0u64;
    for n in 2..65u64 {
        for k in 0..33u64 {
            let d = n + k - 1;
            for r in 0..k + 2 {
                let (fk, fd) = (falling(k, r), falling(d, r));
                let exponent = u32::try_from(r).unwrap();
                assert!(&fk * big(d).pow(exponent) <= &fd * big(k).pow(exponent));
                let probability =
                    if r <= k { frac(comb(n + k - r - 1, k - r), comb(n + k - 1, k)) } else { Fraction::zero() };
                assert!(probability == frac(fk, fd));
                assert!(probability <= frac(k, d).pow(i64::try_from(r).unwrap()));
                ratios += 1;
            }
        }
    }
    Tails { falling_ratio_and_tail_count_checks: ratios }
}

/// The coefficient of `z^k` in `(1-z)^(-n)`, including `n = 0`.
fn coeff(n: u64, k: u64) -> BigInt {
    if n > 0 { comb(n + k - 1, k) } else if k == 0 { BigInt::one() } else { BigInt::zero() }
}

/// Independent coefficient extraction for `(1-2z)^(-j) (1-z)^(-(n-j))`.
fn prefix_moment_sum(n: u64, k: u64, j: u64) -> BigInt {
    pow2(j) * (0..=k).map(|r| coeff(j, r) * pow2(r) * coeff(n - j, k - r)).sum::<BigInt>()
}

fn positions_to_gaps(n: usize, positions: &[usize]) -> Vec<u64> {
    let mut gaps = vec![1u64; n];
    for &p in positions {
        gaps[p - 1] += 1;
    }
    gaps
}

/// Sums the geometric segments between excess positions; no gap-by-gap loop.
fn fast_numerator(n: usize, positions: &[usize], p2: &[BigInt], p3: &[BigInt]) -> (BigInt, bool) {
    let (mut previous, mut extra, mut b, mut good) = (0usize, 0usize, BigInt::zero(), true);
    let mut i = 0;
    while i < positions.len() {
        let pos = positions[i];
        let mut j = i;
        while j < positions.len() && positions[j] == pos {
            j += 1;
        }
        b += &p2[previous + extra] * &p3[n - pos] * (&p3[pos - previous] - &p2[pos - previous]);
        extra += j - i;
        previous = pos;
        good = good && p2[pos + extra] <= p3[pos];
        i = j;
    }
    b += &p2[previous + extra] * (&p3[n - previous] - &p2[n - previous]);
    (b, good)
}

/// `itertools.combinations_with_replacement(range(1, n+1), k)`, in the same order.
fn for_each_combination(n: usize, k: usize, mut f: impl FnMut(&[usize])) {
    let mut idx = vec![1usize; k];
    loop {
        f(&idx);
        match idx.iter().rposition(|&v| v != n) {
            None => return,
            Some(i) => {
                let v = idx[i] + 1;
                idx[i..].iter_mut().for_each(|x| *x = v);
            }
        }
    }
}

fn powers(base: u64, count: u64) -> Vec<BigInt> {
    (0..count).map(|j| BigInt::from(base).pow(u32::try_from(j).unwrap())).collect()
}

fn small_compositions() -> Counter {
    let mut counts = Counter::new();
    for n in 2..11u64 {
        for k in 0..7u64 {
            let (t, w_total) = (n + k, comb(n + k - 1, k));
            let (p2, p3) = (powers(2, t + 2), powers(3, n + 1));
            let nn = usize::try_from(n).unwrap();
            let mut moments = vec![BigInt::zero(); nn + 1];
            let mut pair_counts: BTreeMap<(u64, u64), u64> = BTreeMap::new();
            let (mut sum_b, mut good_count) = (BigInt::zero(), 0u64);
            for_each_combination(nn, usize::try_from(k).unwrap(), |positions| {
                let w = positions_to_gaps(nn, positions);
                let (mut total, mut b, mut good) = (0u64, BigInt::zero(), true);
                moments[0] += 1;
                for (j, a) in (1..).zip(&w) {
                    b = 3 * b + pow2(total);
                    total += a;
                    good = good && pow2(total) <= pow3(j);
                    moments[usize::try_from(j).unwrap()] += pow2(total);
                }
                let (fast_b, fast_good) = fast_numerator(nn, positions, &p2, &p3);
                assert!((&b, good) == (&fast_b, fast_good));
                assert!(&b + pow2(n) >= pow3(n) && total == t);
                *pair_counts.entry((w[0] - 1, w[1] - 1)).or_insert(0) += 1;
                sum_b += &b;
                good_count += u64::from(good);
                counts.add("enumerated_weak_compositions", 1);
            });
            assert!(big(pair_counts.values().sum()) == w_total);
            assert!(moments == (0..=n).map(|j| prefix_moment_sum(n, k, j)).collect::<Vec<_>>());
            assert!(
                frac(sum_b.clone(), pow3(n)) == (0..n).map(|j| frac(moments[usize::try_from(j).unwrap()].clone(), pow3(j + 1))).sum::<Fraction>()
            );
            counts.add("generating_function_moment_groups", 1);
            for h1 in 0..=k {
                for h2 in 0..=k - h1 {
                    let actual: u64 = pair_counts.iter().filter(|((r1, r2), _)| *r1 >= h1 && *r2 >= h2).map(|(_, c)| *c).sum();
                    assert!(big(actual) == coeff(n, k - h1 - h2));
                    assert!(frac(actual, w_total.clone()) <= frac(k, n + k - 1).pow(i64::try_from(h1 + h2).unwrap()));
                    counts.add("enumerated_joint_tail_identities", 1);
                }
            }
            if k + 1 < n {
                let rho = frac(2 * (n - 1), 3 * (n - k - 1));
                for j in 0..=n {
                    let moment = moments[usize::try_from(j).unwrap()].clone();
                    assert!(frac(moment, &w_total * pow3(j)) <= rho.pow(i64::try_from(j).unwrap()));
                    counts.add("prefix_exponential_moment_bounds", 1);
                }
            }
            if 3 * k + 1 < n {
                let d = n - 3 * k - 1;
                assert!(frac(sum_b.clone(), &w_total * pow3(n)) <= Fraction::one() + frac(2 * k, d));
                let tail = frac(18 * k, d) + Fraction::from_int(9) * frac(2, 3).pow(i64::try_from(n + 1).unwrap());
                assert!(frac(&w_total - big(good_count), w_total.clone()) <= tail);
                counts.add("mean_and_path_failure_bounds", 1);
            }
        }
    }
    counts
}

#[derive(Serialize)]
struct FamilyRow {
    n: u64,
    excess_k: u64,
    total_t: u64,
    words: u64,
    coefficient_surviving_words: u64,
    surviving_fraction_exact: String,
    mean_abs_real_offset_exact: String,
    conditional_mean_abs_exact: String,
    fourier_modulus_lower_exact: String,
    fourier_modulus_lower_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct Families {
    counts: Counter,
    rows: Vec<FamilyRow>,
    scope: &'static str,
}

/// The inverse of odd `q` modulo the power of two `modulus`, by Newton's iteration.
fn inverse_mod_power_of_two(q: &BigInt, modulus: &BigInt) -> BigInt {
    let mut x = BigInt::one();
    for _ in 0..modulus.bits() {
        x = (&x * (BigInt::from(2) - (q * &x).modpow(&BigInt::one(), modulus))).modpow(&BigInt::one(), modulus);
    }
    assert!((q * &x).modpow(&BigInt::one(), modulus).is_one());
    x
}

fn rem(a: &BigInt, m: &BigInt) -> BigInt {
    let r = a % m;
    if r < BigInt::zero() { r + m } else { r }
}

fn family_certificates() -> Families {
    let (mut rows, mut counts) = (Vec::new(), Counter::new());
    let (p_lower, e_upper) = (frac(54034, 64000), frac(1274, 64000));
    assert!(Fraction::from_int(5 * 7) * e_upper.clone() < p_lower);
    for (n, k) in [(16u64, 0u64), (129, 1), (257, 2), (513, 2)] {
        let (t, q, w_total) = (n + k, pow3(n), comb(n + k - 1, k));
        let w_count = u64::try_from(&w_total).expect("fits");
        let (p2, p3) = (powers(2, t + 2), powers(3, n + 1));
        let (modulus, nn) = (pow2(t + 1), usize::try_from(n).unwrap());
        let inv = inverse_mod_power_of_two(&q, &modulus);
        let frequency = rem(&pow2(t), &q);
        let d = n - 3 * k - 1;
        assert!(gcd_magnitude(frequency.magnitude(), q.magnitude()) == BigUint::one() && 128 * k < n);
        let (mut sum_b, mut sum_abs, mut sum_good_abs) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
        let (mut good_count, mut word_count) = (0u64, 0u64);
        let mut i = 0u64;
        for_each_combination(nn, usize::try_from(k).unwrap(), |positions| {
            let (b, good) = fast_numerator(nn, positions, &p2, &p3);
            let base = rem(&((pow2(t) - &b) * &inv), &modulus);
            let numerator = &q * &base + &b;
            let (y, remainder) = (&numerator / pow2(t), &numerator % pow2(t));
            assert!(remainder.is_zero() && base.bit(0) && y.bit(0) && y > BigInt::zero() && y < 2 * &q);
            assert!(rem(&(&frequency * rem(&y, &q)), &q) == rem(&b, &q));
            word_count += 1;
            sum_b += &b;
            let offset = BigInt::from((&b - &q).magnitude().clone());
            sum_abs += &offset;
            good_count += u64::from(good);
            if good {
                sum_good_abs += &offset;
            }
            counts.add("exact_word_phase_and_affine_checks", 1);
            if i < 32 || i % std::cmp::max(1, w_count / 128) == 0 {
                let w = positions_to_gaps(nn, positions);
                let (mut direct_b, mut a_sum, mut direct_good) = (BigInt::zero(), 0u64, true);
                for (j, a) in (1..).zip(&w) {
                    direct_b = 3 * direct_b + pow2(a_sum);
                    a_sum += a;
                    direct_good = direct_good && pow2(a_sum) <= pow3(j);
                }
                assert!(direct_b == b && direct_good == good);
                for shift in [0u64, 1, 7] {
                    let start = &base + &modulus * shift;
                    let mut x = start.clone();
                    for &a in &w {
                        let mut z: BigInt = 3 * &x + 1;
                        assert!(z.trailing_zeros() == Some(a));
                        for _ in 0..a {
                            z >>= 1;
                            if good {
                                assert!(z >= start);
                            }
                            counts.add("direct_shortcut_steps", 1);
                        }
                        x = z;
                    }
                    assert!(x == &y + 2 * &q * shift);
                    counts.add("translated_actual_word_replays", 1);
                }
            }
            i += 1;
        });
        assert!(word_count == w_count);
        assert!(
            frac(sum_b.clone(), q.clone()) == (0..n).map(|j| frac(prefix_moment_sum(n, k, j), pow3(j + 1))).sum::<Fraction>()
        );
        let mean_abs = frac(sum_abs, &w_total * &q);
        let bad_probability = frac(&w_total - big(good_count), w_total.clone());
        let two_thirds = frac(2, 3);
        assert!(frac(sum_b, &w_total * &q) <= Fraction::one() + frac(2 * k, d));
        let mean_bound = frac(2 * k, d) + Fraction::from_int(2) * two_thirds.pow(i64::try_from(n).unwrap());
        assert!(mean_abs <= mean_bound && mean_bound < e_upper);
        assert!(bad_probability <= frac(18 * k, d) + Fraction::from_int(9) * two_thirds.pow(i64::try_from(n + 1).unwrap()));
        assert!(frac(good_count, w_total.clone()) > p_lower);
        let direct_lower = Fraction::one() - Fraction::from_int(7) * frac(sum_good_abs.clone(), big(good_count) * &q);
        let indirect_lower = Fraction::one() - Fraction::from_int(7) * mean_abs.clone() / frac(good_count, w_total.clone());
        assert!(direct_lower >= indirect_lower && indirect_lower > frac(22558, 27017) && frac(22558, 27017) > frac(4, 5));
        rows.push(FamilyRow {
            n,
            excess_k: k,
            total_t: t,
            words: w_count,
            coefficient_surviving_words: good_count,
            surviving_fraction_exact: frac(good_count, w_total.clone()).to_string(),
            mean_abs_real_offset_exact: mean_abs.to_string(),
            conditional_mean_abs_exact: frac(sum_good_abs, big(good_count) * &q).to_string(),
            fourier_modulus_lower_exact: direct_lower.to_string(),
            fourier_modulus_lower_decimal_illustration: PyFloat(direct_lower.to_f64()),
        });
    }
    for k in 1..129u64 {
        assert!(comb(129 * k, k) >= BigInt::from(129u32).pow(u32::try_from(k).unwrap()));
        counts.add("exponential_family_count_comparisons", 1);
    }
    Families {
        counts,
        rows,
        scope: "Exact rational phase-error certificates; no numerical complex decision.",
    }
}

#[derive(Serialize)]
struct Distance {
    #[serde(rename = "L")]
    l: u64,
    tv_exact: String,
    tv_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct CensusRow {
    s: u64,
    source_range: [u64; 2],
    odd_sources_only: bool,
    actual_survivors: u64,
    coefficient_survivors: u64,
    actual_survivors_without_coefficient_survival: u64,
    binary_continuation: Vec<Distance>,
}

#[derive(Serialize)]
struct Census {
    counts: Counter,
    rows: Vec<CensusRow>,
    elapsed_seconds: PyFloat,
    scope: &'static str,
}

fn binary_survivor_census(heights: &[u64]) -> Census {
    let (mut rows, mut counts) = (Vec::new(), Counter::new());
    let top = *heights.iter().max().unwrap();
    let mut dp = vec![0u64; usize::try_from(top).unwrap() + 2];
    dp[0] = 1;
    let mut dp_totals = BTreeMap::new();
    for s in 1..=top {
        let mut next = vec![0u64; dp.len()];
        for (j, &c) in dp.iter().enumerate() {
            if c == 0 {
                continue;
            }
            for bit in 0..2usize {
                if 3u128.pow(u32::try_from(j + bit).unwrap()) >= 1u128 << s {
                    next[j + bit] += c;
                }
            }
        }
        dp = next;
        dp_totals.insert(s, dp.iter().sum::<u64>());
    }
    let started = Instant::now();
    for &s in heights {
        let mut endpoints: HashMap<u64, u64> = HashMap::new();
        let mut coefficient_count = 0u64;
        for start in (3..1u64 << s).step_by(2) {
            let (mut x, mut p3, mut p2, mut coefficient_good) = (start, 1u64, 1u64, true);
            let mut fell = false;
            for _ in 0..s {
                if x & 1 == 1 {
                    p3 = p3.checked_mul(3).expect("no overflow");
                }
                p2 = p2.checked_mul(2).expect("no overflow");
                x = shortcut_u64(x);
                coefficient_good = coefficient_good && p3 >= p2;
                if x < start {
                    assert!(!coefficient_good);
                    fell = true;
                    break;
                }
            }
            if !fell {
                *endpoints.entry(x).or_insert(0) += 1;
                coefficient_count += u64::from(coefficient_good);
            }
            counts.add("odd_start_horizon_cases", 1);
        }
        let survivors: u64 = endpoints.values().sum();
        assert!(coefficient_count == dp_totals[&s] && dp_totals[&s] <= survivors);
        counts.add("coefficient_count_dp_comparisons", 1);
        let codes: HashMap<u64, u64> = endpoints.keys().map(|&y| (y, parity_code_u64(y, 12))).collect();
        let mut distances = Vec::new();
        for l in [1u64, 4, 8, 12] {
            let mut words: HashMap<u64, u64> = HashMap::new();
            for (y, c) in &endpoints {
                *words.entry(codes[y] % (1u64 << l)).or_insert(0) += c;
            }
            let tv = uniform_distance(words.values().copied(), survivors, &BigInt::from(1u64 << l));
            distances.push(Distance { l, tv_exact: tv.to_string(), tv_decimal_illustration: PyFloat(tv.to_f64()) });
            counts.add("binary_continuation_laws", 1);
        }
        rows.push(CensusRow {
            s,
            source_range: [3, (1u64 << s) - 1],
            odd_sources_only: true,
            actual_survivors: survivors,
            coefficient_survivors: coefficient_count,
            actual_survivors_without_coefficient_survival: survivors - coefficient_count,
            binary_continuation: distances,
        });
        println!("height {s}: {survivors} actual survivors; binary block laws checked");
    }
    Census {
        counts,
        rows,
        elapsed_seconds: PyFloat(round(started.elapsed().as_secs_f64(), 3)),
        scope: "Finite actual survivor populations; no all-time CST or binary-mixing claim.",
    }
}

#[derive(Serialize)]
struct External {
    url: &'static str,
    author: &'static str,
    version_date: &'static str,
    inspected: &'static str,
    role: &'static str,
    research_tools: &'static str,
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    parent_hash_entries_authenticated: usize,
    kernel: Kernel,
    tails: Tails,
    small_compositions: Counter,
    large_families: Families,
    binary_survivors: Census,
    external_context: External,
    verified_at_utc: String,
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    new_kernel_roots: usize,
    tails: &'a Tails,
    small: &'a Counter,
    large: &'a Counter,
    binary: &'a Counter,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads, mut max_height) = (None, 16i64, 24i64);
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
        } else if arg == "--max-height" {
            max_height = args.next().expect("--max-height needs a value").parse().expect("--max-height needs an integer");
        } else if let Some(v) = arg.strip_prefix("--max-height=") {
            max_height = v.parse().expect("--max-height needs an integer");
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    assert!((12..=26).contains(&max_height));
    let max_height = u64::try_from(max_height).unwrap();
    let previous: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root("results/integer-horizon-transition/verification.json")).unwrap())
            .unwrap();
    assert!(previous["status"] == "passed");
    let previous_hashes = previous["sha256"].as_object().expect("an object");
    for (path, expected) in previous_hashes {
        assert!(expected.as_str() == Some(sha(&root(path)).as_str()), "{path}");
    }
    let parents = authenticate();
    let pin = fs::read_to_string(root("lean-toolchain")).unwrap().trim().replace('/', "--").replace(':', "---");
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/{pin}/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let builds = kernel(&lean, threads);
    let tails = tail_checks();
    let small = small_compositions();
    let families = family_certificates();
    let heights: Vec<u64> = std::iter::once(12)
        .chain((16..=max_height).step_by(4))
        .chain(std::iter::once(max_height))
        .collect::<BTreeSet<u64>>()
        .into_iter()
        .collect();
    let binary = binary_survivor_census(&heights);
    let paths = [
        SOURCE, "lean/SyracuseEnergy.lean", SELF_PATH, SHARED_PATH,
        "docs/CONDITIONAL-FOURIER-OBSTRUCTION.md", "results/conditional-fourier/axioms.txt",
        "results/integer-horizon-transition/verification.json", "results/syracuse-energy/verification.json",
    ];
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel arithmetic, exact finite composition/phase certificates, and a finite \
                actual-survivor census. The infinite theorem is written; no conditional binary \
                limit, universal descent, or complete Collatz proof is asserted.",
        parent_hash_entries_authenticated: previous_hashes.len() + parents.parent_hash_entries,
        kernel: builds,
        tails,
        small_compositions: small,
        large_families: families,
        binary_survivors: binary,
        external_context: External {
            url: "https://arxiv.org/html/1909.03562v7#S7",
            author: "Terence Tao",
            version_date: "2026-07-16",
            inspected: "Proposition 7.1, paired factors, triangle geometry, and holding-time slope in Section 7.",
            role: "Context for the extension being ruled out, not a proof input.",
            research_tools: "Tavily found sources; normal web tool preserved equations.",
        },
        verified_at_utc: utc_now(),
        sha256: Ordered(paths.iter().map(|p| (p.to_string(), sha(&root(p)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: "passed",
            new_kernel_roots: ROOTS.len(),
            tails: &report.tails,
            small: &report.small_compositions,
            large: &report.large_families.counts,
            binary: &report.binary_survivors.counts,
        })
    );
}
