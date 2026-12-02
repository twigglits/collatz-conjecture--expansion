//! Replays exact finite loss accounting for the ordinary Collatz map: complete paths into 1, the
//! measure cocycle and total-variation inequality, coordinate averaging with the cycle factor,
//! and certified rational enclosures of finite clock means, after authenticating prior records
//! and building the Lean files afresh. It reproduces the output of the Python script
//! `verify_weighted_dissipation.py`. No finite sample is an asymptotic error certificate.

#[path = "../weighted_dissipation.rs"]
mod weighted_dissipation;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::ser::SerializeSeq;
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};
use weighted_dissipation::{ordinary, path_to_one};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-weighted-dissipation.rs";
const OUT_DIR: &str = "results/weighted-dissipation";
const SOURCE: &str = "lean/WeightedDissipation.lean";
const THEOREMS: [&str; 18] = [
    "conservation", "numerator_positive", "denominator_positive",
    "numerator_le_denominator", "numerator_add", "denominator_add",
    "loss_add", "loss_zero_iff", "loss_positive_of_odd_visit",
    "positive_return_has_odd", "cycle_loss_positive", "cycle_weight_strict",
    "affine_product", "cycle_slope_weight", "repeated_return",
    "cycle_numerator_power", "cycle_denominator_power", "known_cycle_weights",
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn number(v: &BigInt) -> serde_json::Number {
    serde_json::Number::from_str(&v.to_string()).unwrap()
}

/// `[numerator, denominator]`.
struct Ratio(BigInt, BigInt);

impl Serialize for Ratio {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut seq = serializer.serialize_seq(Some(2))?;
        seq.serialize_element(&number(&self.0))?;
        seq.serialize_element(&number(&self.1))?;
        seq.end()
    }
}

fn ratio(value: &Fraction) -> Ratio {
    Ratio(value.numerator().clone(), value.denominator().clone())
}

fn fr(n: u64, d: u64) -> Fraction {
    Fraction::new(n, d)
}

fn mul3(x: u64) -> u64 {
    x.checked_mul(3).expect("no overflow")
}

fn is_odd(x: u64) -> bool {
    x % 2 == 1
}

/// The first-step recursion used in Lean, evaluated independently.
fn reverse_certificate(states: &[u64]) -> (BigInt, BigInt, BigInt) {
    let (mut a, mut b, mut loss) = (BigInt::one(), BigInt::one(), BigInt::zero());
    for &n in states.iter().rev() {
        if is_odd(n) {
            let t = BigInt::from(mul3(n));
            let next = (&t * &a, BigInt::from(mul3(n) + 1) * &b, &b + &t * &loss);
            (a, b, loss) = next;
        }
    }
    (a, b, loss)
}

fn tv(p: &BTreeMap<u64, Fraction>, q: &BTreeMap<u64, Fraction>) -> Fraction {
    let keys: BTreeSet<u64> = p.keys().chain(q.keys()).copied().collect();
    let mut total = Fraction::zero();
    for n in keys {
        let a = p.get(&n).cloned().unwrap_or_else(Fraction::zero);
        let b = q.get(&n).cloned().unwrap_or_else(Fraction::zero);
        total += (a - b).abs();
    }
    total / Fraction::from_int(2)
}

fn add_to(map: &mut BTreeMap<u64, Fraction>, key: u64, value: Fraction) {
    let entry = map.entry(key).or_insert_with(Fraction::zero);
    *entry += value;
}

fn sum_values(map: &BTreeMap<u64, Fraction>) -> Fraction {
    map.values().sum()
}

#[derive(Serialize)]
struct PassageRow {
    floor: u64,
    sources: u64,
    largest_exact_tv: Ratio,
}

#[derive(Serialize)]
struct CutRow {
    odd_target_cutoff: u64,
    charge_through_cutoff: Ratio,
    charge_above_cutoff: Ratio,
}

#[derive(Serialize)]
struct CoordinateRow {
    source_cutoff: u64,
    odd_target_support: usize,
    charge_at_one: Ratio,
    partitions: Vec<CutRow>,
}

#[derive(Serialize)]
struct Finite {
    scope: &'static str,
    counts: Counter,
    passage_rows: Vec<PassageRow>,
    finite_charge_means: Vec<CoordinateRow>,
}

fn finite_checks() -> Finite {
    let mut totals = Counter::new();
    let mut paths: Vec<Vec<u64>> = vec![Vec::new()];
    let mut weights: Vec<Vec<Fraction>> = vec![Vec::new()];
    let mut laws: Vec<BTreeMap<u64, Fraction>> = vec![BTreeMap::new()];
    for n in 1..=2048u64 {
        let path: Vec<u64> = path_to_one(&BigInt::from(n))
            .iter()
            .map(|x| u64::try_from(x.clone()).expect("fits"))
            .collect();
        let (mut w, mut lost, mut odd, mut even) = (Fraction::one(), Fraction::zero(), 0u32, 0u32);
        let (mut a, mut b, mut loss_integer) = (BigInt::one(), BigInt::one(), BigInt::zero());
        let mut law: BTreeMap<u64, Fraction> = BTreeMap::new();
        let mut prefix = vec![w.clone()];
        for (j, &x) in path[..path.len() - 1].iter().enumerate() {
            if is_odd(x) {
                let increment = &w / Fraction::from_int(mul3(x) + 1);
                add_to(&mut law, x, increment.clone());
                lost += increment;
                w *= fr(mul3(x), mul3(x) + 1);
                let next = (
                    BigInt::from(mul3(x)) * &a,
                    BigInt::from(mul3(x) + 1) * &b,
                    BigInt::from(mul3(x) + 1) * &loss_integer + &a,
                );
                (a, b, loss_integer) = next;
                odd += 1;
            } else {
                even += 1;
            }
            assert_eq!(ordinary(&BigInt::from(x)), BigInt::from(path[j + 1]));
            assert_eq!(&a + &loss_integer, b);
            assert!(w == Fraction::new(a.clone(), b.clone()));
            assert!(
                w == Fraction::new(
                    BigInt::from(n) * BigInt::from(3u32).pow(odd),
                    BigInt::from(2u32).pow(even) * BigInt::from(path[j + 1])
                )
            );
            assert!(lost == Fraction::new(loss_integer.clone(), b.clone()));
            assert!(lost == Fraction::one() - &w);
            prefix.push(w.clone());
            totals.add("exact_forward_prefix_checks", 1);
            if n <= 128 && (j < 8 || j + 1 == path.len() - 1) {
                assert!(reverse_certificate(&path[..=j]) == (a.clone(), b.clone(), loss_integer.clone()));
                totals.add("independent_reverse_integer_certificates", 1);
            }
        }
        assert_eq!(path[path.len() - 1], 1);
        add_to(&mut law, 1, w.clone()); // All remaining loss is at the known odd cycle state.
        assert!(sum_values(&law) == Fraction::one());
        assert!(law[&1] == w && w == prefix[prefix.len() - 1]);
        paths.push(path);
        weights.push(prefix);
        laws.push(law);
        totals.add("complete_known_cycle_source_laws", 1);
    }

    // Exact concatenation and repeated-cycle checks, retaining multiplicity.
    for n in 1..=256usize {
        let (path, pref) = (&paths[n], &weights[n]);
        let marks: BTreeSet<usize> = [0, 1, path.len() / 2, path.len() - 1].into_iter().collect();
        for s in marks {
            let s = s.min(path.len() - 1);
            let (a, b, loss) = reverse_certificate(&path[..s]);
            let (aa, bb, ll) = reverse_certificate(&path[s..path.len() - 1]);
            let (af, bf, lf) = reverse_certificate(&path[..path.len() - 1]);
            assert!(af == &a * &aa && bf == &b * &bb);
            assert!(lf == &loss * &bb + &a * &ll);
            assert!(pref[pref.len() - 1] == &pref[s] * Fraction::new(aa, bb));
            totals.add("exact_concatenation_checks", 1);
        }
        let w_entry = pref[pref.len() - 1].clone();
        for cycles in 0..17u32 {
            let mut states = path[..path.len() - 1].to_vec();
            for _ in 0..cycles {
                states.extend([1, 4, 2]);
            }
            let (a, b, loss) = reverse_certificate(&states);
            let power = fr(3, 4).pow(i64::from(cycles));
            assert!(Fraction::new(a, b.clone()) == &w_entry * &power);
            assert!(Fraction::new(loss, b) == Fraction::one() - &w_entry * &power);
            let mut geometric = Fraction::zero();
            for j in 0..cycles {
                geometric += fr(3, 4).pow(i64::from(j)) / Fraction::from_int(4);
            }
            assert!(&w_entry * geometric == &w_entry * (Fraction::one() - &power));
            totals.add("known_cycle_geometric_checks", 1);
        }
    }

    // Check the full measure cocycle and its TV inequality exactly.
    let mut passage_rows = Vec::new();
    for h in [1u64, 7, 31, 127, 511] {
        let mut maximum = Fraction::zero();
        let mut cases = 0u64;
        for n in 1..=1024usize {
            let (path, pref) = (&paths[n], &weights[n]);
            let i = path.iter().position(|&x| is_odd(x) && x <= h).expect("a landing");
            let landing = path[i] as usize;
            assert!(path[..i].iter().all(|&x| !is_odd(x) || x > h));
            let mut zeta: BTreeMap<u64, Fraction> = BTreeMap::new();
            for (j, &x) in path[..i].iter().enumerate() {
                if is_odd(x) {
                    add_to(&mut zeta, x, &pref[j] / Fraction::from_int(mul3(x) + 1));
                }
            }
            let keys: BTreeSet<u64> =
                laws[n].keys().chain(laws[landing].keys()).chain(zeta.keys()).copied().collect();
            for x in keys {
                let get = |m: &BTreeMap<u64, Fraction>| m.get(&x).cloned().unwrap_or_else(Fraction::zero);
                assert!(get(&laws[n]) == get(&zeta) + &pref[i] * get(&laws[landing]));
                totals.add("measure_cocycle_coordinate_checks", 1);
            }
            let dist = tv(&laws[n], &laws[landing]);
            let loss = Fraction::one() - &pref[i];
            let mut reciprocal = Fraction::zero();
            for &x in path[..i].iter().filter(|&&x| is_odd(x)) {
                reciprocal += fr(1, mul3(x) + 1);
            }
            assert!(dist <= loss && loss <= reciprocal);
            assert!(sum_values(&zeta) == loss);
            if dist > maximum {
                maximum = dist;
            }
            cases += 1;
            totals.add("passage_tv_and_product_checks", 1);
        }
        passage_rows.push(PassageRow { floor: h, sources: cases, largest_exact_tv: ratio(&maximum) });
    }

    // Coordinate averaging, including the cycle factor B_1=4.
    let mut coordinate_rows = Vec::new();
    for cutoff in [32u64, 128, 512, 2048] {
        let divisor = Fraction::from_int(cutoff);
        let mut charges: BTreeMap<u64, Fraction> = BTreeMap::new();
        let mut first: BTreeMap<u64, Fraction> = BTreeMap::new();
        for n in 1..=usize::try_from(cutoff).unwrap() {
            for (&x, value) in &laws[n] {
                add_to(&mut charges, x, value / &divisor);
            }
            for (j, &x) in paths[n].iter().enumerate() {
                if is_odd(x) {
                    add_to(&mut first, x, &weights[n][j] / &divisor);
                }
            }
        }
        for (&x, value) in &charges {
            let factor = Fraction::from_int(if x == 1 { 4 } else { 1 });
            let f = first.get(&x).cloned().unwrap_or_else(Fraction::zero);
            assert!(*value == factor * f / Fraction::from_int(mul3(x) + 1));
            totals.add("finite_first_hit_charge_coordinates", 1);
        }
        assert!(sum_values(&charges) == Fraction::one());
        let mut cut_rows = Vec::new();
        for r in [1u64, 7, 31, 127, 511, 2047, 8191] {
            let low: Fraction = charges.iter().filter(|&(&x, _)| x <= r).map(|(_, v)| v).sum();
            let high: Fraction = charges.iter().filter(|&(&x, _)| x > r).map(|(_, v)| v).sum();
            assert!(&low + &high == Fraction::one());
            cut_rows.push(CutRow {
                odd_target_cutoff: r,
                charge_through_cutoff: ratio(&low),
                charge_above_cutoff: ratio(&high),
            });
            totals.add("exact_finite_charge_partitions", 1);
        }
        coordinate_rows.push(CoordinateRow {
            source_cutoff: cutoff,
            odd_target_support: charges.len(),
            charge_at_one: ratio(&charges[&1]),
            partitions: cut_rows,
        });
    }

    Finite {
        scope: "Exact finite rational identities and complete paths into 1,4,2; no density limit inferred.",
        counts: totals,
        passage_rows,
        finite_charge_means: coordinate_rows,
    }
}

#[derive(Serialize)]
struct ClockRow {
    source_cutoff: u64,
    ordinary_clock: usize,
    logarithmic_coefficient: u64,
    mean_weight_lower: Ratio,
    mean_weight_upper: Ratio,
    mean_weight_decimal_for_orientation: PyFloat,
}

#[derive(Serialize)]
struct LogInterval {
    lower: Ratio,
    upper: Ratio,
    basis: &'static str,
}

#[derive(Serialize)]
struct Clocks {
    scope: &'static str,
    log_two_interval: LogInterval,
    direct_fraction_clock_comparisons: u64,
    source_clock_pairs: u64,
    rows: Vec<ClockRow>,
}

/// Certified rational intervals for finite means, not asymptotic bounds.
fn clock_checks() -> Clocks {
    let jmax = 16u32;
    let mut log_low = Fraction::zero();
    for j in 0..jmax {
        log_low += Fraction::new(1, BigInt::from(2 * j + 1) * BigInt::from(3u32).pow(2 * j + 1));
    }
    log_low = Fraction::from_int(2) * log_low;
    let remainder = Fraction::new(2, BigInt::from(2 * jmax + 1) * BigInt::from(3u32).pow(2 * jmax + 1))
        / (Fraction::one() - fr(1, 9));
    let log_high = &log_low + remainder;
    let scale = BigInt::one() << 48u32;
    let (mut rows, mut checked, mut clock_pairs) = (Vec::new(), 0u64, 0u64);
    for exponent in [6u64, 8, 10, 12, 14, 16] {
        let cutoff = 1u64 << exponent;
        let mut clocks: BTreeMap<usize, u64> = BTreeMap::new();
        for coefficient in [0u64, 4, 8, 11, 16] {
            let factor = Fraction::from_int(coefficient * exponent);
            let lo = &factor * &log_low;
            let hi = &factor * &log_high;
            let t = lo.floor();
            assert!(t == hi.floor());
            clocks.insert(usize::try_from(t).expect("small"), coefficient);
        }
        let mut sums: BTreeMap<usize, BigInt> = clocks.keys().map(|&t| (t, BigInt::zero())).collect();
        let mut positive_remainders: BTreeMap<usize, u64> = clocks.keys().map(|&t| (t, 0)).collect();
        let maximum = *clocks.keys().next_back().unwrap();
        let mut pow3 = vec![BigInt::one()];
        for j in 0..maximum {
            let next = &pow3[j] * 3u32;
            pow3.push(next);
        }
        for n in 1..=cutoff {
            let (mut x, mut odd) = (n, 0usize);
            let mut direct = if n <= 64 { Some(Fraction::one()) } else { None };
            for t in 0..=maximum {
                if clocks.contains_key(&t) {
                    let a = BigInt::from(n) * &pow3[odd];
                    let b = (BigInt::one() << (t - odd)) * BigInt::from(x);
                    assert!(a.is_positive_value() && a <= b);
                    if let Some(d) = &direct {
                        assert!(Fraction::new(a.clone(), b.clone()) == *d);
                        checked += 1;
                    }
                    let top = &scale * &a;
                    let (q, r) = (&top / &b, &top % &b);
                    *sums.get_mut(&t).unwrap() += q;
                    *positive_remainders.get_mut(&t).unwrap() += u64::from(!r.is_zero());
                    clock_pairs += 1;
                }
                if t < maximum {
                    if is_odd(x) {
                        if let Some(d) = direct.as_mut() {
                            *d *= fr(mul3(x), mul3(x) + 1);
                        }
                        odd += 1;
                    }
                    x = u64::try_from(ordinary(&BigInt::from(x))).expect("fits");
                }
            }
        }
        for (&t, &coefficient) in &clocks {
            let denominator = BigInt::from(cutoff) * &scale;
            let lo = Fraction::new(sums[&t].clone(), denominator.clone());
            let hi = Fraction::new(&sums[&t] + BigInt::from(positive_remainders[&t]), denominator);
            assert!(!lo.is_negative() && lo <= hi && hi <= Fraction::one());
            assert!(&hi - &lo <= Fraction::new(1, scale.clone()));
            let mid = (&lo + &hi) / Fraction::from_int(2);
            rows.push(ClockRow {
                source_cutoff: cutoff,
                ordinary_clock: t,
                logarithmic_coefficient: coefficient,
                mean_weight_lower: ratio(&lo),
                mean_weight_upper: ratio(&hi),
                mean_weight_decimal_for_orientation: PyFloat(mid.to_f64()),
            });
        }
        println!("Finite clock population passed: {cutoff}");
    }
    Clocks {
        scope: "Finite ordinary clocks only; exact integer enclosures with width at most 2^-48.",
        log_two_interval: LogInterval {
            lower: ratio(&log_low),
            upper: ratio(&log_high),
            basis: "Positive atanh series and a geometric bound on its remaining terms.",
        },
        direct_fraction_clock_comparisons: checked,
        source_clock_pairs: clock_pairs,
        rows,
    }
}

trait PositiveValue {
    fn is_positive_value(&self) -> bool;
}

impl PositiveValue for BigInt {
    fn is_positive_value(&self) -> bool {
        self.sign() == num_bigint::Sign::Plus
    }
}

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
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-weighted-dissipation-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if i > 0 && text.as_bytes()[i - 1] != b'\n' {
            match text[i..].find('\n') {
                Some(k) => i += k + 1,
                None => break,
            }
            continue;
        }
        let step = text[i..].chars().next().unwrap().len_utf8();
        if text.as_bytes()[i] == b'\'' {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(r) = rest.strip_prefix(" depends on axioms:") {
                    let r2 = r.trim_start();
                    if let Some(inner) = r2.strip_prefix('[') {
                        if let Some(k) = inner.find(']') {
                            blocks.push((name.to_owned(), inner[..k].to_owned()));
                            i = text.len() - (inner.len() - k - 1);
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
        i += step;
    }
    blocks
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: PyFloat,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in ["CollatzContradiction.lean", SOURCE] {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> =
            ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()].to_vec();
        let start = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let found = axiom_blocks(&text);
            assert!(found.len() == THEOREMS.len());
            let names: BTreeSet<&str> = found.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("WeightedDissipation.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (_, axioms) in &found {
                assert!(axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            elapsed_seconds: PyFloat(python_float::round(start.elapsed().as_secs_f64(), 3)),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Lean passed: {source}");
    }
    (version, builds)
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
struct Replay<'a> {
    finite_path_checks: &'a Finite,
    finite_clock_checks: &'a Clocks,
}

#[derive(Serialize)]
struct ExternalReview {
    url: &'static str,
    scope: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    downloaded_source_sha256: Option<String>,
}

#[derive(Serialize)]
struct Verification<'a> {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    map_scope: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 5],
    python_scope: Replay<'a>,
    external_source_review: ExternalReview,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior = [
        "results/finite-path-packing/verification.json",
        "results/clocked-minimum/verification.json",
        "results/density-to-pointwise/written-review.json",
    ];
    let mut prior_counts = OrderedMap::<usize>::new();
    for record in prior {
        let data: Value = serde_json::from_str(&fs::read_to_string(root(record)).unwrap()).unwrap();
        let hashes = data["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{record} {path}");
        }
        prior_counts.insert(record, hashes.len());
    }
    let (version, builds) = build();
    let finite = finite_checks();
    let shown: Vec<String> = finite.counts.iter().map(|(k, v)| format!("'{k}': {v}")).collect();
    println!("Exact path and measure checks passed: {{{}}}", shown.join(", "));
    let clocks = clock_checks();
    let replay = Replay { finite_path_checks: &finite, finite_clock_checks: &clocks };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = [
        "CollatzContradiction.lean", SOURCE, SELF_PATH,
        "docs/WEIGHTED-DISSIPATION.md", "docs/FINITE-PATH-PACKING.md",
        "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/DENSITY-TO-POINTWISE.md",
        "docs/CLOCKED-MINIMUM.md", "results/predecessor-density-review/verification.json",
    ]
    .map(str::to_owned)
    .to_vec();
    files.extend(prior.map(str::to_owned));
    files.push(format!("{OUT_DIR}/replay.json"));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let external_path = Path::new("/tmp/collatz-tao-basin-densities.tex");
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        map_scope: "Actual ordinary positive-integer Collatz.",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: prior_counts,
        kernel_scope: [
            "Integer finite loss conservation and concatenation.",
            "Exact affine weight identity using odd and even ordinary step factors.",
            "Positive loss on every positive return and geometric cycle repetition.",
        ],
        written_scope: [
            "Using prior written packing, the infinite weight is positive exactly on divergent orbits.",
            "Conditional on prior written passage mixing, complete loss laws converge in total variation for natural source averages.",
            "Their mass at infinity is d, and d plus the cycle-corrected first-hit charge series is one.",
            "External PLD makes d=0 equivalent to universal eventual periodicity; this premise remains unproved.",
            "Under the prior written clock theorem, finite mean weight at c log X tends to one below 3/log(4/3) and d above it.",
        ],
        python_scope: replay,
        external_source_review: ExternalReview {
            url: "https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/main/paper/tao-basin-densities.tex",
            scope: "Read as related work only. No new external theorem, uniform reciprocal bound, or public Lean audit is adopted.",
            downloaded_source_sha256: external_path.exists().then(|| digest(external_path)),
        },
        not_proved: [
            "d=0 or equality of the finite-target charge series to one.",
            "Any effective asymptotic error bound at the sampled source or clock cutoffs.",
            "Exclusion of additional positive cycles or proof/disproof of full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("PASS: weighted dissipation; Collatz remains unresolved.");
}
