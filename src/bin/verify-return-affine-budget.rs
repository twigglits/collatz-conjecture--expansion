//! Exact finite support for the written all-return affine budget: direct affine compositions and
//! lifts, fixed-clock binary periods with fractional coefficient moments enclosed by integer roots
//! (never float decisions), fibre costs, the killed-return drift census, ternary-period moments and
//! exact exponent checks, after authenticating three prior records, with fresh Lean builds of
//! eleven files. Probability, Haar norms, concentration and infinite sums remain written.
//! It reproduces the output of the Python script `verify_return_affine_budget.py`.

#[path = "../return_affine_budget.rs"]
mod return_affine_budget;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use return_affine_budget::{power_bounds, precision};
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-return-affine-budget.rs";
const SOURCE: &str = "lean/ReturnAffineBudget.lean";
const SOURCES: [&str; 11] = [
    "CollatzAffine.lean", "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean", "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean", "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean", "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean", "lean/BinaryImageEnergy.lean", SOURCE,
];
const THEOREMS: [&str; 8] = [
    "augmented_snoc", "augmented_lift", "numerator_append", "augmented_append",
    "power_count_children", "power_count_mass", "finite_drift_budget", "augmented_fibre_rank",
];
const PRIOR: [&str; 3] = [
    "results/binary-image-energy/verification.json",
    "results/return-correction-moments/verification.json",
    "results/return-occupation-density/verification.json",
];

/// A big integer written as a plain JSON number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = self.0.to_string().parse().expect("a JSON number");
        number.serialize(serializer)
    }
}

fn big(n: i128) -> BigInt {
    BigInt::from(n)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

// Checked integer arithmetic (Python integers do not wrap).
fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("no overflow")
}
fn sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b).expect("no overflow")
}
fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}
fn pow3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}
fn shl(t: i128) -> i128 {
    1i128.checked_shl(u32::try_from(t).expect("fits in u32")).expect("no overflow")
}

fn step(n: i128) -> i128 {
    if n & 1 == 1 { add(mul(3, n), 1).div_euclid(2) } else { n.div_euclid(2) }
}

/// `(n after t steps, number of odd values met)`.
fn direct(n: i128, t: i128) -> (i128, i128) {
    let (mut n, mut a) = (n, 0);
    for _ in 0..t {
        a += n & 1;
        n = step(n);
    }
    (n, a)
}

fn selected_return_at(n: i128, t: i128) -> Option<(i128, i128, i128)> {
    let (mut x, mut y, mut a, mut b) = (n, n + 1, 0i128, 0i128);
    for _ in 0..t {
        a += x & 1;
        b += y & 1;
        x = step(x);
        y = step(y);
        if a == b && x == y {
            return None;
        }
    }
    if a == b { Some((a, x, (x - y).abs())) } else { None }
}

fn f(n: i128, d: i128) -> Fraction {
    Fraction::new(n, d)
}

/// `[numerator, denominator]` of a fraction.
fn rational(x: &Fraction) -> [J; 2] {
    [J(x.numerator().clone()), J(x.denominator().clone())]
}

#[derive(Serialize)]
struct Enclosed {
    lower: [J; 2],
    upper: [J; 2],
}

fn enclosed(lo: &BigInt, hi: &BigInt, denominator: &BigInt) -> Enclosed {
    Enclosed {
        lower: rational(&Fraction::new(lo.clone(), denominator.clone())),
        upper: rational(&Fraction::new(hi.clone(), denominator.clone())),
    }
}

fn powers() -> [Fraction; 3] {
    [f(9, 8), f(19, 16), f(3, 2)]
}

fn composition_checks(counts: &mut Counter) {
    for n in 0..1024i128 {
        for t in [0i128, 1, 2, 4, 8, 16] {
            let (x, a) = direct(n, t);
            let nn = sub(mul(shl(t), x), mul(pow3(a), n));
            let cnum = add(pow3(a), nn);
            for h in [0i128, 1, 2, 5, 9, 17] {
                let (y, b) = direct(x, h);
                let nh = sub(mul(shl(h), y), mul(pow3(b), x));
                let (z, c) = direct(n, t + h);
                let ntotal = sub(mul(shl(t + h), z), mul(pow3(c), n));
                assert!((y, a + b) == (z, c));
                assert!(nn >= 0 && nh >= 0);
                assert!(ntotal == add(mul(pow3(b), nn), mul(shl(t), nh)));
                assert!(add(pow3(c), ntotal) == add(mul(pow3(b), cnum), mul(shl(t), nh)));
                counts.add("direct_affine_composition_checks", 1);
            }
            for q in [1i128, 7] {
                let source = add(mul(shl(t), q), n);
                let (y, b) = direct(source, t);
                let ny = sub(mul(shl(t), y), mul(pow3(b), source));
                assert!(b == a && ny == nn);
                counts.add("direct_augmented_lift_checks", 1);
            }
        }
    }
}

type Fibres = HashMap<(i128, i128), Vec<i128>>;

fn component_bounds(t: i128, fibres: &Fibres, counts: &mut Counter, label: &str) {
    let mut by_count: BTreeMap<i128, Vec<&Vec<i128>>> = BTreeMap::new();
    for (&(a, _), nums) in fibres {
        let d = pow3(a);
        let mut sorted = nums.clone();
        sorted.sort();
        let quotients: Vec<i128> = sorted.iter().map(|&num| (num - d).div_euclid(d)).collect();
        assert!(quotients.windows(2).all(|w| w[0] != w[1]));
        assert!(quotients.iter().enumerate().all(|(j, &q)| q >= i128::try_from(j).unwrap()));
        assert!(sorted.iter().enumerate().all(|(j, &num)| mul(d, i128::try_from(j + 1).unwrap()) <= num));
        by_count.entry(a).or_default().push(nums);
        counts.add(&format!("{label}_ordered_fibre_checks"), 1);
    }
    let den = big(shl(t));
    for p in powers() {
        let alpha = &p - Fraction::one();
        for (&a, groups) in &by_count {
            let d = big(pow3(a));
            let mut lhs_hi = BigInt::from(0);
            let mut rhs_lo = BigInt::from(0);
            for nums in groups {
                lhs_hi += power_bounds(&(&d * BigInt::from(nums.len())), &den, &p).1;
            }
            for nums in groups {
                for &num in nums.iter() {
                    rhs_lo += power_bounds(&big(num), &den, &alpha).0;
                }
            }
            // Fraction(lhs_hi, d) <= p * Fraction(rhs_lo, 1 << t)
            assert!(Fraction::new(lhs_hi, d) <= &p * Fraction::new(rhs_lo, den.clone()));
            counts.add(&format!("{label}_fractional_component_bounds"), 1);
        }
    }
}

#[derive(Serialize)]
struct PeriodRow {
    clock: i128,
    source_count: u64,
    return_prefixes: usize,
    full_coefficient_moments: OrderedMap<Enclosed>,
    return_layer_coefficient_moments: OrderedMap<Enclosed>,
}

/// One entry per return prefix: `(t, a, x)`; the other fields of Python's tuples are never read.
type Records = Vec<(i128, i128, i128)>;

fn comb(n: i128, k: i128) -> i128 {
    let mut result = 1i128;
    for i in 1..=k {
        result = mul(result, n - k + i) / i;
    }
    result
}

fn finite_periods(counts: &mut Counter) -> (Vec<PeriodRow>, Records) {
    let (mut rows, mut records) = (Vec::new(), Records::new());
    let precision = precision();
    let etas = [f(1, 4), f(1, 2)];
    for t in 0..17i128 {
        let size = usize::try_from(t).unwrap() + 1;
        let mut hist = vec![0i128; size];
        let (mut fibres, mut selected) = (Fibres::new(), Fibres::new());
        let mut moments = [[BigInt::from(0), BigInt::from(0)], [BigInt::from(0), BigInt::from(0)]];
        let mut selected_moments = moments.clone();
        let den = big(shl(t));
        for r in 0..shl(t) {
            let (x, a) = direct(r, t);
            let n = sub(mul(shl(t), x), mul(pow3(a), r));
            assert!(n >= 0);
            let num = add(pow3(a), n);
            hist[usize::try_from(a).unwrap()] += 1;
            let key = (a, x.rem_euclid(pow3(a)));
            fibres.entry(key).or_default().push(num);
            let roots: Vec<(BigInt, BigInt)> = etas.iter().map(|eta| power_bounds(&big(num), &den, eta)).collect();
            for (i, (lo, hi)) in roots.iter().enumerate() {
                moments[i][0] += lo;
                moments[i][1] += hi;
            }
            counts.add("direct_full_period_rows", 1);
            if t != 0 && r % 2 == 0 {
                let returned = selected_return_at(r, t);
                counts.add("direct_adjacent_return_tests", 1);
                if let Some((ar, xr, dd)) = returned {
                    assert!((ar, xr) == (a, x) && dd > 0);
                    selected.entry(key).or_default().push(num);
                    records.push((t, a, x));
                    for (i, (lo, hi)) in roots.iter().enumerate() {
                        selected_moments[i][0] += lo;
                        selected_moments[i][1] += hi;
                    }
                    counts.add("nonfused_even_return_prefixes", 1);
                }
            }
        }
        for a in 0..=t {
            assert!(hist[usize::try_from(a).unwrap()] == comb(t, a));
        }
        for z in [0i128, 1, 2, 3, 5, 11] {
            let mut total = BigInt::from(0);
            for (a, &m) in hist.iter().enumerate() {
                total += BigInt::from(m) * big(z).pow(u32::try_from(a).unwrap());
            }
            assert!(total == big(1 + z).pow(u32::try_from(t).unwrap()));
            counts.add("exact_generating_polynomial_checks", 1);
        }
        let mut fourth = 0i128;
        for (a, &m) in hist.iter().enumerate() {
            let c = 2 * i128::try_from(a).unwrap() - t;
            fourth = add(fourth, mul(m, c * c * c * c));
        }
        assert!(fourth == mul(3 * t * t - 2 * t, shl(t)));
        counts.add("centered_binomial_fourth_moments", 1);
        // These safe fixed-clock constants follow from r_1/4<39/40,
        // r_1/2<31/32, and the additive moment term at most 1/2.
        assert!(2 * 91 * 91 > 128 * 128 && 2 * 157 * 157 > 3 * 128 * 128);
        assert!(91 + 157 == 8 * 31);
        assert!(moments[0][1] <= BigInt::from(21) * &precision * &den);
        assert!(moments[1][1] <= BigInt::from(17) * &precision * &den);
        component_bounds(t, &fibres, counts, "full");
        component_bounds(t, &selected, counts, "selected");
        let scale = &precision * &den;
        let mut full = OrderedMap::new();
        let mut layer = OrderedMap::new();
        for (i, eta) in etas.iter().enumerate() {
            full.insert(&eta.to_string(), enclosed(&moments[i][0], &moments[i][1], &scale));
            layer.insert(&eta.to_string(), enclosed(&selected_moments[i][0], &selected_moments[i][1], &scale));
        }
        rows.push(PeriodRow {
            clock: t,
            source_count: 1u64 << t,
            return_prefixes: selected.values().map(Vec::len).sum(),
            full_coefficient_moments: full,
            return_layer_coefficient_moments: layer,
        });
        println!("Exact binary period and fractional fibre costs passed: {t}");
    }
    (rows, records)
}

#[derive(Serialize)]
struct KilledRow {
    return_index: usize,
    prefix_mass: [J; 2],
    coefficient_quarter_moment: Enclosed,
}

#[derive(Serialize)]
struct Killed {
    clock_cap: i128,
    source_count: i128,
    rows: Vec<KilledRow>,
    coefficient_budget_through_cap: Enclosed,
    scope: &'static str,
}

fn killed_return_budget(counts: &mut Counter) -> Killed {
    let cap = 14i128;
    let eta = f(1, 4);
    let population = shl(cap);
    let precision = precision();
    let size = usize::try_from(cap).unwrap() + 2;
    let mut mass = vec![0i128; size];
    mass[0] = population;
    let mut moments = vec![[BigInt::from(0), BigInt::from(0)]; size];
    moments[0] = [big(population) * &precision, big(population) * &precision];
    for n in 0..population {
        let (mut x, mut y, mut a, mut b, mut j) = (n, n + 1, 0i128, 0i128, 0usize);
        let (mut last_t, mut last_x, mut last_a, mut last_num) = (0i128, n, 0i128, 1i128);
        for t in 1..=cap {
            a += x & 1;
            b += y & 1;
            x = step(x);
            y = step(y);
            if a != b {
                continue;
            }
            if x == y {
                break;
            }
            j += 1;
            let num = sub(add(pow3(a), mul(shl(t), x)), mul(pow3(a), n));
            let (delta_a, h) = (a - last_a, t - last_t);
            let correction = sub(mul(shl(h), x), mul(pow3(delta_a), last_x));
            assert!(correction >= 0);
            assert!(num == add(mul(pow3(delta_a), last_num), mul(shl(last_t), correction)));
            (last_t, last_x, last_a, last_num) = (t, x, a, num);
            let (lo, hi) = power_bounds(&big(num), &big(shl(t)), &eta);
            moments[j][0] += lo;
            moments[j][1] += hi;
            mass[j] += 1;
            counts.add("direct_cumulative_return_compositions", 1);
        }
    }
    let max_index = (0..size).filter(|&j| mass[j] > 0).max().unwrap();
    let denominator = big(population) * &precision;
    let mut rows = Vec::new();
    for j in 0..=max_index {
        let (lo, hi) = (&moments[j][0], &moments[j][1]);
        let next_hi = &moments[j + 1][1];
        assert!(BigInt::from(40) * next_hi <= BigInt::from(39) * lo + BigInt::from(180) * big(mass[j]) * &precision);
        counts.add("finite_killed_return_drift_checks", 1);
        rows.push(KilledRow {
            return_index: j,
            prefix_mass: rational(&Fraction::new(mass[j], population)),
            coefficient_quarter_moment: enclosed(lo, hi, &denominator),
        });
    }
    let total_lo: BigInt = moments.iter().map(|m| m[0].clone()).sum();
    let total_hi: BigInt = moments.iter().map(|m| m[1].clone()).sum();
    let total_mass: i128 = mass.iter().sum();
    assert!(total_hi <= BigInt::from(40) * big(population) * &precision + BigInt::from(180) * big(total_mass) * &precision);
    Killed {
        clock_cap: cap,
        source_count: population,
        rows,
        coefficient_budget_through_cap: enclosed(&total_lo, &total_hi, &denominator),
        scope: "All initial parities; nonfused returns through the stated clock cap, including index zero. No infinite bound is inferred from this census.",
    }
}

fn explicit_density(records: &Records, cap: i128) -> Vec<i128> {
    let period = pow3(cap);
    let mut values = vec![0i128; usize::try_from(period).unwrap()];
    for &(t, a, x) in records {
        if t <= cap {
            let d = pow3(a);
            let weight = mul(shl(cap - t), d);
            let mut z = x.rem_euclid(d);
            while z < period {
                let slot = &mut values[usize::try_from(z).unwrap()];
                *slot = add(*slot, weight);
                z += d;
            }
        }
    }
    values
}

#[derive(Serialize)]
struct DensityRow {
    clock_cap: i128,
    ternary_period: usize,
    moments: OrderedMap<Enclosed>,
}

fn finite_density_moments(records: &Records, counts: &mut Counter) -> Vec<DensityRow> {
    let mut rows = Vec::new();
    let precision = precision();
    for cap in [4i128, 6, 8, 9] {
        let values = explicit_density(records, cap);
        let mut expected_mass = Fraction::zero();
        for &(t, _, _) in records {
            if t <= cap {
                expected_mass += f(1, shl(t));
            }
        }
        let total: i128 = values.iter().sum();
        let length = i128::try_from(values.len()).unwrap();
        assert!(f(total, mul(length, shl(cap))) == expected_mass);
        let mut row = DensityRow { clock_cap: cap, ternary_period: values.len(), moments: OrderedMap::new() };
        for p in powers() {
            let (mut lo_sum, mut hi_sum) = (BigInt::from(0), BigInt::from(0));
            let den = big(shl(cap));
            for &v in &values {
                let (lo, hi) = power_bounds(&big(v), &den, &p);
                lo_sum += lo;
                hi_sum += hi;
            }
            row.moments.insert(&p.to_string(), enclosed(&lo_sum, &hi_sum, &(BigInt::from(values.len()) * &precision)));
            counts.add("direct_ternary_fractional_power_values", u64::try_from(values.len()).unwrap());
        }
        rows.push(row);
    }
    rows
}

#[derive(Serialize)]
struct Unweighted {
    power: [J; 2],
    coefficient_moment: [J; 2],
    dyadic_power_before_pth_root: [J; 2],
}

#[derive(Serialize)]
struct Weighted {
    separation_power: [J; 2],
    auxiliary_power: [J; 2],
    base_power: [J; 2],
    density_power: [J; 2],
}

#[derive(Serialize)]
struct Exponents {
    unweighted: Vec<Unweighted>,
    weighted: Vec<Weighted>,
}

fn exponent_checks(counts: &mut Counter) -> Exponents {
    let one = Fraction::one();
    let half = f(1, 2);
    for d in 2..161i128 {
        for n in (d + 1)..((6 * d + 4) / 5) {
            let p = f(n, d);
            if p >= f(6, 5) {
                continue;
            }
            let alpha = &p - &one;
            let threshold = &alpha / (&one - f(3, 1) * &alpha);
            let eta = (&threshold + &half) / f(2, 1);
            let exponent = f(3, 1) * &alpha / f(2, 1) - &half + &alpha / (f(2, 1) * &eta);
            let limiting = (f(5, 1) * &alpha - &one) / f(2, 1);
            assert!(Fraction::zero() < alpha && alpha < threshold && threshold < eta && eta < half);
            assert!(exponent < Fraction::zero());
            assert!(&exponent - &limiting == &alpha * (&one - f(2, 1) * &eta) / (f(2, 1) * &eta));
            assert!((f(17, 1) * &alpha - f(8, 1)) / &p < f(-1, 1));
            counts.add("exact_dyadic_and_atypical_exponent_checks", 1);
        }
    }
    let mut examples = Vec::new();
    for p in [f(9, 8), f(7, 6), f(19, 16), f(119, 100)] {
        let alpha = &p - &one;
        let eta = (&alpha / (&one - f(3, 1) * &alpha) + &half) / f(2, 1);
        let exponent = f(3, 1) * &alpha / f(2, 1) - &half + &alpha / (f(2, 1) * &eta);
        examples.push(Unweighted {
            power: rational(&p),
            coefficient_moment: rational(&eta),
            dyadic_power_before_pth_root: rational(&exponent),
        });
    }
    let mut weighted = Vec::new();
    for beta in [f(0, 1), f(1, 8), f(1, 4), f(3, 8)] {
        for d in [32i128, 128, 512] {
            let gamma = &half - f(1, d);
            let p0 = f(6, 5) - f(1, d);
            let theta = &beta / &gamma;
            let p = &one / (&theta + (&one - &theta) / &p0);
            assert!(Fraction::zero() <= theta && theta < one && one < p && p < f(6, 1) / (f(5, 1) + f(2, 1) * &beta));
            assert!(&one / &p == &theta + (&one - &theta) / &p0);
            counts.add("exact_weighted_exponent_checks", 1);
            weighted.push(Weighted {
                separation_power: rational(&beta),
                auxiliary_power: rational(&gamma),
                base_power: rational(&p0),
                density_power: rational(&p),
            });
        }
    }
    Exponents { unweighted: examples, weighted }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: f64,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

/// The `'name' depends on axioms: [..]` or `'name' does not depend on any axioms` lines
/// of the Lean output, as the regex with the multiline flag found them.
fn axiom_roots(text: &str) -> Vec<(String, String)> {
    let mut roots = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        if !line.starts_with('\'') {
            continue;
        }
        let rest = &text[start + 1..];
        let Some(end) = rest.find('\'') else { continue };
        if end == 0 {
            continue;
        }
        let name = &rest[..end];
        let Some(after) = rest[end + 1..].strip_prefix(' ') else { continue };
        if let Some(tail) = after.strip_prefix("depends on axioms:") {
            let tail = tail.trim_start();
            if let Some(list) = tail.strip_prefix('[')
                && let Some(close) = list.find(']')
            {
                roots.push((name.to_string(), list[..close].to_string()));
            }
        } else if after.starts_with("does not depend on any axioms") {
            roots.push((name.to_string(), String::new()));
        }
    }
    roots
}

fn build_lean(root: &Path, out: &Path, directory: &Path) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let roots = axiom_roots(&text);
            assert!(roots.len() == THEOREMS.len());
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnAffineBudget.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            elapsed_seconds: elapsed,
            fresh_build: true,
            native_computation_used: false,
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay {
    binary_periods: Vec<PeriodRow>,
    killed_return_budget: Killed,
    finite_ternary_moments: Vec<DensityRow>,
    exponent_examples: Exponents,
    counts: Counter,
    fractional_enclosure_denominator: J,
    finite_power_scope: &'static str,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 5],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).expect("fits in i64"), now.subsec_micros());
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
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/return-affine-budget");
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = OrderedMap::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        authenticated.insert(prior, hashes.len());
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-return-affine-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counter::new();
    composition_checks(&mut counts);
    println!("Direct affine compositions and lifts passed.");
    let (periods, records) = finite_periods(&mut counts);
    let killed = killed_return_budget(&mut counts);
    let ternary = finite_density_moments(&records, &mut counts);
    let exponents = exponent_checks(&mut counts);
    let replay = Replay {
        binary_periods: periods,
        killed_return_budget: killed,
        finite_ternary_moments: ternary,
        exponent_examples: exponents,
        counts: counts.clone(),
        fractional_enclosure_denominator: J(precision()),
        finite_power_scope: "p=3/2 is included only in finite moment and fibre checks; no infinite all-return claim is made at that exponent.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/RETURN-AFFINE-BUDGET.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/return-affine-budget/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for file in &files {
        sha256.insert(file, digest(&root.join(file)));
    }
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: authenticated,
        kernel_scope: [
            "All-depth numerator and augmented-numerator composition, one-step recurrence, and source lifts.",
            "Parity-count generating-polynomial identities for every natural argument and depth.",
            "Finite natural-number drift-budget algebra after clearing denominators, and ordered augmented fibre cost.",
        ],
        written_scope: [
            "Uniform fixed-clock fractional moments of the cumulative affine coefficient C=lambda+B for powers below one.",
            "Summable cumulative affine-coefficient moments at every nonfused return for powers below one half.",
            "Fractional fixed-count image-fibre inequality and binomial concentration of the full parity count.",
            "Atypical count components are Lp-summable; typical dyadic return blocks are Lp-summable for 1<p<6/5.",
            "All-return separation-weighted density is in Lp for 0<=beta<1/2 and 1<=p<6/(5+2*beta).",
        ],
        finite_scope: counts,
        floating_scope: "None in verification decisions.",
        external_scope: "No new external theorem. Prior written return-law, occupation-tail, and fibre-injection arguments are reused with authenticated records.",
        not_proved: [
            "The endpoint p=6/(5+2*beta), optimal integrability, or full L2 integrability.",
            "Infinite-cutoff trace bounds on a fixed ordinary integer interval.",
            "Complementary power bounds for actual accumulated gradients or the required density-gradient pairing.",
            "Universal temporal criterion Q, a bounded actual-energy subsequence, escape exclusion, other-cycle exclusion, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: eight kernel roots and exact finite affine-budget checks; infinite Lp proof remains written and Collatz unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_and_returns_match_python() {
        assert_eq!(direct(7, 3), (26, 3));
        assert_eq!(direct(6, 2), (5, 1));
        assert_eq!(selected_return_at(0, 1), None);
        assert_eq!(comb(5, 2), 10);
        assert_eq!(enclosed(&big(6), &big(9), &big(12)).upper[0].0, big(3));
    }
}
