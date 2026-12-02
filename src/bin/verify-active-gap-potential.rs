//! Kernel arithmetic and exact finite support for the active-gap potential: exact Green potential
//! and geometric identities, direct enumerations of active blocks, fresh returns and cumulative
//! returns with exact fractional-moment enclosures, exponent checks, authentication of prior
//! records, and fresh Lean builds of twelve files. Unfinished finite paths are never declared
//! returned. It reproduces the output of the Python script `verify_active_gap_potential.py`.

#[path = "../return_affine_budget.rs"]
mod return_affine_budget;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-active-gap-potential.rs";
const OUT_DIR: &str = "results/active-gap-potential";
const SOURCE: &str = "lean/ActiveGapPotential.lean";
/// `AFFINE_SOURCES` of `verify_return_affine_budget.py` (private copy: the shared module has no list).
const AFFINE_SOURCES: [&str; 11] = [
    "CollatzAffine.lean", "lean/CoalescenceTail.lean", "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean", "lean/CountReturnClock.lean", "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean", "lean/ReversalPersistence.lean", "lean/ReturnImageBounds.lean",
    "lean/BinaryImageEnergy.lean", "lean/ReturnAffineBudget.lean",
];
const THEOREMS: [&str; 9] = [
    "min_curvature", "total_diagonal", "green_boundary", "green_cap", "green_curvature",
    "linear_geometric_identity", "quadratic_geometric_identity", "geometric_caps",
    "fractional_slope_constants",
];
const PRIOR: [&str; 3] = [
    "results/return-affine-budget/verification.json",
    "results/return-occupation-density/verification.json",
    "results/count-return-clock/verification.json",
];

/// An integer of any size as a JSON number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn rational(x: &Fraction) -> [J; 2] {
    [J(x.numerator().clone()), J(x.denominator().clone())]
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root_path(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn pow3(n: u32) -> BigUint {
    BigUint::from(3u32).pow(n)
}

fn two_pow(n: u32) -> BigUint {
    BigUint::one() << n
}

fn fr(n: i64) -> Fraction {
    Fraction::from(n)
}

fn fbig(n: &BigInt) -> Fraction {
    Fraction::from(n.clone())
}

/// `CASES`: (eta, rcap, q, budget).
fn cases() -> [(Fraction, Fraction, Fraction, i64); 3] {
    [
        (Fraction::new(1, 2), Fraction::new(31, 32), Fraction::new(63, 64), 8577),
        (Fraction::new(3, 4), Fraction::new(63, 64), Fraction::new(127, 128), 33537),
        (Fraction::new(7, 8), Fraction::new(127, 128), Fraction::new(255, 256), 132609),
    ]
}

/// `root(value, eta)`: the enclosure of `value ** eta` as fractions.
fn root(value: &Fraction, eta: &Fraction) -> (Fraction, Fraction) {
    let (lo, hi) = return_affine_budget::power_bounds(value.numerator(), value.denominator(), eta);
    let p = return_affine_budget::precision();
    (Fraction::new(lo, p.clone()), Fraction::new(hi, p))
}

type GreenKey = (BigInt, BigInt, i64);

thread_local! {
    static GREEN: RefCell<HashMap<GreenKey, Fraction>> = RefCell::new(HashMap::new());
}

/// `green(q, d)`, cached as `lru_cache` does.
fn green(q: &Fraction, d: i64) -> Fraction {
    let key = (q.numerator().clone(), q.denominator().clone(), d);
    if let Some(hit) = GREEN.with(|c| c.borrow().get(&key).cloned()) {
        return hit;
    }
    let top = fr(8) - fr(4) * q - fr(2) * q.pow(d) * (fr(d + 4) - fr(d + 2) * q);
    let value = top / (fr(1) - q).pow(3);
    GREEN.with(|c| c.borrow_mut().insert(key, value.clone()));
    value
}

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1u32 } else { n >> 1u32 }
}

fn green_checks(counts: &mut Counter) {
    for h in 0..33i64 {
        let hu = usize::try_from(h).unwrap();
        let all: [Vec<i64>; 3] = [
            vec![1; hu],
            (0..h).map(|j| j * j + 3 * j + 5).collect(),
            (0..h).map(|j| if j % 3 != 0 { 0 } else { j + 1 }).collect(),
        ];
        for costs in &all {
            let values: Vec<i64> = (0..h + 3)
                .map(|d| (0..h).map(|j| d.min(j + 1) * costs[usize::try_from(j).unwrap()]).sum())
                .collect();
            assert!(values[0] == 0);
            let cap: i64 = (0..h).map(|j| (j + 1) * costs[usize::try_from(j).unwrap()]).sum();
            assert!(values.iter().all(|&v| 0 <= v && v <= cap));
            for d in 1..=h {
                let du = usize::try_from(d).unwrap();
                assert!(2 * values[du] == values[du - 1] + values[du + 1] + costs[du - 1]);
                counts.add("finite_integer_green_curvatures", 1);
            }
        }
    }
    for a in [0u32, 1, 2, 5, 63] {
        for c in [1u32, 2, 7] {
            let (a, c) = (BigInt::from(a), BigInt::from(c));
            let b = &a + &c;
            for h in 0..25u32 {
                let hb = BigInt::from(h);
                let (mut linear, mut quadratic) = (BigInt::zero(), BigInt::zero());
                for j in 0..h {
                    let w = a.pow(j) * b.pow(h - 1 - j);
                    let jb = BigInt::from(j);
                    linear += (&jb + 4) * &w;
                    quadratic += (&jb + 1) * (&jb + 4) * &w;
                }
                assert!(&c * &c * &linear + a.pow(h) * ((&hb + 4) * &c + &a) == (&a + 4 * &c) * b.pow(h));
                assert!(
                    c.pow(3) * &quadratic
                        + a.pow(h)
                            * ((&hb + 1) * (&hb + 4) * &c * &c + (2 * &hb + 6) * &a * &c + 2 * &a * &a)
                        == (2 * &a + 4 * &c) * b.pow(h + 1)
                );
                counts.add("homogeneous_geometric_identity_pairs", 1);
            }
        }
    }
    let cs = cases();
    let mut qs = vec![Fraction::new(1, 3), Fraction::new(2, 3), Fraction::new(9, 10)];
    qs.extend(cs.iter().map(|c| c.2.clone()));
    for q in &qs {
        assert!(green(q, 0) == fr(0));
        assert!(green(q, 1) == (fr(8) - fr(6) * q) / (fr(1) - q).pow(2));
        for d in 1..65i64 {
            assert!(fr(0) <= green(q, d) && green(q, d) <= (fr(8) - fr(4) * q) / (fr(1) - q).pow(3));
            assert!(
                (green(q, d - 1) + green(q, d + 1)) / fr(2) == green(q, d) - q.pow(d - 1) * fr(d + 3)
            );
            for h in [d, d + 1, d + 9] {
                let mut partial = fr(0);
                for j in 1..=h {
                    partial = partial + fr(d.min(j)) * q.pow(j - 1) * fr(j + 3);
                }
                let partial = fr(2) * partial;
                let tail = fr(2) * fr(d) * q.pow(h) * (fr(h + 4) - fr(h + 3) * q) / (fr(1) - q).pow(2);
                assert!(partial + tail == green(q, d));
                counts.add("exact_green_series_tail_checks", 1);
            }
            counts.add("rational_green_curvatures_and_caps", 1);
        }
    }
    let half = Fraction::new(1, 2);
    let three_halves = Fraction::new(3, 2);
    for (eta, rcap, q, budget) in &cs {
        assert!(
            (root(&half, eta).1 + root(&three_halves, eta).1) / fr(2) < *rcap && rcap < q && *q < fr(1)
        );
        assert!(fr(*budget) == fr(1) + green(q, 1));
        counts.add("fractional_slope_and_correction_constants", 1);
    }
    for denominator in [2i64, 4, 8, 16, 32] {
        for numerator in denominator / 2..denominator {
            let eta = Fraction::new(numerator, denominator);
            let eps = fr(1) - &eta;
            let rhi = (root(&half, &eta).1 + root(&three_halves, &eta).1) / fr(2);
            let q = fr(1) - &eps / fr(32);
            assert!(fr(1) - &rhi >= &eps / fr(16) && rhi < q);
            assert!(fr(1) + green(&q, 1) <= fr(8193) / eps.pow(2));
            counts.add("near_one_chord_and_budget_checks", 1);
        }
    }
}

type Endpoint = BTreeMap<(u32, BigUint, u32), u64>;

fn bounded_stop_identities(records: &[&Endpoint], h: u32, clock_sum: u64, counts: &mut Counter) {
    let population = 1u64 << h;
    for endpoint in records {
        let mut slope_sum = BigUint::zero();
        let mut correction_sum = BigUint::zero();
        let mut total = 0u64;
        for ((a, n, t), m) in endpoint.iter() {
            slope_sum += BigUint::from(*m) * pow3(*a) * two_pow(h - t);
            correction_sum += BigUint::from(*m) * n * two_pow(h - t);
            total += m;
        }
        assert!(total == population);
        assert!(slope_sum == BigUint::from(population) * BigUint::from(population));
        assert!(BigUint::from(4u32) * correction_sum == BigUint::from(clock_sum) * BigUint::from(population));
        counts.add("bounded_stopping_identity_pairs", 1);
    }
}

#[derive(Serialize)]
struct MomentRow {
    eta: [J; 2],
    endpoint: usize,
    completed_correction_moment_upper: [J; 2],
}

#[derive(Serialize)]
struct ActiveRow {
    gap: u32,
    offset: J,
    clock_cap: u32,
    population: u64,
    unfinished: u64,
    capped_mean_wait: [J; 2],
    selected_moments: Vec<MomentRow>,
}

fn active_block_checks(counts: &mut Counter) -> Vec<ActiveRow> {
    let mut rows = Vec::new();
    let cs = cases();
    for d in [1u32, 2, 3, 4, 8, 16, 31, 32] {
        let p3d = pow3(d);
        let v = u32::try_from((&p3d - 1u32).trailing_zeros().unwrap()).unwrap();
        assert!(v < 2 * d);
        let mut offsets: BTreeSet<BigInt> = BTreeSet::new();
        let big = BigInt::from(p3d.clone());
        for c in [BigInt::from(0), BigInt::from(1), BigInt::from(-1), BigInt::from(2), BigInt::from(-2)] {
            offsets.insert(c);
        }
        offsets.insert(BigInt::from(two_pow(v)));
        offsets.insert(-BigInt::from(two_pow(v)));
        offsets.insert(&big - 1);
        offsets.insert(1 - &big);
        for c in &offsets {
            for h in [4u32, 8, 12] {
                let population = 1u64 << h;
                let mut cap: [Endpoint; 2] = [BTreeMap::new(), BTreeMap::new()];
                let mut terminal: [BTreeMap<(u32, BigUint, u32, i64), u64>; 2] = [BTreeMap::new(), BTreeMap::new()];
                let mut signs: BTreeMap<(u32, i64), u64> = BTreeMap::new();
                let (mut clock_sum, mut unfinished) = (0u64, 0u64);
                let shift = (BigInt::one() + c.abs() / BigInt::from(population)) * BigInt::from(population);
                for residue in 0..population {
                    let x0 = &shift + BigInt::from(residue);
                    let y0 = &big * &x0 + c;
                    assert!(x0.is_positive() && y0.is_positive());
                    let (x0, y0) = (x0.to_biguint().unwrap(), y0.to_biguint().unwrap());
                    let (mut x, mut y, mut a, mut b) = (x0.clone(), y0.clone(), 0u32, 0u32);
                    let mut completed = false;
                    let mut t = 0u32;
                    for tt in 1..=h {
                        t = tt;
                        let (px, py) = (x.bit(0), y.bit(0));
                        a += u32::from(px);
                        b += u32::from(py);
                        x = step(&x);
                        y = step(&y);
                        if px != py {
                            completed = true;
                            break;
                        }
                    }
                    let nx = (BigInt::from(x.clone()) << t) - BigInt::from(pow3(a) * &x0);
                    let ny = (BigInt::from(y.clone()) << t) - BigInt::from(pow3(b) * &y0);
                    assert!(!nx.is_negative() && !ny.is_negative());
                    let (nx, ny) = (nx.to_biguint().unwrap(), ny.to_biguint().unwrap());
                    *cap[0].entry((a, nx.clone(), t)).or_insert(0) += 1;
                    *cap[1].entry((b, ny.clone(), t)).or_insert(0) += 1;
                    clock_sum += u64::from(t);
                    if completed {
                        let new_gap = i64::from(d) + i64::from(b) - i64::from(a);
                        assert!(new_gap == i64::from(d) - 1 || new_gap == i64::from(d) + 1);
                        *signs.entry((t, new_gap)).or_insert(0) += 1;
                        *terminal[0].entry((a, nx, t, new_gap)).or_insert(0) += 1;
                        *terminal[1].entry((b, ny, t, new_gap)).or_insert(0) += 1;
                    } else {
                        unfinished += 1;
                    }
                    counts.add("direct_active_block_paths", 1);
                }
                bounded_stop_identities(&[&cap[0], &cap[1]], h, clock_sum, counts);
                assert!(BigUint::from(clock_sum) <= BigUint::from(v + 2) * BigUint::from(population));
                assert!(BigUint::from(unfinished) <= BigUint::from(population).min(two_pow(v)));
                for t in 1..=h {
                    let lo = signs.get(&(t, i64::from(d) - 1)).copied().unwrap_or(0);
                    let hi = signs.get(&(t, i64::from(d) + 1)).copied().unwrap_or(0);
                    assert!(lo == hi);
                    counts.add("active_time_sign_balance_checks", 1);
                }
                let mut moment_rows = Vec::new();
                let pop_f = fr(i64::try_from(population).unwrap());
                for (eta, rcap, q, _budget) in &cs {
                    for (endpoint, outcomes) in terminal.iter().enumerate() {
                        let mut slope_hi = fr(0);
                        let mut correction_hi = fr(0);
                        for ((a, n, t, _dp), m) in outcomes.iter() {
                            let mf = fr(i64::try_from(*m).unwrap());
                            slope_hi = slope_hi + &mf * root(&Fraction::new(pow3(*a), two_pow(*t)), eta).1;
                            correction_hi = correction_hi + &mf * root(&Fraction::new(n.clone(), two_pow(*t)), eta).1;
                        }
                        let slope_hi = slope_hi / &pop_f;
                        let correction_hi = correction_hi / &pop_f;
                        assert!(slope_hi <= *rcap);
                        assert!(correction_hi <= fr(i64::from(d) + 3));
                        for bb in [0u32, 1, 16] {
                            let mut lhs = fr(0);
                            for ((a, n, t, dp), m) in outcomes.iter() {
                                let num = pow3(*a) * BigUint::from(bb) + n;
                                let r = root(&Fraction::new(num, two_pow(*t)), eta).1;
                                lhs = lhs
                                    + fr(i64::try_from(*m).unwrap()) * (q.pow(*dp) * r + green(q, *dp));
                            }
                            let lhs = lhs / &pop_f;
                            let rhs = q.pow(i64::from(d)) * root(&Fraction::from(i64::from(bb)), eta).0
                                + green(q, i64::from(d));
                            assert!(lhs <= rhs);
                            counts.add("partial_terminal_potential_bounds", 1);
                        }
                        counts.add("partial_active_slope_and_correction_bounds", 1);
                        if h == 12 && c.is_zero() {
                            moment_rows.push(MomentRow {
                                eta: rational(eta),
                                endpoint,
                                completed_correction_moment_upper: rational(&correction_hi),
                            });
                        }
                    }
                }
                rows.push(ActiveRow {
                    gap: d,
                    offset: J(c.clone()),
                    clock_cap: h,
                    population,
                    unfinished,
                    capped_mean_wait: rational(&Fraction::new(
                        i64::try_from(clock_sum).unwrap(),
                        i64::try_from(population).unwrap(),
                    )),
                    selected_moments: moment_rows,
                });
            }
        }
        println!("Exact active-block law passed at gap {d}");
    }
    rows
}

#[derive(Serialize)]
struct FreshRow {
    separation: u32,
    clock_cap: u32,
    population: u64,
    unfinished: u64,
    capped_mean_clock: [J; 2],
}

fn fresh_return_checks(counts: &mut Counter) -> Vec<FreshRow> {
    let mut rows = Vec::new();
    let cs = cases();
    for dd in [1u32, 2, 3, 5, 17, 32, 257, 1025] {
        for h in [8u32, 12] {
            let population = 1u64 << h;
            let mut cap: [Endpoint; 2] = [BTreeMap::new(), BTreeMap::new()];
            let mut terminal: [Endpoint; 2] = [BTreeMap::new(), BTreeMap::new()];
            let (mut clock_sum, mut unfinished) = (0u64, 0u64);
            for residue in 0..population {
                let x0 = BigUint::from(population + residue);
                let y0 = BigUint::from(population + residue + u64::from(dd));
                let (mut x, mut y, mut a, mut b) = (x0.clone(), y0.clone(), 0u32, 0u32);
                let mut completed = false;
                let mut t = 0u32;
                for tt in 1..=h {
                    t = tt;
                    a += u32::from(x.bit(0));
                    b += u32::from(y.bit(0));
                    x = step(&x);
                    y = step(&y);
                    if a == b {
                        completed = true;
                        break;
                    }
                }
                let nx = (BigInt::from(x.clone()) << t) - BigInt::from(pow3(a) * &x0);
                let ny = (BigInt::from(y.clone()) << t) - BigInt::from(pow3(b) * &y0);
                assert!(!nx.is_negative() && !ny.is_negative());
                let (nx, ny) = (nx.to_biguint().unwrap(), ny.to_biguint().unwrap());
                *cap[0].entry((a, nx.clone(), t)).or_insert(0) += 1;
                *cap[1].entry((b, ny.clone(), t)).or_insert(0) += 1;
                clock_sum += u64::from(t);
                if completed {
                    let diff = if x > y { &x - &y } else { &y - &x };
                    assert!((diff << t) <= pow3(a) * BigUint::from(dd) + &nx + &ny);
                    *terminal[0].entry((a, nx, t)).or_insert(0) += 1;
                    *terminal[1].entry((b, ny, t)).or_insert(0) += 1;
                } else {
                    unfinished += 1;
                }
                counts.add("direct_fresh_return_paths", 1);
            }
            bounded_stop_identities(&[&cap[0], &cap[1]], h, clock_sum, counts);
            let pop_f = fr(i64::try_from(population).unwrap());
            for (eta, rcap, _q, budget) in &cs {
                for outcomes in &terminal {
                    let mut correction_hi = fr(0);
                    let mut slope_hi = fr(0);
                    for ((a, n, t), m) in outcomes.iter() {
                        let mf = fr(i64::try_from(*m).unwrap());
                        correction_hi = correction_hi + &mf * root(&Fraction::new(n.clone(), two_pow(*t)), eta).1;
                        slope_hi = slope_hi + &mf * root(&Fraction::new(pow3(*a), two_pow(*t)), eta).1;
                    }
                    let correction_hi = correction_hi / &pop_f;
                    let slope_hi = slope_hi / &pop_f;
                    assert!(correction_hi <= fr(*budget) && slope_hi <= *rcap);
                    counts.add("partial_fresh_return_moment_bounds", 1);
                }
            }
            rows.push(FreshRow {
                separation: dd,
                clock_cap: h,
                population,
                unfinished,
                capped_mean_clock: rational(&Fraction::new(
                    i64::try_from(clock_sum).unwrap(),
                    i64::try_from(population).unwrap(),
                )),
            });
        }
    }
    rows
}

#[derive(Serialize)]
struct CumulativeMoment {
    eta: [J; 2],
    coefficient: &'static str,
    moment_sum_lower: [J; 2],
    moment_sum_upper: [J; 2],
}

#[derive(Serialize)]
struct Cumulative {
    clock_cap: u32,
    population: u64,
    return_prefix_mass: [J; 2],
    moments: Vec<CumulativeMoment>,
    scope: &'static str,
}

fn cumulative_return_checks(counts: &mut Counter) -> Cumulative {
    let h = 14u32;
    let population = 1u64 << h;
    let precision = return_affine_budget::precision();
    let cs = cases();
    let mut mass: Vec<u64> = vec![population];
    // moments[case][name][j] = [lower, upper]; name 0 is "C", 1 is "D".
    let mut moments: Vec<Vec<Vec<[BigInt; 2]>>> = (0..cs.len()).map(|_| vec![Vec::new(), Vec::new()]).collect();
    let start = BigInt::from(population) * &precision;
    for per_case in moments.iter_mut() {
        for m in per_case.iter_mut() {
            m.push([start.clone(), start.clone()]);
        }
    }
    for n in 0..population {
        let n_big = BigUint::from(n);
        let (mut x, mut y, mut a, mut b, mut j) = (n_big.clone(), BigUint::from(n + 1), 0u32, 0u32, 0usize);
        let (mut last_t, mut last_x, mut last_a, mut last_num) = (0u32, n_big.clone(), 0u32, BigInt::one());
        for t in 1..=h {
            a += u32::from(x.bit(0));
            b += u32::from(y.bit(0));
            x = step(&x);
            y = step(&y);
            if a != b {
                continue;
            }
            let num = BigInt::from(pow3(a)) + (BigInt::from(x.clone()) << t) - BigInt::from(pow3(a) * &n_big);
            let correction = (BigInt::from(x.clone()) << (t - last_t)) - BigInt::from(pow3(a - last_a) * &last_x);
            assert!(!correction.is_negative());
            assert!(num == BigInt::from(pow3(a - last_a)) * &last_num + (BigInt::one() << last_t) * &correction);
            counts.add("direct_cumulative_affine_compositions", 1);
            if x == y {
                break;
            }
            j += 1;
            last_t = t;
            last_x = x.clone();
            last_a = a;
            last_num = num.clone();
            if mass.len() <= j {
                mass.push(0);
            }
            mass[j] += 1;
            for (ci, (eta, _, _, _)) in cs.iter().enumerate() {
                let dxy = BigInt::from(y.clone()) - BigInt::from(x.clone());
                for (ni, (numerator, denominator)) in [(num.clone(), BigInt::one() << t), (dxy.abs(), BigInt::one())]
                    .into_iter()
                    .enumerate()
                {
                    let (lo, hi) = return_affine_budget::power_bounds(&numerator, &denominator, eta);
                    let m = &mut moments[ci][ni];
                    while m.len() <= j {
                        m.push([BigInt::zero(), BigInt::zero()]);
                    }
                    m[j][0] += lo;
                    m[j][1] += hi;
                    counts.add("finite_return_fractional_moments", 1);
                }
            }
        }
    }
    let mut rows = Vec::new();
    let max = mass.len() - 1;
    let mass_total: u64 = mass.iter().sum();
    for (ci, (eta, rcap, _q, budget)) in cs.iter().enumerate() {
        for (ni, (name, additive)) in [("C", *budget), ("D", 2 * *budget)].into_iter().enumerate() {
            let m = &mut moments[ci][ni];
            while m.len() < max + 2 {
                m.push([BigInt::zero(), BigInt::zero()]);
            }
            for j in 0..=max {
                let lhs = fbig(&m[j + 1][1]);
                let rhs = rcap * fbig(&m[j][0])
                    + fbig(&(BigInt::from(additive) * BigInt::from(mass[j]) * &precision));
                assert!(lhs <= rhs);
                counts.add("finite_killed_return_drift_checks", 1);
            }
            let total_lo: BigInt = m.iter().map(|v| v[0].clone()).sum();
            let total_hi: BigInt = m.iter().map(|v| v[1].clone()).sum();
            assert!(
                (fr(1) - rcap) * fbig(&total_hi)
                    <= fbig(&(BigInt::from(population) * &precision))
                        + fbig(&(BigInt::from(additive) * BigInt::from(mass_total) * &precision))
            );
            counts.add("finite_cumulative_moment_budget_checks", 1);
            let denom = BigInt::from(population) * &precision;
            rows.push(CumulativeMoment {
                eta: rational(eta),
                coefficient: name,
                moment_sum_lower: rational(&Fraction::new(total_lo, denom.clone())),
                moment_sum_upper: rational(&Fraction::new(total_hi, denom)),
            });
        }
    }
    Cumulative {
        clock_cap: h,
        population,
        return_prefix_mass: rational(&Fraction::new(
            i64::try_from(mass_total).unwrap(),
            i64::try_from(population).unwrap(),
        )),
        moments: rows,
        scope: "Nonfused returns through the physical cutoff, including index zero; no infinite moment is inferred from this finite census.",
    }
}

#[derive(Serialize)]
struct Unweighted {
    p: [J; 2],
    eta: [J; 2],
    dyadic_exponent: [J; 2],
}

#[derive(Serialize)]
struct Weighted {
    beta: [J; 2],
    gamma: [J; 2],
    p0: [J; 2],
    p: [J; 2],
}

#[derive(Serialize)]
struct Exponents {
    unweighted: Vec<Unweighted>,
    weighted: Vec<Weighted>,
}

fn exponent_checks(counts: &mut Counter) -> Exponents {
    let (mut examples, mut weighted) = (Vec::new(), Vec::new());
    let half = Fraction::new(1, 2);
    for denominator in 2..161i64 {
        for numerator in denominator + 1..(5 * denominator + 3) / 4 {
            let p = Fraction::new(numerator, denominator);
            if p >= Fraction::new(5, 4) {
                continue;
            }
            let alpha = &p - fr(1);
            let eta = ((&alpha / (fr(1) - fr(3) * &alpha)) + fr(1)) / fr(2);
            let exponent = fr(3) * &alpha / fr(2) - &half + &alpha / (fr(2) * &eta);
            assert!(fr(0) < alpha && alpha < &alpha / (fr(1) - fr(3) * &alpha));
            assert!(&alpha / (fr(1) - fr(3) * &alpha) < eta && eta < fr(1));
            assert!(exponent < fr(0) && (fr(17) * &alpha - fr(8)) / &p < fr(-1));
            assert!(&exponent - (fr(2) * &alpha - &half) == &alpha * (fr(1) - &eta) / (fr(2) * &eta));
            counts.add("exact_dyadic_and_atypical_exponent_checks", 1);
        }
    }
    for p in [Fraction::new(6, 5), Fraction::new(39, 32), Fraction::new(31, 25), Fraction::new(1249, 1000)] {
        let alpha = &p - fr(1);
        let eta = ((&alpha / (fr(1) - fr(3) * &alpha)) + fr(1)) / fr(2);
        let dyadic = fr(3) * &alpha / fr(2) - &half + &alpha / (fr(2) * &eta);
        examples.push(Unweighted { p: rational(&p), eta: rational(&eta), dyadic_exponent: rational(&dyadic) });
    }
    for beta in [fr(0), Fraction::new(1, 4), Fraction::new(1, 2), Fraction::new(3, 4), Fraction::new(15, 16)] {
        for denominator in [32i64, 128, 512] {
            let gamma = fr(1) - Fraction::new(1, denominator);
            let p0 = Fraction::new(5, 4) - Fraction::new(1, denominator);
            let theta = &beta / &gamma;
            let p = fr(1) / (&theta + (fr(1) - &theta) / &p0);
            assert!(fr(0) <= theta && theta < fr(1) && fr(1) < p && p < fr(5) / (fr(4) + &beta));
            weighted.push(Weighted { beta: rational(&beta), gamma: rational(&gamma), p0: rational(&p0), p: rational(&p) });
            counts.add("exact_weighted_exponent_checks", 1);
        }
    }
    Exponents { unweighted: examples, weighted }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-active-gap-')`.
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
    let path = env::temp_dir().join(format!("collatz-active-gap-{suffix}"));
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

fn sources() -> Vec<&'static str> {
    let mut all = AFFINE_SOURCES.to_vec();
    all.push(SOURCE);
    all
}

fn stem(source: &str) -> &str {
    Path::new(source).file_stem().unwrap().to_str().unwrap()
}

fn build_lean() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n").trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in sources() {
        let obj = directory.0.join(format!("{}.olean", stem(source)));
        let log = root_path(OUT_DIR).join(format!("{}.log", stem(source)));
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
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let roots = axiom_blocks(&text);
            assert!(roots.len() == THEOREMS.len());
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("ActiveGapPotential.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (name, axioms) in &roots {
                assert!(
                    axioms
                        .split(',')
                        .map(str::trim)
                        .filter(|a| !a.is_empty())
                        .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)),
                    "{name}"
                );
            }
        }
        // `round(seconds, 3)`.
        let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root_path(source)),
            command,
            returncode: 0,
            elapsed_seconds: PyFloat(elapsed),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{}.log", stem(source)),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay {
    active_blocks: Vec<ActiveRow>,
    fresh_returns: Vec<FreshRow>,
    cumulative_returns: Cumulative,
    exponent_examples: Exponents,
    counts: Counter,
    fractional_enclosure_denominator: J,
}

#[derive(Serialize)]
struct Verification {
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

fn main() {
    let out = root_path(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = OrderedMap::new();
    for prior in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root_path(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root_path(path)).as_str(), "{prior} {path}");
        }
        authenticated.insert(prior, hashes.len());
    }
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    green_checks(&mut counts);
    println!("Exact Green potential and fractional constants passed.");
    let active = active_block_checks(&mut counts);
    let returns = fresh_return_checks(&mut counts);
    let cumulative = cumulative_return_checks(&mut counts);
    let exponents = exponent_checks(&mut counts);
    let replay = Replay {
        active_blocks: active,
        fresh_returns: returns,
        cumulative_returns: cumulative,
        exponent_examples: exponents,
        counts: counts.clone(),
        fractional_enclosure_denominator: J(return_affine_budget::precision()),
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = sources().iter().map(|s| (*s).to_owned()).collect();
    files.push(SELF_PATH.to_owned());
    files.push("src/return_affine_budget.rs".to_owned());
    files.push("docs/ACTIVE-GAP-POTENTIAL.md".to_owned());
    files.extend(PRIOR.map(str::to_owned));
    files.push("results/active-gap-potential/replay.json".to_owned());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root_path(f)));
    }
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: authenticated,
        kernel_scope: [
            "Finite half-line Green curvature, zero boundary and cap.",
            "Two homogeneous geometric identities and nonnegative-remainder caps.",
            "Exact integer comparisons giving three strict fractional-slope bounds.",
        ],
        written_scope: [
            "Conditional active-block correction bound and nonnegative potential stopping argument.",
            "Returned corrections, cumulative coefficients, and separations have moments of every power below one.",
            "Occupation C and D tails are O((log u)^3/u); fresh correction tail is O((log u)^2/u).",
            "All-return K*_beta is in Lp for 0<=beta<1 and 1<=p<5/(4+beta).",
            "Weighted clock-truncation error is O_beta(H^(-(1-beta)/2)(log H)^(1+2*beta)).",
        ],
        finite_scope: counts,
        floating_scope: "None in verification decisions.",
        external_scope: "No new external theorem. Existing written active-wait, return-clock, occupation and fractional-fibre arguments are reused with authenticated records.",
        not_proved: [
            "Endpoint moments at eta=1 or endpoint Lp integrability; optimality of the range.",
            "A finite mean of the physical fusion clock, which has a known infinite mean under this law.",
            "Infinite-cutoff ordinary-integer trace sampling or complementary actual-gradient power bounds.",
            "The temporal criterion Q, bounded actual energy, exclusion of escape or additional cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("PASS: nine kernel roots and exact finite potential checks; infinite analysis remains written and Collatz unresolved.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn green_matches_the_definition_at_small_values() {
        let q = Fraction::new(1, 2);
        assert!(green(&q, 0) == fr(0));
        assert!(green(&q, 1) == (fr(8) - fr(6) * &q) / (fr(1) - &q).pow(2));
        assert_eq!(step(&BigUint::from(7u32)), BigUint::from(11u32));
        assert_eq!(step(&BigUint::from(8u32)), BigUint::from(4u32));
    }

    #[test]
    fn axiom_blocks_read_both_forms() {
        let text = "'A.b' depends on axioms: [propext]\n'A.c' does not depend on any axioms\n";
        assert_eq!(axiom_blocks(text), vec![("A.b".into(), "propext".into()), ("A.c".into(), String::new())]);
    }
}
