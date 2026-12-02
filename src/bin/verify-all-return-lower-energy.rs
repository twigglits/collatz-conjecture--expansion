//! Exact finite support for the all-return lower-endpoint energy argument: rational replays of the
//! restart, age and mixed-drift series, common-parity blocks, positive-gap restarts, fresh returns
//! and complete all-return component decompositions, after authenticating three prior records,
//! with fresh Lean builds of sixteen files. Infinite probability, entropy and Haar statements stay
//! written proofs; unfinished paths of every finite tree are kept explicitly. It reproduces the
//! output of the Python script `verify_all_return_lower_energy.py`.

#[path = "../all_return_lower_energy.rs"]
mod all_return_lower_energy;
#[path = "../lower_return_energy.rs"]
mod lower_return_energy;
#[path = "../return_affine_budget.rs"]
mod return_affine_budget;
#[path = "../return_slope_occupation.rs"]
mod return_slope_occupation;

use all_return_lower_energy::SOURCES;
use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use lower_return_energy::power;
use num_bigint::BigInt;
use num_traits::Zero;
use return_slope_occupation::{log_precision, log2_bounds, step, v2};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/all-return-lower-energy";
const SELF_PATH: &str = "src/bin/verify-all-return-lower-energy.rs";
const MODULE_PATHS: [&str; 3] = [
    "src/lower_return_energy.rs",
    "src/return_affine_budget.rs",
    "src/return_slope_occupation.rs",
];
const THEOREMS: [&str; 13] = [
    "correction_age_snoc", "correction_age_bound", "fair_green_cap",
    "restart_cost_identity", "age_cost_identity", "correction_cost_caps",
    "entropy_and_clip_constants", "common_mass_identity",
    "common_occupation_identity", "grouped_mixed_drift", "mixed_drift_budget",
    "all_return_budget", "all_component_budget",
];
const PRIOR: [&str; 3] = [
    "results/lower-return-energy/verification.json",
    "results/return-ancestral-overlap/verification.json",
    "results/return-slope-tilt/verification.json",
];

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn big(n: i128) -> BigInt {
    BigInt::from(n)
}

/// `3**e` on machine integers.
fn p3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `2**e` on machine integers.
fn sh(e: i128) -> i128 {
    1i128.checked_shl(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `step(n)` on machine integers; all values in the enumerations are small and positive.
fn step_i(n: i128) -> i128 {
    i128::try_from(step(&BigInt::from(n))).expect("fits")
}

thread_local! {
    static THREE_QUARTERS: RefCell<HashMap<BigInt, (Fraction, Fraction)>> = RefCell::new(HashMap::new());
}

/// `three_quarters(D)`: `power(D, 3/4)`, cached.
fn three_quarters(d: &BigInt) -> (Fraction, Fraction) {
    if let Some(hit) = THREE_QUARTERS.with(|c| c.borrow().get(d).cloned()) {
        return hit;
    }
    let result = power(&fi(d.clone()), &fr(3, 4));
    THREE_QUARTERS.with(|c| c.borrow_mut().insert(d.clone(), result.clone()));
    result
}

fn lp() -> BigInt {
    log_precision()
}

fn arithmetic(counts: &mut Counter) {
    let (mut restart, mut age) = (BigInt::zero(), BigInt::zero());
    let (mut raw_restart, mut raw_age) = (fi(0), fi(0));
    let v = |k: i128| 6 * k * k + 20 * k;
    for h in 0u32..129 {
        let hh = i128::from(h);
        let pow3 = BigInt::from(3).pow(h);
        assert!(2 * &restart + big(3 * hh * hh + 11 * hh + 12) == 12 * &pow3);
        assert!(2 * &age + big(36 * hh.pow(3) + 306 * hh * hh + 848 * hh + 893) == 893 * &pow3);
        let r = fr(restart.clone(), &pow3 * 3);
        assert!(raw_restart == r && r <= fi(2));
        let a = fr(26 * &pow3 + &age, 6 * &pow3);
        assert!(&raw_age + fr(13, 3) == a && a <= fr(315, 4));
        counts.add("exact_restart_and_age_series_pairs", 1);
        let k = hh + 1;
        let pk = BigInt::from(3).pow(h + 1);
        restart = 3 * &restart + big(3 * k * k + 2 * k);
        age = 3 * &age + 3 * big((2 * k + 1) * v(k)) + big(v(k + 1));
        raw_restart += fr(big(k * k), pk.clone()) + fr(big(2 * k), &pk * 3);
        raw_age += fr(big((2 * k + 1) * v(k)), 2 * &pk) + fr(big(v(k + 1)), 2 * &pk * 3);
    }
    for k_big in 2i128..33 {
        for j in 1..k_big {
            let row: Vec<Fraction> =
                (0..=k_big).map(|k| fr(big(2 * j.min(k) * (k_big - j.max(k))), big(k_big))).collect();
            assert!(row[0].is_zero() && row[usize::try_from(k_big).unwrap()].is_zero());
            for k in 1..k_big {
                let ku = usize::try_from(k).unwrap();
                assert!(row[ku] == (&row[ku - 1] + &row[ku + 1]) / fi(2) + fi(i64::from(k == j)));
                assert!(row[ku] <= fi(big(2 * j.min(k))) && 2 * j.min(k) <= 2 * k);
                counts.add("finite_fair_green_row_values", 1);
            }
        }
    }
    let (mut m, mut p, mut z) = (fi(1), fi(1), fi(1));
    let (mut sm, mut sp, mut sz) = (fi(0), fi(0), fi(0));
    for _ in 0..129 {
        assert!(fi(4) * &sm + fi(10) * &m == fi(10) + fi(81) * &sp + fi(30300) * &sz);
        counts.add("finite_mixed_drift_telescoping_identities", 1);
        sm += &m;
        sp += &p;
        sz += &z;
        let (nm, np, nz) = (fr(3, 5) * &m + fr(81, 10) * &p + fi(3030) * &z, &p / fi(2), &z / fi(2));
        m = nm;
        p = np;
        z = nz;
    }
    assert!(fr(5, 4) + fi(4 * 107) < fi(430));
    assert!(fi(430) + fr(3, 5) * fr(315, 4) < fi(480));
    assert!(6369 * 20 < 4 * 179 * 179);
    assert!(2034 + 768 + 108 < 3000);
    let t = fr(5, 2) + fr(85, 4) * fi(4100) + fi(7584 * 257);
    assert!(t == fr(4072431, 2) && t < fi(2100000));
    let t = fr(85, 4) * fi(36000) + fi(7584 * 36864);
    assert!(t == fi(280341576) && t < fi(281000000));
}

fn common_blocks(counts: &mut Counter) {
    for v in 0u32..11 {
        for odd in [1i128, 3, 17] {
            let pop_i = sh(i128::from(v));
            let (d_i, pop) = (odd * pop_i, big(pop_i));
            let d = big(d_i);
            let llo = fr(log2_bounds(&(&d + 1)).0, lp());
            let zlo = three_quarters(&d).0;
            for p in [fi(1), fr(3, 2), fi(100)] {
                let (mut fin, mut occupation, mut mixed_hi, mut z_hi) = (fi(0), fi(0), fi(0), fi(0));
                for r in 0..pop_i {
                    let (mut x, mut y, mut c) = (big(pop_i + r), big(pop_i + r + d_i), p.clone());
                    for _ in 0..v {
                        let eps = x.magnitude().bit(0);
                        assert!(eps == y.magnitude().bit(0));
                        c = if eps { (fi(3) * &c + fi(1)) / fi(2) } else { &c / fi(2) };
                        x = step(&x);
                        y = step(&y);
                        occupation += &c;
                    }
                    assert!(v2(&(&y - &x)) == 0);
                    fin += &c;
                    mixed_hi += &c * fr(log2_bounds(&(&y - &x + 1)).1, lp());
                    z_hi += three_quarters(&(&y - &x)).1;
                    counts.add("actual_common_parity_paths_with_formal_minimum", 1);
                }
                let vv = i128::from(v);
                assert!(&fin / fi(pop.clone()) == &p + fr(big(vv), 4));
                assert!(&occupation / fi(pop.clone()) == fi(big(vv)) * &p + fr(big(vv * (vv + 1)), 8));
                assert!(&occupation / fi(pop.clone()) <= &p * &llo + fi(9) * &zlo);
                if v != 0 {
                    assert!(&mixed_hi / fi(pop.clone()) <= fr(6, 5) * &p * &llo + fr(2, 5) * &llo * &llo);
                    assert!(&z_hi / fi(pop.clone()) <= zlo);
                }
                counts.add("common_block_mean_occupation_and_mixed_bounds", 1);
            }
        }
    }
}

#[derive(Serialize)]
struct RestartRow {
    prefix_clock: i64,
    prefix_residue: i64,
    gap: i64,
    continuation_cap: i64,
    unfinished_at_cap: i64,
    partial_new_fast_correction: String,
    partial_remaining_slope_clock: String,
}

/// Test the new correction restart bound at actual nonzero-gap prefixes.
fn prefix_restarts(counts: &mut Counter) -> Vec<RestartRow> {
    // (t, r, k, fast, slow) with fast and slow as (x, a).
    let mut prefixes: Vec<(i128, i128, i128, (i128, i128), (i128, i128))> = Vec::new();
    for t in [1i128, 3, 5, 7] {
        let mut selected: HashMap<(i128, i128), i32> = HashMap::new();
        for r in 0..sh(t) {
            let (mut x, mut y, mut a, mut b) = (r, r + 1, 0i128, 0i128);
            let mut alive = true;
            for _ in 0..t {
                a += x & 1;
                b += y & 1;
                x = step_i(x);
                y = step_i(y);
                if a == b {
                    alive = false;
                    break;
                }
            }
            if !alive {
                continue;
            }
            let k = (a - b).abs();
            let key = (k, r & 1);
            if selected.get(&key).copied().unwrap_or(0) >= 2 {
                continue;
            }
            *selected.entry(key).or_insert(0) += 1;
            let (fast, slow) = if r & 1 == 1 { ((x, a), (y, b)) } else { ((y, b), (x, a)) };
            assert!(fast.1 - slow.1 == k);
            prefixes.push((t, r, k, fast, slow));
        }
    }
    let mut rows = Vec::new();
    let (h_cap, pop) = (10i128, sh(10));
    for (t, r, k, (xf, af), (xs, a_s)) in prefixes {
        let (mut correction, mut slope, mut slope_age, mut unfinished) = (0i128, 0i128, 0i128, 0i128);
        for q in pop..2 * pop {
            let (mut x, mut y) = (xf + p3(af) * q, xs + p3(a_s) * q);
            let (mut gap, mut a, mut n) = (k, 0i128, 0i128);
            let mut done = false;
            let mut h = 1i128;
            while h <= h_cap {
                let (ep, eq) = (x & 1, y & 1);
                gap += ep - eq;
                a += ep;
                n = p3(ep) * n + ep * sh(h - 1);
                x = step_i(x);
                y = step_i(y);
                if gap == 0 {
                    done = true;
                    break;
                }
                h += 1;
            }
            if done {
                correction += n * sh(h_cap - h);
                slope += p3(a) * sh(h_cap - h);
                slope_age += h * p3(a) * sh(h_cap - h);
            } else {
                unfinished += 1;
            }
            counts.add("actual_positive_gap_restart_paths", 1);
        }
        assert!(correction <= 2 * pop * pop);
        assert!(p3(k) * slope <= pop * pop);
        assert!(p3(k) * slope_age <= (6 * k * k + 20 * k) * pop * pop);
        counts.add("conditional_positive_gap_restart_budgets", 1);
        rows.push(RestartRow {
            prefix_clock: i64::try_from(t).unwrap(),
            prefix_residue: i64::try_from(r).unwrap(),
            gap: i64::try_from(k).unwrap(),
            continuation_cap: i64::try_from(h_cap).unwrap(),
            unfinished_at_cap: i64::try_from(unfinished).unwrap(),
            partial_new_fast_correction: fr(big(correction), big(pop * pop)).to_string(),
            partial_remaining_slope_clock: fr(big(slope_age), big(pop * pop)).to_string(),
        });
    }
    rows
}

#[derive(Serialize)]
struct FreshRow {
    #[serde(rename = "D")]
    d: i64,
    #[serde(rename = "H")]
    h: i64,
    lower_initial_parity: i64,
    unfinished_at_cap: i64,
    partial_fast_correction: String,
    partial_fast_age_cost: String,
    partial_fast_entropy_upper: String,
    partial_clipped_clock_cost: String,
}

/// The `Counter` of one lower initial parity in `fresh_returns`.
struct Cost {
    unfinished: i64,
    fast: BigInt,
    age: BigInt,
    entropy: BigInt,
    log_clock: BigInt,
    slope_clock_square: BigInt,
    clip_clock: BigInt,
    tail: [BigInt; 4],
    mixed: [Fraction; 3],
}

impl Cost {
    fn new() -> Cost {
        Cost {
            unfinished: 0,
            fast: BigInt::zero(),
            age: BigInt::zero(),
            entropy: BigInt::zero(),
            log_clock: BigInt::zero(),
            slope_clock_square: BigInt::zero(),
            clip_clock: BigInt::zero(),
            tail: [BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero()],
            mixed: [fi(0), fi(0), fi(0)],
        }
    }
}

fn fresh_returns(counts: &mut Counter) -> Vec<FreshRow> {
    let mut rows = Vec::new();
    let mut audited: HashSet<(i128, i128, i128)> = HashSet::new();
    let hs = [1i128, 2, 4, 8];
    let ps = [fi(1), fr(3, 2), fi(17)];
    for d in [1i128, 3, 9, 31] {
        let llo = fr(log2_bounds(&big(d + 1)).0, lp());
        let zlo = three_quarters(&big(d)).0;
        for h_cap in [8i128, 12, 16] {
            let (pop, scale) = (sh(h_cap), sh(2 * h_cap - 1));
            let mut costs = [Cost::new(), Cost::new()];
            let mut clips = [fi(0), fi(0)];
            for r in 0..pop {
                let (mut x, mut y) = (pop + r, pop + r + d);
                let (mut a, mut b, mut n0, mut n1, mut age0, mut age1) = (0i128, 0i128, 0i128, 0i128, 0i128, 0i128);
                let (mut word0, mut word1): (Vec<i128>, Vec<i128>) = (Vec::new(), Vec::new());
                let mut done = false;
                let mut t = 1i128;
                while t <= h_cap {
                    let (ep, eq) = (x & 1, y & 1);
                    word0.push(ep);
                    word1.push(eq);
                    let (na0, na1) = (p3(ep) * (age0 + n0), p3(eq) * (age1 + n1));
                    age0 = na0;
                    age1 = na1;
                    let (nn0, nn1) = (p3(ep) * n0 + ep * sh(t - 1), p3(eq) * n1 + eq * sh(t - 1));
                    n0 = nn0;
                    n1 = nn1;
                    a += ep;
                    b += eq;
                    x = step_i(x);
                    y = step_i(y);
                    if a == b {
                        done = true;
                        break;
                    }
                    t += 1;
                }
                let row = &mut costs[usize::try_from(r & 1).unwrap()];
                counts.add("direct_fresh_return_paths", 1);
                if !done {
                    row.unfinished += 1;
                    continue;
                }
                let (fast, slow) = if r & 1 == 1 { (n0, n1) } else { (n1, n0) };
                let fast_age = if r & 1 == 1 { age0 } else { age1 };
                let word = if r & 1 == 1 { &word0 } else { &word1 };
                let multiplier = sh(h_cap - t);
                let logfast_hi = (log2_bounds(&big(fast)).1 - big(t) * lp()).max(BigInt::zero());
                row.fast += big(fast * multiplier);
                row.age += big(fast_age * multiplier);
                row.entropy += big(fast * multiplier) * &logfast_hi;
                row.log_clock += big(fast * multiplier) * log2_bounds(&big(t)).1;
                row.slope_clock_square += big(p3(a) * t * t * multiplier);
                let clip = slow.min(p3(a) * d);
                row.clip_clock += big(clip * t * multiplier);
                clips[usize::try_from(r & 1).unwrap()] += fr(big(clip * clip * multiplier), big(p3(a)));
                for (i, h) in hs.iter().enumerate() {
                    if t > 2 * h {
                        row.tail[i] += big(fast * multiplier);
                    }
                }
                let dd = (y - x).abs();
                let logd_hi = log2_bounds(&big(dd + 1)).1;
                let correction = n0.min(p3(a) * d + n1);
                for (i, p) in ps.iter().enumerate() {
                    row.mixed[i] += (fi(big(p3(a))) * p + fi(big(correction))) * fi(big(multiplier)) * fi(logd_hi.clone());
                }
                let key = (d, t, r % sh(t));
                if audited.insert(key) {
                    let mut suffix = a;
                    let (mut ns, mut ages, mut log_sum_lo) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
                    for (j, &eps) in word.iter().enumerate() {
                        let j = i128::try_from(j).unwrap();
                        suffix -= eps;
                        if eps == 1 {
                            let wn = big(p3(suffix) * sh(j));
                            ns += &wn;
                            ages += &wn * big(t - j - 1);
                            log_sum_lo += &wn * (log2_bounds(&wn).0 - big(t) * lp()).max(BigInt::zero());
                        }
                    }
                    assert!(ns == big(fast) && ages == big(fast_age) && fast_age <= (t - 1) * fast);
                    assert!(big(fast) * &logfast_hi <= log_sum_lo + big(fast) * log2_bounds(&big(t)).0);
                    counts.add("independent_suffix_age_and_entropy_checks", 1);
                }
            }
            for (parity, row) in costs.iter().enumerate() {
                let scale_b = big(scale);
                assert!(fr(row.fast.clone(), scale_b.clone()) <= fr(5, 4));
                assert!(fr(row.age.clone(), scale_b.clone()) <= fr(315, 4));
                assert!(fr(row.entropy.clone(), &scale_b * lp()) <= fi(480));
                assert!(fr(row.log_clock.clone(), &scale_b * lp()) <= fi(430));
                assert!(fr(row.slope_clock_square.clone(), scale_b.clone()) <= fr(6369, 2));
                assert!(&clips[parity] / fi(scale_b.clone()) <= fi(10) * &zlo * &zlo);
                assert!(fr(row.clip_clock.clone(), scale_b.clone()) <= fi(179) * &zlo);
                for (i, &h) in hs.iter().enumerate() {
                    assert!(
                        fr(row.tail[i].clone(), scale_b.clone())
                            <= fr(315, 4 * h) + fi(28) / power(&fi(h), &fr(1, 2)).1
                    );
                    counts.add("conditional_partial_fast_clock_tail_bounds", 1);
                }
                for (i, p) in ps.iter().enumerate() {
                    assert!(
                        &row.mixed[i] / fi(&scale_b * lp())
                            <= p * &llo / fi(2) + fr(81, 10) * p + fi(3000) * &zlo
                    );
                    counts.add("conditional_partial_fresh_mixed_drift_bounds", 1);
                }
                counts.add("conditional_entropy_age_and_clipped_moment_budgets", 1);
                rows.push(FreshRow {
                    d: i64::try_from(d).unwrap(),
                    h: i64::try_from(h_cap).unwrap(),
                    lower_initial_parity: i64::try_from(parity).unwrap(),
                    unfinished_at_cap: row.unfinished,
                    partial_fast_correction: fr(row.fast.clone(), scale_b.clone()).to_string(),
                    partial_fast_age_cost: fr(row.age.clone(), scale_b.clone()).to_string(),
                    partial_fast_entropy_upper: fr(row.entropy.clone(), &scale_b * lp()).to_string(),
                    partial_clipped_clock_cost: fr(row.clip_clock.clone(), scale_b.clone()).to_string(),
                });
            }
            println!("Exact fresh entropy and mixed costs passed: {d} {h_cap}");
        }
    }
    rows
}

#[derive(Serialize)]
struct ComponentRow {
    #[serde(rename = "H")]
    h: i64,
    population: i64,
    unfinished_at_cap: i64,
    all_return_columns: usize,
    components: usize,
    common_parity_columns: usize,
    group_start_mixed_cost_upper: String,
    all_return_minimum_cost: String,
    grouped_minimum_cost: String,
    common_parity_minimum_cost: String,
    chosen_endpoint_augmented_cost: String,
    column_diagonal: String,
    sum_complete_component_squared_norms: String,
    within_component_cross_energy: String,
    nested_source_cross_energy: String,
    disjoint_source_cross_component_energy: String,
    full_truncated_squared_norm: String,
}

/// `(a, min(x, y) % 3**a, P, NN, rr+e, D, grouped)`.
#[derive(Clone, PartialEq)]
struct Column {
    a: i128,
    y: i128,
    p: i128,
    nn: i128,
    endpoint: i128,
    d: i128,
    grouped: bool,
}

fn all_components(counts: &mut Counter) -> Vec<ComponentRow> {
    let mut rows = Vec::new();
    for h_cap in [8i128, 12, 16] {
        let (pop, scale) = (sh(h_cap), 4i128.pow(u32::try_from(h_cap).unwrap()));
        let mut groups: Vec<HashMap<(i128, i128, i128), i128>> = vec![HashMap::new()];
        // Columns in order of first insertion, with an index by key.
        let mut columns: Vec<((i128, i128), Column)> = Vec::new();
        let mut index: HashMap<(i128, i128), usize> = HashMap::new();
        let mut unfinished = 0i128;
        for r in 0..pop {
            let x0 = pop + r;
            let (mut x, mut y) = (x0, x0 + 1);
            let (mut a, mut b, mut n0, mut n1, mut j) = (0i128, 0i128, 0i128, 0i128, 0usize);
            let mut last_d = 1i128;
            *groups[0].entry((0, 1, 1)).or_insert(0) += 1;
            let mut fused = false;
            for t in 1..=h_cap {
                let (ep, eq) = (x & 1, y & 1);
                let (nn0, nn1) = (p3(ep) * n0 + ep * sh(t - 1), p3(eq) * n1 + eq * sh(t - 1));
                n0 = nn0;
                n1 = nn1;
                a += ep;
                b += eq;
                x = step_i(x);
                y = step_i(y);
                if a != b {
                    continue;
                }
                let d = (y - x).abs();
                let p = (p3(a) + n0).min(2 * p3(a) + n1);
                assert!(sh(t) * x.min(y) + p3(a) == p3(a) * x0 + p);
                counts.add("actual_equal_count_formal_minimum_identities", 1);
                if d == 0 {
                    fused = true;
                    break;
                }
                let grouped = last_d & 1 == 1;
                if grouped {
                    j += 1;
                    if groups.len() <= j {
                        groups.push(HashMap::new());
                    }
                    *groups[j].entry((t, d, p)).or_insert(0) += 1;
                }
                if r % 2 == 0 {
                    let rr = r % sh(t);
                    let e = i128::from(y < x);
                    let nn = if e == 1 { n1 } else { n0 };
                    assert!(rr + e < sh(t) && p3(a) + nn <= p);
                    let data = Column { a, y: x.min(y).rem_euclid(p3(a)), p, nn, endpoint: rr + e, d, grouped };
                    let key = (t, rr);
                    match index.get(&key) {
                        Some(&i) => assert!(columns[i].1 == data),
                        None => {
                            index.insert(key, columns.len());
                            columns.push((key, data));
                        }
                    }
                    counts.add("even_source_all_return_path_visits", 1);
                }
                last_d = d;
            }
            unfinished += i128::from(!fused);
            counts.add("direct_all_return_paths", 1);
        }
        let scale_b = big(scale);
        let (mut ps, mut mslo, mut mshi, mut zslo) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for group in &groups {
            let (mut s_p, mut s_lo, mut s_hi) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
            let mut z = fi(0);
            for (&(t, d, p), &m) in group {
                let w = big(m * p * sh(h_cap - t));
                let (ll, lh) = log2_bounds(&big(d + 1));
                s_p += &w;
                s_lo += &w * ll;
                s_hi += &w * lh;
                z += fi(big(m)) * three_quarters(&big(d)).0;
            }
            ps.push(fr(s_p, scale_b.clone()));
            mslo.push(fr(s_lo, &scale_b * lp()));
            mshi.push(fr(s_hi, &scale_b * lp()));
            zslo.push(z / fi(big(pop)));
        }
        for j in 0..groups.len() - 1 {
            assert!(fi(10) * &mshi[j + 1] <= fi(6) * &mslo[j] + fi(81) * &ps[j] + fi(30300) * &zslo[j]);
            counts.add("capped_actual_group_mixed_drift_bounds", 1);
        }
        let mut components: HashMap<(i128, i128), Vec<(i128, i128, i128)>> = HashMap::new();
        let mut heights: HashMap<(i128, i128), i128> = HashMap::new();
        let (mut diagonal, mut coefficient, mut augmented, mut one_step_cost, mut grouped_cost) =
            (0i128, 0i128, 0i128, 0i128, 0i128);
        for &((t, _), ref c) in &columns {
            components.entry((t, c.a)).or_default().push((c.y, c.nn, c.endpoint));
            *heights.entry((c.a, c.y)).or_insert(0) += p3(c.a) * sh(h_cap - t);
            diagonal += p3(c.a) * 4i128.pow(u32::try_from(h_cap - t).unwrap());
            coefficient += c.p * 4i128.pow(u32::try_from(h_cap - t).unwrap());
            augmented += (p3(c.a) + c.nn) * 4i128.pow(u32::try_from(h_cap - t).unwrap());
            if c.grouped {
                grouped_cost += c.p * 4i128.pow(u32::try_from(h_cap - t).unwrap());
            } else {
                one_step_cost += c.p * 4i128.pow(u32::try_from(h_cap - t).unwrap());
            }
        }
        let mut energy = 0i128;
        for (&(t, a), items) in &components {
            let ends: BTreeSet<i128> = items.iter().map(|i| i.2).collect();
            assert!(ends.len() == items.len());
            let mut fibres: HashMap<i128, Vec<i128>> = HashMap::new();
            for &(y, nn, _) in items {
                fibres.entry(y).or_default().push(nn);
            }
            let mut piece = 0i128;
            for fibre in fibres.values() {
                let quotients: BTreeSet<i128> = fibre.iter().map(|nn| nn.div_euclid(p3(a))).collect();
                assert!(quotients.len() == fibre.len());
                let len = i128::try_from(fibre.len()).unwrap();
                assert!(p3(a) * len * len <= 2 * fibre.iter().map(|nn| p3(a) + nn).sum::<i128>());
                piece += p3(a) * len * len;
                counts.add("all_return_lower_fibre_injection_bounds", 1);
            }
            energy += piece * 4i128.pow(u32::try_from(h_cap - t).unwrap());
            counts.add("complete_all_return_component_energy_bounds", 1);
        }
        assert!(energy <= 2 * augmented && 2 * augmented <= 2 * coefficient);
        assert!(one_step_cost + grouped_cost == coefficient);
        let mut full = 0i128;
        for (&(a, y), &height) in &heights {
            let ancestors: i128 = (0..a).map(|k| heights.get(&(k, y.rem_euclid(p3(k)))).copied().unwrap_or(0)).sum();
            full += height.div_euclid(p3(a)) * (height + 2 * ancestors);
        }
        let mut nested = 0i128;
        for &((t, r), ref c) in &columns {
            for s in 1..t {
                if let Some(&i) = index.get(&(s, r.rem_euclid(sh(s)))) {
                    let anc = &columns[i].1;
                    assert!(anc.a <= c.a);
                    if (c.y - anc.y).rem_euclid(p3(anc.a)) == 0 {
                        nested += 2 * p3(anc.a) * sh(2 * h_cap - t - s);
                        counts.add("compatible_nested_lower_image_pairs", 1);
                    }
                }
            }
        }
        let remaining = full - energy - nested;
        assert!(diagonal <= energy && remaining >= 0);
        if h_cap <= 12 {
            let (mut direct, mut same, mut ancestor_sum, mut rest_sum) = (0i128, 0i128, 0i128, 0i128);
            let mut pairs = 0u64;
            for &((t, r), ref c1) in &columns {
                for &((s, u), ref c2) in &columns {
                    let m = c1.a.min(c2.a);
                    if (c1.y - c2.y).rem_euclid(p3(m)) != 0 {
                        continue;
                    }
                    let value = p3(m) * sh(2 * h_cap - t - s);
                    direct += value;
                    if (t, c1.a) == (s, c2.a) {
                        same += value;
                    } else if t != s && (r - u).rem_euclid(sh(t.min(s))) == 0 {
                        ancestor_sum += value;
                    } else {
                        rest_sum += value;
                    }
                    pairs += 1;
                }
            }
            if pairs > 0 {
                counts.add("independent_positive_all_return_pair_products", pairs);
            }
            assert!((direct, same, ancestor_sum, rest_sum) == (full, energy, nested, remaining));
            counts.add("independent_full_energy_three_way_decompositions", 1);
        }
        let mshi_sum: Fraction = mshi.iter().sum();
        rows.push(ComponentRow {
            h: i64::try_from(h_cap).unwrap(),
            population: i64::try_from(pop).unwrap(),
            unfinished_at_cap: i64::try_from(unfinished).unwrap(),
            all_return_columns: columns.len(),
            components: components.len(),
            common_parity_columns: columns.iter().filter(|(_, c)| !c.grouped).count(),
            group_start_mixed_cost_upper: mshi_sum.to_string(),
            all_return_minimum_cost: fr(big(coefficient), scale_b.clone()).to_string(),
            grouped_minimum_cost: fr(big(grouped_cost), scale_b.clone()).to_string(),
            common_parity_minimum_cost: fr(big(one_step_cost), scale_b.clone()).to_string(),
            chosen_endpoint_augmented_cost: fr(big(augmented), scale_b.clone()).to_string(),
            column_diagonal: fr(big(diagonal), scale_b.clone()).to_string(),
            sum_complete_component_squared_norms: fr(big(energy), scale_b.clone()).to_string(),
            within_component_cross_energy: fr(big(energy - diagonal), scale_b.clone()).to_string(),
            nested_source_cross_energy: fr(big(nested), scale_b.clone()).to_string(),
            disjoint_source_cross_component_energy: fr(big(remaining), scale_b.clone()).to_string(),
            full_truncated_squared_norm: fr(big(full), scale_b.clone()).to_string(),
        });
        println!("Exact all-return lower image decomposition passed through {h_cap}");
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-all-return-lower-")`.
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
    let path = env::temp_dir().join(format!("collatz-all-return-lower-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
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
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_roots(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("AllReturnLowerEnergy.{t}")).collect();
            assert!(roots.len() == THEOREMS.len());
            assert!(names == expected.iter().map(String::as_str).collect());
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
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
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    counts: &'a Counter,
    logarithm_precision: serde_json::Number,
    positive_gap_restart_checks: &'a [RestartRow],
    fresh_return_checks: &'a [FreshRow],
    all_return_component_checks: &'a [ComponentRow],
    infinite_scope: &'static str,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    floating_scope: &'static str,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 5],
    external_scope: &'static str,
    not_proved: [&'static str; 2],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: &'a Counter,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap();
        assert!(record["status"] == "passed", "{name}");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    arithmetic(&mut counts);
    common_blocks(&mut counts);
    let restarts = prefix_restarts(&mut counts);
    let fresh = fresh_returns(&mut counts);
    let components = all_components(&mut counts);
    let replay = Replay {
        counts: &counts,
        logarithm_precision: serde_json::Number::from(1u64 << 40),
        positive_gap_restart_checks: &restarts,
        fresh_return_checks: &fresh,
        all_return_component_checks: &components,
        infinite_scope: "None. Entropy, mixed moments and infinite component energy are written arguments.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(MODULE_PATHS.map(String::from));
    files.extend(["docs/ALL-RETURN-LOWER-ENERGY.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/all-return-lower-energy/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        kernel_scope: [
            "Actual correction-age recurrence and finite Green cap.",
            "All-depth correction/age geometric sums with explicit remainders.",
            "Exact common-block mean and occupation recurrences.",
            "Finite mixed-drift telescoping and energy constants.",
        ],
        written_scope: [
            "The initially odd correction has E[b_F log2_+ b_F] <= 480.",
            "A summable group-start mixed moment P log2(D+1).",
            "All nonfused lower formal endpoints, including common-parity returns, have total mean <= 2100000+281000000*C_star.",
            "The complete clock/count component squared norms sum to at most 4200000+562000000*C_star.",
            "Only disjoint-source cross-component terms remain in the lower-density L2 decomposition after reusing the nested-source budget.",
        ],
        external_scope: "None. Earlier local written stopping and occupation arguments are reused.",
        not_proved: [
            "A full L2 bound for the lower-image density or the original fixed-endpoint density.",
            "Ordinary-integer sampling at infinite cutoff, actual-gradient control, Q, escape or other-cycle exclusion, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("{}", json_text(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: &counts }).trim_end_matches('\n'));
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::One;

    #[test]
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }

    #[test]
    fn three_quarters_of_one_is_exact() {
        // Python: power(1, F(3, 4)) == (F(1), F(1)).
        assert_eq!(three_quarters(&BigInt::one()), (fi(1), fi(1)));
        assert_eq!(SOURCES.len(), 16);
    }
}
