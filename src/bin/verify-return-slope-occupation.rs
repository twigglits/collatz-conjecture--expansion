//! Kernel arithmetic and exact finite support for slope occupation: exact rational walk and
//! budget checks, direct enumerations of conditioned holding blocks, zero-gap blocks, fresh return
//! clocks and all-return trees, after authenticating two prior records, with fresh Lean builds of
//! eight files. Finite trees never certify infinite stopping. It reproduces the output of the
//! Python script `verify_return_slope_occupation.py`.

#[path = "../return_slope_occupation.rs"]
mod return_slope_occupation;
#[path = "../return_slope_tilt.rs"]
mod return_slope_tilt;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use return_slope_occupation::{log_precision, log2_bounds, step, v2};
use return_slope_tilt::solve_walk;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/return-slope-occupation";
const SELF_PATH: &str = "src/bin/verify-return-slope-occupation.rs";
const TILT_PATH: &str = "src/return_slope_tilt.rs";
const SOURCE: &str = "lean/ReturnSlopeOccupation.lean";
const THEOREMS: [&str; 13] = [
    "numerator_cap", "common_step", "returned_right_bound",
    "returned_left_bound", "returned_separation_cap",
    "logarithmic_step_polynomial", "logarithmic_constants",
    "tilted_tail_shift", "inward_green_source", "tilted_clock_budget",
    "macro_drift_budget", "macro_mass_budget", "occupation_constants",
];
const PRIOR: [&str; 2] = [
    "results/return-slope-tilt/verification.json",
    "results/return-occupation-density/verification.json",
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

/// `base**e` as a big integer.
fn pow(base: u64, e: u64) -> BigInt {
    num_traits::pow(BigInt::from(base), usize::try_from(e).unwrap())
}

/// `1 << e` as a big integer.
fn pow2(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).unwrap()
}

/// `step(n)` on machine integers; all values in the enumerations are small and positive.
fn step_i(n: i128) -> i128 {
    i128::try_from(step(&BigInt::from(n))).expect("fits")
}

/// `v2(n)` on machine integers.
fn v2_i(n: i128) -> u64 {
    v2(&BigInt::from(n))
}

fn p3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

fn sh(e: i128) -> i128 {
    1i128.checked_shl(u32::try_from(e).unwrap()).expect("no overflow")
}

fn big(n: i128) -> BigInt {
    BigInt::from(n)
}

fn green_and_constants(counts: &mut Counter) {
    for k_big in 2u64..=64 {
        let mut source = vec![fi(1)];
        source.extend(vec![fi(0); usize::try_from(k_big - 2).unwrap()]);
        let green = solve_walk(usize::try_from(k_big).unwrap(), &fr(3, 4), &fi(0), &fi(0), &source);
        for k in 1..k_big {
            let g = &green[usize::try_from(k).unwrap()];
            assert!(*g == fr(4 * (pow(3, k_big - k) - 1), pow(3, k_big) - 1));
            assert!(*g <= fr(4, pow(3, k)));
            counts.add("finite_inward_green_values", 1);
        }
    }
    for k in 1u64..=128 {
        assert!(fr(3, 4) * fr(1, pow(3, k + 1)) / fr(1, pow(3, k)) == fr(1, 4));
        assert!(fr(1, 4) * fr(1, pow(3, k - 1)) / fr(1, pow(3, k)) == fr(3, 4));
        counts.add("exact_return_conditioned_transition_pairs", 1);
    }
    let mut partial = fi(1);
    for k in 1u64..=512 {
        partial += fr(4 * (6 * k + 4), pow(3, k));
        assert!(partial <= fi(27));
        counts.add("finite_tilted_clock_budgets", 1);
    }
    for v in 0u64..=32 {
        for h in 0u64..=32 {
            assert!(pow2(v) * pow(3, 3 * v + h) <= pow(4, 3 * v) * pow(3, h));
            counts.add("tilted_holding_shift_comparisons", 1);
        }
    }
    for d in 0u64..=1024 {
        let d = BigInt::from(d);
        let lhs = num_traits::pow(&d * 3 + 2, 3) * (&d + 2) + &d * &d * 18 + &d * 28 + 11;
        assert!(lhs == num_traits::pow(&d + 1, 4) * 27);
        counts.add("logarithmic_drift_polynomial_values", 1);
    }
    assert!(pow(3, 5) < pow2(8));
    for initial in [fi(1), fr(3, 2), fi(5), fr(101, 7)] {
        let (mut q, mut ell, mut sq, mut sl) = (fi(1), initial.clone(), fi(0), fi(0));
        for _ in 0..129 {
            assert!(&sq + fi(2) * &q == fi(2));
            assert!(fi(4) * &sl + fi(10) * &ell == fi(10) * &initial + fi(81) * &sq);
            assert!(sl <= fr(5, 2) * &initial + fr(81, 2));
            assert!(&sl + &sq / fi(2) <= fr(5, 2) * &initial + fr(83, 2));
            assert!(&sl + fi(27) * &sq / fi(2) <= fr(5, 2) * &initial + fr(135, 2));
            counts.add("finite_macro_drift_and_cost_budgets", 1);
            let (next_sq, next_sl) = (&sq + &q, &sl + &ell);
            let (next_q, next_ell) = (&q / fi(2), fr(3, 5) * &ell + fr(81, 10) * &q);
            (sq, sl, q, ell) = (next_sq, next_sl, next_q, next_ell);
        }
    }
}

fn conditioned_holds(counts: &mut Counter) {
    for k in [1i128, 2, 3, 4, 7, 8, 15, 16] {
        let v = v2(&(pow(3, u64::try_from(k).unwrap()) - 1));
        for c in [-9i128, -1, 0, 1, 2, 17] {
            for h_cap in [4i128, 8, 12] {
                let population = sh(h_cap);
                let (mut mass, mut clock_mass) = (0i128, 0i128);
                let mut directions: HashMap<(i128, i128), i128> = HashMap::new();
                for r in 0..population {
                    let x0 = 16 * population + r;
                    let y0 = p3(k) * x0 + c;
                    let (mut x, mut y, mut a, mut b, mut active) = (x0, y0, 0i128, 0i128, false);
                    let mut t = 0i128;
                    for tt in 1..=h_cap {
                        t = tt;
                        let (px, py) = (x & 1, y & 1);
                        a += px;
                        b += py;
                        x = step_i(x);
                        y = step_i(y);
                        if px != py {
                            active = true;
                            break;
                        }
                    }
                    let gap = k + b - a;
                    assert!(gap >= 0);
                    let slow_weight = fr(p3(a), sh(t));
                    let fast_weight = fr(p3(b), sh(t)) * fr(p3(k), p3(gap));
                    assert!(slow_weight == fast_weight);
                    let weight = p3(a) * sh(h_cap - t);
                    mass += weight;
                    clock_mass += t * weight;
                    if active {
                        *directions.entry((t, gap - k)).or_insert(0) += weight;
                    }
                    counts.add("direct_conditioned_holding_paths", 1);
                }
                assert!(mass == population * population);
                assert!(clock_mass <= i128::from(3 * v + 4) * population * population);
                let get = |key: (i128, i128)| directions.get(&key).copied().unwrap_or(0);
                for t in 1..=h_cap {
                    assert!(get((t, -1)) == 3 * get((t, 1)));
                    counts.add("conditioned_active_direction_ratios", 1);
                }
                counts.add("bounded_conditioned_wait_moments", 1);
            }
        }
        println!("Exact return-conditioned holding blocks passed at gap {k}");
    }
}

#[derive(Serialize)]
struct ZeroGap {
    #[serde(rename = "D")]
    d: i128,
    even_returns: u64,
    binary_population: i128,
    tilted_final_log_upper: String,
}

fn zero_gap_blocks(counts: &mut Counter) -> Vec<ZeroGap> {
    let mut examples = Vec::new();
    let mut separations: BTreeSet<i128> = (1..=128).collect();
    for v in 1..10 {
        separations.insert(3 * sh(v));
    }
    let precision = log_precision();
    for d in separations {
        let v = v2_i(d);
        let population = sh(i128::from(v));
        let (mut mass, mut lo_sum, mut hi_sum) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
        for r in 0..population {
            let (x0, y0) = (population + r, population + r + d);
            let (mut x, mut y, mut a) = (x0, y0, 0i128);
            for j in 0..i128::from(v) {
                let (px, py) = (x & 1, y & 1);
                assert!(px == py);
                let previous = y - x;
                x = step_i(x);
                y = step_i(y);
                a += px;
                assert!(2 * (y - x) == p3(px) * previous);
                assert!(i128::from(v2_i(y - x)) == i128::from(v) - j - 1);
            }
            let odd_d = y - x;
            assert!(odd_d & 1 == 1);
            assert!(population * odd_d == d * p3(a));
            let w = big(p3(a));
            let (lo, hi) = log2_bounds(&big(odd_d + 1));
            mass += &w;
            lo_sum += &w * lo;
            hi_sum += &w * hi;
            counts.add("direct_zero_gap_paths", 1);
        }
        assert!(mass == pow(4, v));
        let (initial_lo, initial_hi) = log2_bounds(&big(d + 1));
        assert!(BigInt::from(v) * &precision <= initial_lo);
        if v != 0 {
            assert!(&hi_sum * 5 <= &initial_lo * 6 * &mass);
        } else {
            assert!(lo_sum == initial_lo && hi_sum == initial_hi);
        }
        counts.add("tilted_zero_gap_logarithmic_drift_checks", 1);
        if [1i128, 2, 16, 96, 1536].contains(&d) {
            examples.push(ZeroGap {
                d,
                even_returns: v,
                binary_population: population,
                tilted_final_log_upper: fr(hi_sum.clone(), &mass * &precision).to_string(),
            });
        }
    }
    examples
}

#[derive(Serialize)]
struct FreshRow {
    #[serde(rename = "D")]
    d: i128,
    #[serde(rename = "H")]
    h: i128,
    first_parity: usize,
    unresolved: u64,
    partial_mean_slope: String,
    partial_mean_slope_times_clock: String,
}

fn fresh_return_clocks(counts: &mut Counter) -> Vec<FreshRow> {
    let mut rows = Vec::new();
    for d in [1i128, 3, 5, 9, 31, 63] {
        for h_cap in [8i128, 12] {
            let population = sh(h_cap);
            let (mut mass, mut clock) = ([0i128; 2], [0i128; 2]);
            let mut unresolved = [0u64; 2];
            for r in 0..population {
                let (x0, y0) = (population + r, population + r + d);
                let (mut x, mut y, mut a, mut b, mut returned) = (x0, y0, 0i128, 0i128, false);
                let mut t = 0i128;
                for tt in 1..=h_cap {
                    t = tt;
                    a += x & 1;
                    b += y & 1;
                    x = step_i(x);
                    y = step_i(y);
                    let (nx, ny) = (sh(t) * x - p3(a) * x0, sh(t) * y - p3(b) * y0);
                    assert!(0 <= nx && nx <= p3(t) - sh(t));
                    assert!(0 <= ny && ny <= p3(t) - sh(t));
                    counts.add("direct_affine_correction_cap_pairs", 1);
                    if a == b {
                        returned = true;
                        break;
                    }
                }
                let parity = usize::try_from(r & 1).unwrap();
                if returned {
                    let w = p3(a) * sh(h_cap - t);
                    mass[parity] += w;
                    clock[parity] += t * w;
                    assert!(sh(t) * ((y - x).abs() + 1) <= p3(t) * (d + 1));
                    counts.add("fresh_equal_count_separation_caps", 1);
                } else {
                    unresolved[parity] += 1;
                }
                counts.add("direct_fresh_return_clock_paths", 1);
            }
            let denominator = population * population / 2;
            for first in 0..2usize {
                assert!(2 * mass[first] <= denominator);
                assert!(2 * clock[first] <= 27 * denominator);
                counts.add("partial_conditional_slope_clock_budgets", 1);
                rows.push(FreshRow {
                    d,
                    h: h_cap,
                    first_parity: first,
                    unresolved: unresolved[first],
                    partial_mean_slope: fr(big(mass[first]), big(denominator)).to_string(),
                    partial_mean_slope_times_clock: fr(big(clock[first]), big(denominator)).to_string(),
                });
            }
        }
    }
    rows
}

#[derive(Serialize)]
struct Witness {
    prefixes: [[i128; 4]; 2],
    positive_cross_inner_product: String,
}

#[derive(Serialize)]
struct TreeRow {
    #[serde(rename = "H")]
    h: i128,
    population: i128,
    unmerged_at_cap: u64,
    partial_slope_sum_including_fusion: String,
    partial_slope_age_sum_including_fusion: String,
    group_start_masses: Vec<String>,
    even_nonfused_columns: usize,
    diagonal_squared_mass: String,
    age_weighted_diagonal_squared_mass: String,
    full_truncated_density_squared_norm: String,
    cross_term_mass: String,
    overlap_witness: Witness,
}

fn all_return_trees(counts: &mut Counter) -> Vec<TreeRow> {
    let mut rows = Vec::new();
    let precision = log_precision();
    for h_cap in [8i128, 12, 16] {
        let population = sh(h_cap);
        let (mut mass, mut ages, mut even_mass, mut even_ages) = (0i128, 0i128, 0i128, 0i128);
        let mut groups: Vec<HashMap<(i128, i128, i128), i128>> = vec![HashMap::new()];
        let mut columns: HashMap<(i128, i128), (i128, i128, i128)> = HashMap::new();
        let mut unmerged = 0u64;
        for r in 0..population {
            let (mut x, mut y, mut a, mut b) = (population + r, population + r + 1, 0i128, 0i128);
            let (mut last_t, mut last_d, mut group) = (0i128, 1i128, 0usize);
            *groups[0].entry((0, 0, 1)).or_insert(0) += 1;
            let mut fused = false;
            for t in 1..=h_cap {
                a += x & 1;
                b += y & 1;
                x = step_i(x);
                y = step_i(y);
                if a != b {
                    continue;
                }
                let d = (y - x).abs();
                let h = t - last_t;
                let w = p3(a) * sh(h_cap - t);
                assert!(sh(h) * (d + 1) <= p3(h) * (last_d + 1));
                if last_d % 2 == 0 {
                    assert!(h == 1 && v2_i(d) == v2_i(last_d) - 1);
                }
                mass += w;
                ages += h * w;
                counts.add("completed_return_and_age_contributions", 1);
                if d == 0 {
                    fused = true;
                    break;
                }
                if r % 2 == 0 {
                    even_mass += w;
                    even_ages += h * w;
                    let key = (t, r % sh(t));
                    let value = (a, x % p3(a), h);
                    match columns.get(&key) {
                        Some(old) => assert!(*old == value),
                        None => {
                            columns.insert(key, value);
                        }
                    }
                }
                if last_d & 1 == 1 {
                    group += 1;
                    if groups.len() <= group {
                        groups.push(HashMap::new());
                    }
                    *groups[group].entry((t, a, d)).or_insert(0) += 1;
                }
                last_t = t;
                last_d = d;
            }
            unmerged += u64::from(!fused);
            counts.add("direct_all_return_paths", 1);
        }
        let scale = population * population;
        assert!(mass <= 44 * scale && ages <= 70 * scale);
        let (mut q, mut logs) = (Vec::new(), Vec::new());
        for group in &groups {
            let (mut qm, mut lo, mut hi) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
            for (&(t, a, d), &multiplicity) in group {
                let w = big(multiplicity * p3(a) * sh(h_cap - t));
                let (ll, lh) = log2_bounds(&big(d + 1));
                qm += &w;
                lo += &w * ll;
                hi += &w * lh;
            }
            q.push(qm);
            logs.push((lo, hi));
        }
        let scale_big = big(scale);
        assert!(q[0] == scale_big);
        assert!(logs[0] == (&scale_big * &precision, &scale_big * &precision));
        for j in 0..q.len() - 1 {
            assert!(&q[j + 1] * 2 <= q[j]);
            assert!(&logs[j + 1].1 * 10 <= &logs[j].0 * 6 + &q[j] * 81 * &precision);
            counts.add("capped_actual_group_drift_pairs", 1);
        }
        assert!(q.iter().sum::<BigInt>() <= &scale_big * 2);
        assert!(logs.iter().map(|l| &l.1).sum::<BigInt>() <= &scale_big * 43 * &precision);
        let mut diagonal = fi(0);
        let mut age_diagonal = fi(0);
        for (&(t, _), &(a, _, h)) in &columns {
            diagonal += fr(big(p3(a)), pow(4, u64::try_from(t).unwrap()));
            age_diagonal += fr(big(h * p3(a)), pow(4, u64::try_from(t).unwrap()));
        }
        assert!(diagonal == fr(big(even_mass), scale_big.clone()));
        assert!(age_diagonal == fr(big(even_ages), scale_big.clone()));
        counts.add("exact_even_column_diagonal_identity_pairs", 1);
        let mut heights: HashMap<(i128, i128), i128> = HashMap::new();
        for (&(t, _), &(a, x, _)) in &columns {
            *heights.entry((a, x)).or_insert(0) += p3(a) * sh(h_cap - t);
        }
        let mut energy = fi(0);
        for (&(a, x), &height) in &heights {
            let mut ancestors = 0i128;
            for b0 in 0..a {
                ancestors += heights.get(&(b0, x % p3(b0))).copied().unwrap_or(0);
            }
            energy += fr(big(height * height + 2 * height * ancestors), big(p3(a)) * &scale_big);
            counts.add("exact_ternary_cylinder_energy_terms", 1);
        }
        assert!(energy > diagonal);
        if h_cap == 8 {
            let depth = heights.keys().map(|&(a, _)| a).max().unwrap();
            let mut dense = BigInt::zero();
            for z in 0..p3(depth) {
                let s: i128 = heights.iter().filter(|&(&(a, x), _)| z % p3(a) == x).map(|(_, &v)| v).sum();
                dense += big(s) * big(s);
            }
            assert!(fr(dense, big(p3(depth)) * &scale_big) == energy);
            counts.add("independent_full_ternary_period_energy_checks", 1);
        }
        let mut witness = None;
        let mut seen: HashMap<(i128, i128), (i128, i128, i128, i128)> = HashMap::new();
        let mut sorted: Vec<_> = columns.iter().map(|(&k, &v)| (k, v)).collect();
        sorted.sort();
        for ((t, r), (a, x, _)) in sorted {
            for b0 in 0..=a {
                let key = (b0, x % p3(b0));
                if let Some(&(u, s, bb, yy)) = seen.get(&key) {
                    let cross = fr(big(p3(a)), big(sh(t))) * fr(big(p3(bb)), big(sh(u))) / fi(big(p3(a.max(bb))));
                    assert!(cross.is_positive() && x % p3(bb) == yy);
                    witness = Some(Witness {
                        prefixes: [[u, s, bb, yy], [t, r, a, x]],
                        positive_cross_inner_product: cross.to_string(),
                    });
                    break;
                }
            }
            if witness.is_some() {
                break;
            }
            seen.insert((a, x), (t, r, a, x));
        }
        let witness = witness.expect("an overlap witness");
        counts.add("actual_positive_column_overlap_witnesses", 1);
        rows.push(TreeRow {
            h: h_cap,
            population,
            unmerged_at_cap: unmerged,
            partial_slope_sum_including_fusion: fr(big(mass), scale_big.clone()).to_string(),
            partial_slope_age_sum_including_fusion: fr(big(ages), scale_big.clone()).to_string(),
            group_start_masses: q.iter().map(|v| fr(v.clone(), scale_big.clone()).to_string()).collect(),
            even_nonfused_columns: columns.len(),
            diagonal_squared_mass: diagonal.to_string(),
            age_weighted_diagonal_squared_mass: age_diagonal.to_string(),
            full_truncated_density_squared_norm: energy.to_string(),
            cross_term_mass: (&energy - &diagonal).to_string(),
            overlap_witness: witness,
        });
        println!("Exact all-return slope, age and grouping checks passed through clock {h_cap}");
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-slope-occupation-")`.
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
    let path = env::temp_dir().join(format!("collatz-slope-occupation-{suffix}"));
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

fn sources() -> Vec<&'static str> {
    let mut all = return_slope_tilt::SOURCES.to_vec();
    all.push(SOURCE);
    all
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in sources() {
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
        if source == SOURCE {
            let roots = axiom_roots(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnSlopeOccupation.{t}")).collect();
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
    logarithm_method: &'static str,
    selected_zero_gap_blocks: &'a [ZeroGap],
    fresh_clock_budgets: &'a [FreshRow],
    all_return_trees: &'a [TreeRow],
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
    kernel_scope: [&'static str; 3],
    finite_scope: Counter,
    floating_scope: &'static str,
    written_scope: [&'static str; 5],
    external_scope: &'static str,
    not_proved: [&'static str; 3],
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
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    green_and_constants(&mut counts);
    conditioned_holds(&mut counts);
    let zero = zero_gap_blocks(&mut counts);
    let fresh = fresh_return_clocks(&mut counts);
    let occupation = all_return_trees(&mut counts);
    let replay = Replay {
        counts: &counts,
        logarithm_precision: serde_json::Number::from(1u64 << 40),
        logarithm_method: "32-term positive atanh series, explicit geometric remainder, then outward rounding; no floating decisions.",
        selected_zero_gap_blocks: &zero,
        fresh_clock_budgets: &fresh,
        all_return_trees: &occupation,
        infinite_scope: "None. Unfinished paths remain unfinished; all infinite expectations and stopping arguments are written.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources().into_iter().map(String::from).collect();
    files.extend(
        [
            SELF_PATH, TILT_PATH, "verify_return_affine_budget.py",
            "docs/RETURN-SLOPE-OCCUPATION.md", PRIOR[0], PRIOR[1],
            "results/return-slope-occupation/replay.json",
        ]
        .map(String::from),
    );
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
        kernel_scope: [
            "All-word affine correction cap, common-parity separation and equal-count separation growth.",
            "Logarithmic-drift polynomial and exact rational power comparisons.",
            "Tilted holding/Green arithmetic, finite grouped drift and constants 44 and 70.",
        ],
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        written_scope: [
            "Conditioning a tilted odd-separation excursion on return gives the inward 3/4 active walk and mean physical clock at most 27.",
            "The fresh odd-separation slope-weighted clock mean is at most 27/2, including either conditional initial parity.",
            "Grouping all consecutive even-separation returns yields a killed logarithmic drift.",
            "For initially adjacent sources, cumulative slopes over all count returns including fusion sum in expectation to at most 44; slope times each excursion length sums to at most 70.",
            "Even-source nonfused columns have total individual squared Haar norms at most 44, and excursion-age-weighted diagonal mass at most 70.",
        ],
        external_scope: "None. Previously written local slope-tilt and valuation arguments are reused.",
        not_proved: [
            "An improved unweighted return-count or physical fusion-clock bound.",
            "Control of cross terms between overlapping columns or an L2 bound on their sum.",
            "A uniform actual accumulated-gradient norm, infinite-cutoff integer sampling, criterion Q, escape or additional-cycle exclusion, or Collatz.",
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

    #[test]
    fn green_values_at_the_smallest_walk() {
        // For K=2 the only row value is F(4*(3-1), 9-1) = 1.
        let g = solve_walk(2, &fr(3, 4), &fi(0), &fi(0), &[fi(1)]);
        assert_eq!(g, [fi(0), fi(1), fi(0)]);
        assert_eq!(g[1], fr(4 * (pow(3, 1) - 1), pow(3, 2) - 1));
    }

    #[test]
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }
}
