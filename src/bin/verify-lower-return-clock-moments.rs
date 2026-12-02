//! Exact finite support for joint lower-coefficient/total-clock moments: rational replays of the
//! fast-clock geometric sums, the clocked-group telescoping, the exact binomial exceptional counts,
//! complete common-word blocks, group-start clocked moments of every finite return tree, and full
//! image power norms, after authenticating four prior records, with fresh Lean builds of seventeen
//! files. Probability limits, Holder and infinite Lp conclusions stay written proofs. It reproduces
//! the output of the Python script `verify_lower_return_clock_moments.py`.

#[path = "../all_return_lower_energy.rs"]
mod all_return_lower_energy;
#[path = "../lower_return_energy.rs"]
mod lower_return_energy;
#[path = "../return_affine_budget.rs"]
mod return_affine_budget;
#[path = "../return_slope_occupation.rs"]
mod return_slope_occupation;

use all_return_lower_energy::SOURCES as ALL_SOURCES;
use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use lower_return_energy::power;
use num_bigint::BigInt;
use num_traits::Zero;
use return_affine_budget::precision;
use return_slope_occupation::{ln2_hi, ln2_lo, log_precision, log2_bounds, step};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/lower-return-clock-moments";
const SELF_PATH: &str = "src/bin/verify-lower-return-clock-moments.rs";
const MODULE_PATHS: [&str; 4] = [
    "src/all_return_lower_energy.rs",
    "src/lower_return_energy.rs",
    "src/return_affine_budget.rs",
    "src/return_slope_occupation.rs",
];
const LEAN_SOURCE: &str = "lean/LowerReturnClockMoments.lean";
const THEOREMS: [&str; 7] = [
    "lower_augmented_le_first", "lower_augmented_lift", "selected_endpoint_count",
    "group_duration_budget", "clocked_minimum_budget", "power_window", "atypical_window",
];
const PRIOR: [&str; 4] = [
    "results/all-return-lower-energy/verification.json",
    "results/return-slope-tilt/verification.json",
    "results/return-occupation-density/verification.json",
    "results/return-affine-budget/verification.json",
];

/// `SOURCES = [*ALL_SOURCES, "lean/LowerReturnClockMoments.lean"]`.
fn sources() -> Vec<&'static str> {
    let mut all = ALL_SOURCES.to_vec();
    all.push(LEAN_SOURCE);
    all
}

fn qs() -> [Fraction; 3] {
    [fr(1, 4), fr(3, 8), fr(7, 16)]
}

fn ps() -> [Fraction; 3] {
    [fr(9, 8), fr(5, 4), fr(13, 10)]
}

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

fn lp() -> BigInt {
    log_precision()
}

thread_local! {
    static POWERS: RefCell<HashMap<(Fraction, Fraction), (Fraction, Fraction)>> = RefCell::new(HashMap::new());
}

/// `pw(x, exponent)`: `power(F(x), exponent)`, cached.
fn pw(x: &Fraction, exponent: &Fraction) -> (Fraction, Fraction) {
    let key = (x.clone(), exponent.clone());
    if let Some(hit) = POWERS.with(|c| c.borrow().get(&key).cloned()) {
        return hit;
    }
    let result = power(x, exponent);
    POWERS.with(|c| c.borrow_mut().insert(key, result.clone()));
    result
}

/// `pw` of an integer base.
fn pwi(x: i128, exponent: &Fraction) -> (Fraction, Fraction) {
    pw(&fi(big(x)), exponent)
}

/// `lg(D)[0]`: `log2_bounds(D+1)` lower bound over `LOG_PRECISION`.
fn lg_lo(d: &BigInt) -> Fraction {
    fr(log2_bounds(&(d + 1)).0, lp())
}

fn fq(q: &Fraction) -> Fraction {
    let ratio_hi = fi(1) / pwi(2, &(fr(1, 2) - q)).0;
    assert!(ratio_hi < fi(1));
    fr(5, 4) * pwi(2, q).1 + fi(107) * pwi(2, &(fi(2) * q)).1 / (fi(1) - ratio_hi)
}

fn arithmetic(counts: &mut Counter) {
    for d in 1i128..129 {
        for a in 0..=(d - 1) / 3 {
            let q = fr(big(d + 3 * a), big(4 * d));
            assert!(fr(big(3 * a), big(2 * d)) < q && q < fr(1, 2));
            assert!(18 * a < 7 * d);
            assert!(fr(big(7 * d - 18 * a), big(d + a)) > fr(big(d - 3 * a), big(2 * (d + a))));
            counts.add("rational_norm_and_tail_exponent_windows", 1);
        }
    }
    for q in qs() {
        let fqv = fq(&q);
        let ratio_hi = fi(1) / pwi(2, &(fr(1, 2) - &q)).0;
        let mut partial = fr(5, 4) * pwi(2, &q).1;
        for j in 1i64..129 {
            partial += fi(107) * pwi(2, &(fi(2) * &q)).1 * ratio_hi.pow(j - 1);
            assert!(partial <= fqv);
            counts.add("finite_fast_clock_geometric_sums", 1);
        }
        let one = || fi(1);
        let (mut r, mut l, mut t, mut m, mut p, mut z, mut qq) = (one(), one(), one(), one(), one(), one(), one());
        let mut sums: [Fraction; 7] = std::array::from_fn(|_| fi(0));
        for _ in 0..65 {
            let [sr, sl, st, sm, sp, sz, sq] = &sums;
            assert!(
                fi(4) * sr + fi(8) * &r
                    == fi(8) + fi(49) * sl + fi(10) * st + fi(4) * sm + fi(108) * sp + fi(4864) * sz + fi(8) * &fqv * sq
            );
            counts.add("clocked_group_finite_telescoping_checks", 1);
            let add = [&r, &l, &t, &m, &p, &z, &qq];
            sums = std::array::from_fn(|i| &sums[i] + add[i]);
            let nr = &r / fi(2) + fr(49, 8) * &l + fr(5, 4) * &t + &m / fi(2) + fr(27, 2) * &p + fi(608) * &z + &fqv * &qq;
            r = nr;
            for x in [&mut l, &mut t, &mut m, &mut p, &mut z, &mut qq] {
                *x = &*x / fi(2);
            }
        }
    }
    for t in 1i128..257 {
        let (loglo, loghi) = log2_bounds(&big(t + 2));
        let lb = fi(big(16 * t)) * fr(loglo, lp()) * ln2_lo();
        let ub = fi(big(16 * t)) * fr(loghi, lp()) * ln2_hi();
        let mut exceptional = BigInt::zero();
        let mut binomial = BigInt::from(1);
        for a in 0..=t {
            let diff2 = fi(big((2 * a - t) * (2 * a - t)));
            assert!(diff2 <= lb || diff2 > ub);
            if diff2 > ub {
                exceptional += &binomial;
            }
            binomial = binomial * big(t - a) / big(a + 1);
        }
        assert!(exceptional * BigInt::from(t + 2).pow(8) <= BigInt::from(2) * BigInt::from(2).pow(u32::try_from(t).unwrap()));
        counts.add("exact_binomial_exceptional_count_bounds", 1);
    }
}

fn common_power_blocks(counts: &mut Counter) {
    let (qs, thetas) = (qs(), [fr(1, 4), fr(3, 4)]);
    for p in [fi(1), fr(3, 2), fi(17)] {
        let mut words = vec![p.clone()];
        let mut moments: Vec<Vec<Fraction>> = vec![vec![fi(0)]; 2];
        for h in 1i128..9 {
            words = words.iter().flat_map(|x| [x / fi(2), (fi(3) * x + fi(1)) / fi(2)]).collect();
            let n = fi(big(i128::try_from(words.len()).unwrap()));
            assert!(words.iter().sum::<Fraction>() / &n == &p + fr(big(h), 4));
            for (i, theta) in thetas.iter().enumerate() {
                let total: Fraction = words.iter().map(|x| pw(x, theta).1).sum();
                moments[i].push(total / &n);
            }
            counts.add("complete_common_word_mean_checks", 1);
        }
        for v in 1i128..9 {
            let llo = lg_lo(&big(sh(v)));
            for (i, theta) in thetas.iter().enumerate() {
                for q in [&qs[0], &qs[2]] {
                    for s in [0i128, 8, 64] {
                        let lhs: Fraction = (1..=v)
                            .map(|h| &moments[i][usize::try_from(h).unwrap()] * pwi(1 + s + h, q).1)
                            .sum();
                        let rhs = &llo * pw(&p, theta).0 * pwi(1 + s, q).0
                            + pw(&p, theta).0 * pw(&llo, &(q + fi(1))).0
                            + pw(&llo, &(theta + fi(1))).0 * pwi(1 + s, q).0
                            + pw(&llo, &(q + theta + fi(1))).0;
                        assert!(lhs <= rhs);
                        counts.add("fractional_common_block_clock_bounds", 1);
                    }
                }
            }
        }
    }
}

/// `(a, min(x, y) % 3**a, Pnum, chosen_N, rr+e)` of one lower-image column.
#[derive(Clone, PartialEq)]
struct Column {
    a: i128,
    y: i128,
    pnum: i128,
    nn: i128,
    endpoint: i128,
}

type Key3 = (i128, i128, i128);
type Columns = HashMap<(i128, i128), Column>;

fn bump(map: &mut HashMap<Key3, i128>, key: Key3) {
    *map.entry(key).or_insert(0) += 1;
}

fn enumerate_returns(h_cap: i128, counts: &mut Counter) -> (Vec<HashMap<Key3, i128>>, Vec<HashMap<Key3, i128>>, Columns, i128) {
    let pop = sh(h_cap);
    let (mut starts, mut ends): (Vec<HashMap<Key3, i128>>, Vec<HashMap<Key3, i128>>) =
        (vec![HashMap::new()], vec![HashMap::new()]);
    let mut columns: Columns = HashMap::new();
    let mut unfinished = 0i128;
    for r in 0..pop {
        let x0 = pop + r;
        let (mut x, mut y, mut a, mut b, mut n0, mut n1) = (x0, x0 + 1, 0i128, 0i128, 0i128, 0i128);
        let (mut j, mut group_clock, mut last_d) = (0usize, 0i128, 1i128);
        bump(&mut starts[0], (0, 1, 1));
        let mut fused = false;
        for t in 1..=h_cap {
            let (ep, eq) = (x & 1, y & 1);
            let (nn0, nn1) = (p3(ep) * n0 + ep * sh(t - 1), p3(eq) * n1 + eq * sh(t - 1));
            n0 = nn0;
            n1 = nn1;
            x = step_i(x);
            y = step_i(y);
            a += ep;
            b += eq;
            if a != b {
                continue;
            }
            let d = (y - x).abs();
            let pnum = (p3(a) + n0).min(2 * p3(a) + n1);
            assert!(pnum <= p3(a) + n0);
            assert!(sh(t) * x.min(y) + p3(a) == p3(a) * x0 + pnum);
            counts.add("lower_first_coefficient_and_formal_identities", 1);
            let grouped = last_d & 1 == 1;
            if grouped {
                bump(&mut ends[j], (t, t - group_clock, pnum));
            }
            if d == 0 {
                assert!(grouped);
                fused = true;
                break;
            }
            if grouped {
                j += 1;
                group_clock = t;
                if starts.len() <= j {
                    starts.push(HashMap::new());
                    ends.push(HashMap::new());
                }
                bump(&mut starts[j], (t, d, pnum));
            }
            if r % 2 == 0 {
                let rr = r % sh(t);
                let e = i128::from(y < x);
                assert!(rr + e < sh(t));
                let chosen = if e == 1 { n1 } else { n0 };
                assert!(p3(a) + chosen <= pnum);
                let data = Column { a, y: x.min(y).rem_euclid(p3(a)), pnum, nn: chosen, endpoint: rr + e };
                match columns.get(&(t, rr)) {
                    Some(old) => assert!(*old == data),
                    None => {
                        columns.insert((t, rr), data);
                    }
                }
            }
            last_d = d;
        }
        unfinished += i128::from(!fused);
        counts.add("actual_pair_paths", 1);
    }
    (starts, ends, columns, unfinished)
}

#[derive(Default)]
struct Stat {
    probability: Option<Fraction>,
    p: Option<Fraction>,
    pl: Option<Fraction>,
    z: Option<Fraction>,
    rlo: Option<Fraction>,
    rhi: Option<Fraction>,
    clock: Option<Fraction>,
    clock_log: Option<Fraction>,
}

fn acc(slot: &mut Option<Fraction>, value: Fraction) {
    *slot = Some(slot.take().map_or(value.clone(), |old| old + value));
}

fn get(slot: &Option<Fraction>) -> Fraction {
    slot.clone().unwrap_or_else(|| fi(0))
}

#[derive(Serialize)]
#[allow(non_snake_case)]
struct GroupRow {
    q: String,
    group_start_clocked_P_upper: String,
    completed_group_duration_cost_upper: String,
}

fn group_moments(h_cap: i128, starts: &[HashMap<Key3, i128>], ends: &[HashMap<Key3, i128>], counts: &mut Counter) -> Vec<GroupRow> {
    let pop = sh(h_cap);
    let mut rows = Vec::new();
    for q in qs() {
        let mut stats = Vec::new();
        for group in starts {
            let mut row = Stat::default();
            for (&(s, d, pnum), &mass) in group {
                let probability = fr(big(mass), big(pop));
                let p = fr(big(pnum), big(sh(s)));
                let (slo, shi) = pwi(1 + s, &q);
                let llo = lg_lo(&big(d));
                acc(&mut row.probability, probability.clone());
                acc(&mut row.p, &probability * &p);
                acc(&mut row.pl, &probability * &p * &llo);
                acc(&mut row.z, &probability * pwi(d, &fr(3, 4)).0);
                acc(&mut row.rlo, &probability * &p * &slo);
                acc(&mut row.rhi, &probability * &p * shi);
                acc(&mut row.clock, &probability * &slo);
                acc(&mut row.clock_log, &probability * &slo * &llo);
            }
            stats.push(row);
        }
        let mut duration_sum = fi(0);
        for (j, end) in ends.iter().enumerate() {
            let duration: Fraction = end
                .iter()
                .map(|(&(t, g, pnum), &mass)| fr(big(mass * pnum), big(pop * sh(t))) * pwi(g, &q).1)
                .sum();
            let row = &stats[j];
            let budget = get(&row.pl) / fi(2) + fr(27, 2) * get(&row.p) + fi(608) * get(&row.z) + fq(&q) * get(&row.probability);
            assert!(duration <= budget);
            counts.add("actual_group_duration_power_budgets", 1);
            duration_sum += duration;
            if j + 1 < stats.len() {
                let rhs = get(&row.rlo) / fi(2) + fr(49, 8) * get(&row.clock_log) + fr(5, 4) * get(&row.clock) + budget;
                assert!(get(&stats[j + 1].rhi) <= rhs);
                counts.add("actual_total_clock_group_drift_bounds", 1);
            }
        }
        let rhi_sum: Fraction = stats.iter().map(|r| get(&r.rhi)).sum();
        rows.push(GroupRow {
            q: q.to_string(),
            group_start_clocked_P_upper: rhi_sum.to_string(),
            completed_group_duration_cost_upper: duration_sum.to_string(),
        });
    }
    rows
}

type Heights = HashMap<(i128, i128), Fraction>;

fn heights_from<'a>(columns: impl Iterator<Item = (&'a (i128, i128), &'a Column)>) -> Heights {
    let mut heights = Heights::new();
    for (&(t, _), c) in columns {
        let h = fr(big(p3(c.a)), big(sh(t)));
        let slot = heights.entry((c.a, c.y)).or_insert_with(|| fi(0));
        *slot += h;
    }
    heights
}

fn norm_bounds(heights: &Heights, p: &Fraction) -> (Fraction, Fraction) {
    let (mut lo, mut hi) = (fi(0), fi(0));
    for (&(a, y), height) in heights {
        let above: Fraction = (0..a).map(|b| heights.get(&(b, y.rem_euclid(p3(b)))).cloned().unwrap_or_else(|| fi(0))).sum();
        let (low, high) = pw(&(&above + height), p);
        let (oldlo, oldhi) = pw(&above, p);
        lo += (low - oldhi) / fi(big(p3(a)));
        hi += (high - oldlo) / fi(big(p3(a)));
    }
    (if lo > fi(0) { lo } else { fi(0) }, hi)
}

#[derive(Serialize)]
struct Weighted {
    lower: String,
    upper: String,
}

#[derive(Serialize)]
struct ImageRow {
    p: String,
    full_power_integral_lower: String,
    full_power_integral_upper: String,
    sum_component_power_integrals_upper: String,
    joint_clock_coefficient_moments: OrderedMap<Weighted>,
}

fn image_moments(h_cap: i128, columns: &Columns, counts: &mut Counter) -> Vec<ImageRow> {
    let mut components: HashMap<(i128, i128), Vec<(i128, i128, i128, i128)>> = HashMap::new();
    for (&(t, _), c) in columns {
        components.entry((t, c.a)).or_default().push((c.y, c.pnum, c.nn, c.endpoint));
    }
    let heights = heights_from(columns.iter());
    let mut rows = Vec::new();
    for p in ps() {
        let alpha = &p - fi(1);
        let mut component_sum_hi = fi(0);
        for (&(t, a), items) in &components {
            let endpoints: BTreeSet<i128> = items.iter().map(|v| v.3).collect();
            assert!(endpoints.len() == items.len());
            let mut fibres: HashMap<i128, i128> = HashMap::new();
            for v in items {
                *fibres.entry(v.0).or_insert(0) += 1;
            }
            let lhs: Fraction = fibres
                .values()
                .map(|&m| pw(&fr(big(m * p3(a)), big(sh(t))), &p).1 / fi(big(p3(a))))
                .sum();
            let rhs = &p * items.iter().map(|v| pw(&fr(big(v.1), big(sh(t))), &alpha).0 / fi(big(sh(t)))).sum::<Fraction>();
            assert!(lhs <= rhs);
            component_sum_hi += lhs;
            counts.add("entire_fractional_component_fibre_bounds", 1);
        }
        let (full_lo, full_hi) = norm_bounds(&heights, &p);
        if h_cap <= 12 && !heights.is_empty() {
            let top = heights.keys().map(|k| k.0).max().unwrap();
            let period = p3(top);
            let values: Vec<Fraction> = (0..period)
                .map(|n| (0..=top).map(|a| heights.get(&(a, n.rem_euclid(p3(a)))).cloned().unwrap_or_else(|| fi(0))).sum())
                .collect();
            let direct_lo = values.iter().map(|x| pw(x, &p).0).sum::<Fraction>() / fi(big(period));
            let direct_hi = values.iter().map(|x| pw(x, &p).1).sum::<Fraction>() / fi(big(period));
            assert!(direct_lo <= full_hi && full_lo <= direct_hi);
            counts.add("independent_full_period_power_norms", 1);
            if h_cap == 8 {
                for (b, m) in [(0i128, 1i128), (7, 17), (29, period / 2 + 1), (101, period + 3)] {
                    let actual_hi = (b..b + m)
                        .map(|n| pw(&values[usize::try_from(n % period).unwrap()], &p).1)
                        .sum::<Fraction>()
                        / fi(big(m));
                    assert!(actual_hi <= (fi(1) + fr(big(period), big(m))) * &full_lo);
                    counts.add("finite_integer_interval_power_comparisons", 1);
                }
            }
        }
        let mut weighted = OrderedMap::new();
        for q in qs() {
            let (mut cost_lo, mut cost_hi) = (fi(0), fi(0));
            for (&(t, _), c) in columns {
                let (plo, phi) = pw(&fr(big(c.pnum), big(sh(t))), &alpha);
                let (tlo, thi) = pwi(1 + t, &q);
                cost_lo += plo * tlo / fi(big(sh(t)));
                cost_hi += phi * thi / fi(big(sh(t)));
            }
            weighted.insert(&q.to_string(), Weighted { lower: cost_lo.to_string(), upper: cost_hi.to_string() });
            counts.add("finite_joint_clock_lower_coefficient_moments", 1);
        }
        for start in [1i128, 2, 4, 8] {
            let chosen: Vec<(&(i128, i128), &Column)> = columns.iter().filter(|(k, _)| start <= k.0 && k.0 < 2 * start).collect();
            if chosen.is_empty() {
                continue;
            }
            let g = chosen.iter().map(|(k, c)| (k.0, c.a)).collect::<BTreeSet<_>>().len();
            let block_hi = norm_bounds(&heights_from(chosen.iter().copied()), &p).1;
            let cost_lo: Fraction = chosen
                .iter()
                .map(|(k, c)| pw(&fr(big(c.pnum), big(sh(k.0))), &alpha).0 / fi(big(sh(k.0))))
                .sum();
            assert!(block_hi <= &p * pwi(i128::try_from(g).unwrap(), &alpha).0 * cost_lo);
            counts.add("full_dyadic_component_sum_power_bounds", 1);
        }
        rows.push(ImageRow {
            p: p.to_string(),
            full_power_integral_lower: full_lo.to_string(),
            full_power_integral_upper: full_hi.to_string(),
            sum_component_power_integrals_upper: component_sum_hi.to_string(),
            joint_clock_coefficient_moments: weighted,
        });
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-lower-clock-")`.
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
    let path = env::temp_dir().join(format!("collatz-lower-clock-{suffix}"));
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
    let all = sources();
    for source in &all {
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
        if *source == all[all.len() - 1] {
            let roots = axiom_roots(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("LowerReturnClockMoments.{t}")).collect();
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
struct FiniteTree {
    #[serde(rename = "H")]
    h: i64,
    population: i64,
    unfinished_at_cap: i64,
    lower_image_columns: usize,
    clocked_group_checks: Vec<GroupRow>,
    full_image_power_checks: Vec<ImageRow>,
}

#[derive(Serialize)]
struct Replay<'a> {
    counts: &'a Counter,
    power_precision: serde_json::Number,
    logarithm_precision: serde_json::Number,
    finite_trees: &'a [FiniteTree],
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
    written_scope: [&'static str; 4],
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

fn number(n: BigInt) -> serde_json::Number {
    n.to_string().parse().unwrap()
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
    common_power_blocks(&mut counts);
    let mut rows = Vec::new();
    for h_cap in [8i128, 12, 16] {
        let (starts, ends, columns, unfinished) = enumerate_returns(h_cap, &mut counts);
        let groups = group_moments(h_cap, &starts, &ends, &mut counts);
        let images = image_moments(h_cap, &columns, &mut counts);
        rows.push(FiniteTree {
            h: i64::try_from(h_cap).unwrap(),
            population: i64::try_from(sh(h_cap)).unwrap(),
            unfinished_at_cap: i64::try_from(unfinished).unwrap(),
            lower_image_columns: columns.len(),
            clocked_group_checks: groups,
            full_image_power_checks: images,
        });
        println!("Exact total-clock and full image powers passed through {h_cap}");
    }
    let replay = Replay {
        counts: &counts,
        power_precision: number(precision()),
        logarithm_precision: number(lp()),
        finite_trees: &rows,
        infinite_scope: "None. Joint moments and full Lp bounds remain written arguments.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources().iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(MODULE_PATHS.map(String::from));
    files.extend(["docs/LOWER-RETURN-CLOCK-MOMENTS.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/lower-return-clock-moments/replay.json".to_string());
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
            "Minimum coefficient domination and lift invariance.",
            "Selected endpoint odd-count identity.",
            "Group duration constants and finite total-clock drift telescoping.",
            "Rational exponent windows.",
        ],
        written_scope: [
            "The group-start first coefficient moment is integrable with every total-clock power below 1/2.",
            "All-return mixed moments P^theta (1+S)^q are finite for theta<1 and q<1/2.",
            "The lower-image density has full Haar Lp bounds for beta<1 and p<4/(3+beta).",
            "Unweighted Lp clock tails decay at every power delta<(4-3p)/(2p).",
        ],
        external_scope: "None. The proof reuses local written stopping, occupation and fibre results.",
        not_proved: [
            "The same improved norm for the original fixed-endpoint density.",
            "The boundary p=4/3, full L2, or all-return theta=1 with positive clock power.",
            "Infinite-cutoff integer sampling, actual-gradient control, Q, escape or other-cycle exclusion, or Collatz.",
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
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }

    #[test]
    fn sources_and_fast_constant() {
        assert_eq!(sources().len(), 17);
        assert!(fq(&fr(1, 4)) > fi(0));
    }
}
