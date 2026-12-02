//! Finite support for the written critical-clock Gaussian window: actual censored prefixes,
//! rational population identities and stopped cutoff trees are checked independently, and a
//! separate exact ideal-chain illustration (not an orbit census or an asymptotic normality
//! certificate) is computed. It reproduces the output of the Python script
//! `verify_critical_clock_window.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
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
const SELF_PATH: &str = "src/bin/verify-critical-clock-window.rs";
const OUT_DIR: &str = "results/critical-clock-window";
const SOURCES: [&str; 3] = [
    "lean/CensoredProgressionTransport.lean", "lean/CutoffDescent.lean",
    "lean/CriticalClockWindow.lean",
];
const THEOREMS: [&str; 15] = [
    "cell_bounds", "cell_increment", "scaled_cell", "even_cell_transport",
    "odd_cell_transport", "odd_cell_correction_bounds", "even_population_transport",
    "fair_residual_bound", "timed_upper_unroll", "timed_lower_unroll",
    "timed_cost_majorant", "remaining_clock_composition", "ideal_clock_balance",
    "stopped_sign_mean", "stopped_sign_second",
];
const PRIORS: [&str; 4] = [
    "results/cutoff-descent/verification.json",
    "results/marked-preimage-audit/verification.json",
    "results/clocked-progression-mixing/verification.json",
    "results/censored-deficit-clock/verification.json",
];

/// An integer of any size as a JSON number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// `ratio(value)`: `[numerator, denominator]`.
fn ratio(x: &Fraction) -> [J; 2] {
    [J(x.numerator().clone()), J(x.denominator().clone())]
}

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

fn fi(n: usize) -> Fraction {
    Fraction::from(i64::try_from(n).unwrap())
}

fn fr(n: usize, d: usize) -> Fraction {
    Fraction::new(BigInt::from(n), BigInt::from(d))
}

#[derive(Serialize)]
#[serde(untagged)]
enum FractionRecord {
    Small {
        fraction: [J; 2],
    },
    Large {
        sign: i32,
        numerator_denominator_bits: [u64; 2],
        numerator_sha256: String,
        denominator_sha256: String,
    },
}

fn fraction_record(value: &Fraction) -> FractionRecord {
    let (num, den) = (value.numerator().magnitude().clone(), value.denominator().magnitude().clone());
    let sizes = [num.bits(), den.bits()];
    if sizes[0].max(sizes[1]) <= 1024 {
        return FractionRecord::Small { fraction: ratio(value) };
    }
    let integer_hash = |n: &BigUint| hex(&Sha256::digest(n.to_bytes_be()));
    FractionRecord::Large {
        sign: if value.is_positive() { 1 } else if value.is_negative() { -1 } else { 0 },
        numerator_denominator_bits: sizes,
        numerator_sha256: integer_hash(&num),
        denominator_sha256: integer_hash(&den),
    }
}

fn lower(n: usize) -> usize {
    n / 2
}

fn upper(n: usize) -> usize {
    3 * ((n - 1) / 2) + 2
}

const CELL: usize = 0;
const DEFICIT: usize = 1;

/// The mean, residual and error functions of the actual prefixes, with Python's `@cache`.
struct Window {
    maximum: usize,
    horizon: usize,
    extent: usize,
    harmonic: Vec<Fraction>,
    means: [Vec<Vec<Fraction>>; 2],
    progressions: [Vec<Vec<Fraction>>; 2],
    residuals: RefCell<HashMap<(usize, usize, usize), Fraction>>,
    errors: RefCell<HashMap<(usize, usize, usize), Fraction>>,
    commons: RefCell<HashMap<usize, Fraction>>,
}

impl Window {
    fn mean(&self, kind: usize, t: usize, n: usize) -> Fraction {
        assert!(t <= self.horizon && 1 <= n && n <= self.maximum);
        self.means[kind][t][n].clone()
    }

    fn residual(&self, kind: usize, t: usize, n: usize) -> Fraction {
        if let Some(v) = self.residuals.borrow().get(&(kind, t, n)) {
            return v.clone();
        }
        let value = self.mean(kind, t, n)
            - (self.mean(kind, t.saturating_sub(1), lower(n)) + self.mean(kind, t.saturating_sub(2), upper(n)))
                / fi(2);
        self.residuals.borrow_mut().insert((kind, t, n), value.clone());
        value
    }

    fn error(&self, kind: usize, t: usize, n: usize) -> Fraction {
        if let Some(v) = self.errors.borrow().get(&(kind, t, n)) {
            return v.clone();
        }
        let ell = (n - 1) / 2;
        assert!(1 <= ell && ell <= self.extent);
        let value = if t == 0 || (kind == DEFICIT && t == 1) {
            Fraction::zero()
        } else if t == 1 {
            &self.harmonic[ell] / fi(6 * n)
        } else {
            let delta = &self.progressions[kind][t - 2][ell] / fi(ell) - self.mean(kind, t - 2, upper(n));
            let cap = if kind == CELL { 1 } else { t };
            delta.abs() / fi(2) + fi(cap) * (&self.harmonic[ell] / fi(6 * n) + fr(1, n))
        };
        self.errors.borrow_mut().insert((kind, t, n), value.clone());
        value
    }

    /// A finite observed majorant, NOT the analytic g_R or a fitted constant.
    fn common_error(&self, n: usize) -> Fraction {
        if let Some(v) = self.commons.borrow().get(&n) {
            return v.clone();
        }
        let mut best: Option<Fraction> = None;
        for t in 0..25 {
            let a = self.error(CELL, t, n);
            let b = self.error(DEFICIT, t, n) / fi(t.max(1));
            let m = a.max(b);
            best = Some(match best {
                Some(x) => x.max(m),
                None => m,
            });
        }
        let value = best.unwrap();
        self.commons.borrow_mut().insert(n, value.clone());
        value
    }
}

#[derive(Serialize)]
struct PrefixRecord {
    maximum_source: usize,
    ordinary_horizon: usize,
    population_cutoffs: Vec<usize>,
    tested_population_clocks: [usize; 2],
    alive_at_horizon: usize,
    future_arrivals_used: bool,
    scope: &'static str,
}

fn actual_prefixes(counts: &mut Counter) -> (PrefixRecord, Window) {
    let (maximum, horizon) = (1024usize, 26usize);
    let zero = Fraction::zero();
    let table = |_: ()| vec![vec![zero.clone(); maximum + 1]; horizon + 1];
    let mut cells = table(());
    let mut deficits = table(());
    let mut live = vec![vec![0usize; maximum + 1]; horizon + 1];
    let mut live_time = vec![vec![0usize; maximum + 1]; horizon + 1];
    for source in 1..=maximum {
        let (mut state, mut weight, mut accumulated, mut spent, mut arrived) =
            (u64::try_from(source).unwrap(), Fraction::one(), Fraction::zero(), 0usize, false);
        for t in 0..=horizon {
            arrived = arrived || state == 1;
            live[t][source] = usize::from(!arrived);
            live_time[t][source] = spent;
            cells[t][source] = if !arrived { Fraction::one() - &weight } else { Fraction::zero() };
            deficits[t][source] = accumulated.clone();
            assert!(Fraction::zero() <= cells[t][source] && cells[t][source] <= fi(live[t][source]));
            assert!(Fraction::zero() <= accumulated && accumulated <= fi(spent) && spent <= t);
            if t == horizon {
                break;
            }
            accumulated += &cells[t][source];
            spent += usize::from(!arrived);
            if state & 1 == 1 {
                let top = state.checked_mul(3).expect("no overflow");
                weight *= Fraction::new(BigInt::from(top), BigInt::from(top + 1));
                state = top + 1;
            } else {
                state /= 2;
            }
            counts.add("direct_ordinary_steps", 1);
        }
        counts.add("direct_source_prefixes", 1);
    }

    for t in 0..25 {
        for n in 1..=maximum {
            assert!(&deficits[t + 1][n] - &deficits[t][n] == cells[t][n]);
            counts.add("cell_deficit_increment_checks", 1);
        }
        for n in 1..=256 {
            let q = 3 * n + 2;
            let r = fr(2 * q - 1, 2 * q);
            assert!(cells[t + 1][2 * n] == cells[t][n]);
            assert!(
                cells[t + 2][2 * n + 1] == &r * &cells[t][q] + (Fraction::one() - &r) * fi(live[t][q])
            );
            let diff = &cells[t + 2][2 * n + 1] - &cells[t][q];
            assert!(Fraction::zero() <= diff && diff <= fr(1, 2 * q));
            assert!(deficits[t + 1][2 * n] == deficits[t][n]);
            let correction = (fi(1 + live_time[t][q]) - &deficits[t][q]) / fi(2 * q);
            assert!(deficits[t + 2][2 * n + 1] == &deficits[t][q] + correction);
            counts.add("even_cell_transport_checks", 1);
            counts.add("odd_cell_transport_and_correction_checks", 1);
            counts.add("even_and_odd_deficit_transport_checks", 1);
        }
    }

    let extent = (maximum - 2) / 3;
    let mut harmonic = vec![Fraction::zero()];
    for n in 1..=extent {
        let next = &harmonic[n - 1] + fr(1, n);
        harmonic.push(next);
    }
    let mut means: [Vec<Vec<Fraction>>; 2] = [Vec::new(), Vec::new()];
    let mut progressions: [Vec<Vec<Fraction>>; 2] = [Vec::new(), Vec::new()];
    let mut corrections: [Vec<Vec<Fraction>>; 2] = [Vec::new(), Vec::new()];
    for (kind, values) in [(CELL, &cells), (DEFICIT, &deficits)] {
        for t in 0..=horizon {
            let mut row = Fraction::zero();
            let mut mean_row = vec![Fraction::zero()];
            for n in 1..=maximum {
                row += &values[t][n];
                mean_row.push(&row / fi(n));
            }
            means[kind].push(mean_row);
            let (mut sampled, mut corrected) = (vec![Fraction::zero()], vec![Fraction::zero()]);
            for j in 1..=extent {
                let q = 3 * j + 2;
                let next = &sampled[j - 1] + &values[t][q];
                sampled.push(next);
                let excess = if kind == CELL {
                    (fi(live[t][q]) - &cells[t][q]) / fi(2 * q)
                } else {
                    (fi(1 + live_time[t][q]) - &deficits[t][q]) / fi(2 * q)
                };
                let next = &corrected[j - 1] + excess;
                corrected.push(next);
            }
            progressions[kind].push(sampled);
            corrections[kind].push(corrected);
        }
    }
    let window = Window {
        maximum,
        horizon,
        extent,
        harmonic,
        means,
        progressions,
        residuals: RefCell::default(),
        errors: RefCell::default(),
        commons: RefCell::default(),
    };

    let population_cutoffs = vec![3usize, 4, 7, 8, 15, 16, 31, 32, 63, 64, 95, 96, 127, 128];
    for &n in &population_cutoffs {
        let (a, ell, c) = (lower(n), (n - 1) / 2, upper(n));
        for t in 0..25 {
            for kind in [CELL, DEFICIT] {
                if t >= 2 {
                    let delta = &window.progressions[kind][t - 2][ell] / fi(ell) - window.mean(kind, t - 2, c);
                    let correction = corrections[kind][t - 2][ell].clone();
                    let exact = (fi(a) * window.mean(kind, t - 1, a)
                        + fi(ell) * window.mean(kind, t - 2, c)
                        + fi(ell) * delta
                        + &correction)
                        / fi(n);
                    assert!(exact == window.mean(kind, t, n));
                    let cap = if kind == CELL { 1 } else { t - 1 };
                    assert!(Fraction::zero() <= correction && correction <= fi(cap) * &window.harmonic[ell] / fi(6));
                    counts.add("exact_both_parity_population_identities", 1);
                }
                assert!(window.residual(kind, t, n).abs() <= window.error(kind, t, n));
                counts.add("two_sided_population_residual_bounds", 1);
            }
        }
    }
    let record = PrefixRecord {
        maximum_source: maximum,
        ordinary_horizon: horizon,
        population_cutoffs,
        tested_population_clocks: [0, 24],
        alive_at_horizon: live[horizon].iter().sum(),
        future_arrivals_used: false,
        scope: "All prefixes generated independently through a fixed ordinary clock; alive is not nonconvergent.",
    };
    (record, window)
}

#[derive(Serialize)]
struct TreeRow {
    start: usize,
    floor: usize,
    depth: usize,
    terminal_states_and_clocks: usize,
    sampled_clocks: Vec<usize>,
    finite_observed_error_occupation: FractionRecord,
}

fn timed_trees(counts: &mut Counter, w: &Window) -> Vec<TreeRow> {
    let mut rows = Vec::new();
    for n in [8usize, 16, 32] {
        for h in [3usize, 8] {
            if n <= h {
                continue;
            }
            for depth in 0..6usize {
                let mut distribution: BTreeMap<(usize, usize), u64> = BTreeMap::from([((n, 0), 1)]);
                let clocks = [0usize, 1, 2, 8, 16, 24];
                let keys: Vec<(usize, usize)> =
                    [CELL, DEFICIT].iter().flat_map(|&k| clocks.iter().map(move |&t| (k, t))).collect();
                let mut signed: BTreeMap<(usize, usize), Fraction> =
                    keys.iter().map(|&k| (k, Fraction::zero())).collect();
                let mut bounded = signed.clone();
                let mut occupation = Fraction::zero();
                for j in 0..depth {
                    let mut following: BTreeMap<(usize, usize), u64> = BTreeMap::new();
                    for (&(state, consumed), &multiplicity) in &distribution {
                        if state <= h {
                            *following.entry((state, consumed)).or_default() += 2 * multiplicity;
                            continue;
                        }
                        let probability = Fraction::new(BigInt::from(multiplicity), BigInt::from(1u64 << j));
                        occupation += &probability * w.common_error(state);
                        for &(kind, t) in &keys {
                            let s = t.saturating_sub(consumed);
                            let value = w.residual(kind, s, state);
                            let bound = w.error(kind, s, state);
                            assert!(value.abs() <= bound);
                            assert!(bound <= fi(if kind == CELL { 1 } else { s }) * w.common_error(state));
                            *signed.get_mut(&(kind, t)).unwrap() += &probability * value;
                            *bounded.get_mut(&(kind, t)).unwrap() += &probability * bound;
                            counts.add("timed_tree_node_residual_checks", 1);
                        }
                        *following.entry((lower(state), consumed + 1)).or_default() += multiplicity;
                        *following.entry((upper(state), consumed + 2)).or_default() += multiplicity;
                    }
                    distribution = following;
                }
                assert!(distribution.values().sum::<u64>() == 1u64 << depth);
                let scale = BigInt::from(1u64 << depth);
                for &(kind, t) in &keys {
                    let mut terminal = Fraction::zero();
                    let mut cap_terminal = Fraction::zero();
                    for (&(state, j), &mult) in &distribution {
                        let weight = Fraction::new(BigInt::from(mult), scale.clone());
                        terminal += &weight * w.mean(kind, t.saturating_sub(j), state);
                        let cap = if kind == CELL { usize::from(t > j) } else { t.saturating_sub(j) };
                        cap_terminal += weight * fi(cap);
                    }
                    assert!(Fraction::zero() <= terminal && terminal <= cap_terminal);
                    assert!(w.mean(kind, t, n) == &terminal + &signed[&(kind, t)]);
                    assert!(signed[&(kind, t)].abs() <= bounded[&(kind, t)]);
                    assert!(bounded[&(kind, t)] <= fi(if kind == CELL { 1 } else { t }) * &occupation);
                    counts.add("exact_clocked_unroll_and_cost_checks", 1);
                }
                rows.push(TreeRow {
                    start: n,
                    floor: h,
                    depth,
                    terminal_states_and_clocks: distribution.len(),
                    sampled_clocks: clocks.to_vec(),
                    finite_observed_error_occupation: fraction_record(&occupation),
                });
            }
        }
    }
    rows
}

#[derive(Serialize)]
struct StopRow {
    start: usize,
    floor: usize,
    maximum_depth: usize,
    terminal_states_with_marks: usize,
    expected_stopped_steps: [J; 2],
}

fn stopped_signs(counts: &mut Counter) -> Vec<StopRow> {
    let mut rows = Vec::new();
    for n in [8usize, 16, 32, 64] {
        for h in [3usize, 8, 16] {
            if n <= h {
                continue;
            }
            // (state, consumed, sign, steps) -> multiplicity
            let mut distribution: BTreeMap<(usize, usize, i64, usize), i128> = BTreeMap::from([((n, 0, 0, 0), 1)]);
            let mut steps = 0i128;
            for depth in 0..13usize {
                assert!(distribution.values().sum::<i128>() == 1i128 << depth);
                let sign_mean: i128 = distribution.iter().map(|(&(_, _, s, _), &m)| m * i128::from(s)).sum();
                let sign_second: i128 =
                    distribution.iter().map(|(&(_, _, s, _), &m)| m * i128::from(s) * i128::from(s)).sum();
                steps = distribution.iter().map(|(&(_, _, _, k), &m)| m * i128::try_from(k).unwrap()).sum();
                let consumed: i128 =
                    distribution.iter().map(|(&(_, j, _, _), &m)| m * i128::try_from(j).unwrap()).sum();
                assert!(sign_mean == 0 && sign_second == steps && 2 * consumed == 3 * steps);
                counts.add("stopped_sign_mean_and_second_moment_checks", 1);
                let mut following: BTreeMap<(usize, usize, i64, usize), i128> = BTreeMap::new();
                for (&(state, j, s, k), &mult) in &distribution {
                    assert!(2 * i64::try_from(j).unwrap() == 3 * i64::try_from(k).unwrap() + s);
                    counts.add("branch_clock_sign_balance_checks", 1);
                    if state <= h {
                        assert!(h <= 2 * state && state <= h);
                        *following.entry((state, j, s, k)).or_default() += 2 * mult;
                    } else {
                        *following.entry((lower(state), j + 1, s - 1, k + 1)).or_default() += mult;
                        *following.entry((upper(state), j + 2, s + 1, k + 1)).or_default() += mult;
                    }
                }
                if depth < 12 {
                    distribution = following;
                }
            }
            rows.push(StopRow {
                start: n,
                floor: h,
                maximum_depth: 12,
                terminal_states_with_marks: distribution.len(),
                expected_stopped_steps: ratio(&Fraction::new(BigInt::from(steps), BigInt::from(1u64 << 12))),
            });
        }
    }

    // Continue the iid signs after absorption when comparing with fixed time.
    for n in [8usize, 16] {
        for h in [3usize, 8] {
            for fixed in [0usize, 3, 6, 10] {
                let (mut squared, mut duration) = (0i64, 0i64);
                for bits in 0..1024u32 {
                    // itertools.product([-1, 1], repeat=10): first coordinate most significant.
                    let word: Vec<i64> = (0..10).map(|i| if (bits >> (9 - i)) & 1 == 1 { 1 } else { -1 }).collect();
                    let (mut state, mut stopped, mut sign) = (n, 0i64, 0i64);
                    for &xi in &word {
                        if state > h {
                            state = if xi == -1 { lower(state) } else { upper(state) };
                            stopped += 1;
                            sign += xi;
                        }
                    }
                    let prefix: i64 = word[..fixed].iter().sum();
                    squared += (sign - prefix) * (sign - prefix);
                    duration += (stopped - i64::try_from(fixed).unwrap()).abs();
                    counts.add("bounded_isometry_paths", 1);
                }
                assert!(squared == duration);
                counts.add("bounded_stopping_fixed_time_isometries", 1);
            }
        }
    }
    rows
}

fn log_bounds(a: usize, b: usize) -> (Fraction, Fraction) {
    let terms = 48i64;
    assert!(a > b && b > 0);
    let z = fr(a - b, a + b);
    let mut sum = Fraction::zero();
    for j in 0..terms {
        sum += z.pow(2 * j + 1) / Fraction::from(2 * j + 1);
    }
    let lo = Fraction::from(2) * sum;
    let hi = &lo + Fraction::from(2) * z.pow(2 * terms + 1) / (Fraction::from(2 * terms + 1) * (Fraction::one() - &z * &z));
    (lo, hi)
}

#[derive(Serialize)]
struct IdealRow {
    source_floor_ratio: String,
    ordinary_clock: usize,
    probability_absorbed_by_clock: [J; 2],
    remaining_probability: [J; 2],
    expected_positive_remaining_clock: [J; 2],
    squared_payoff_divided_by_k: [J; 2],
}

#[derive(Serialize)]
struct Ideal {
    chain: &'static str,
    method: &'static str,
    critical_clock_method: &'static str,
    limitation: &'static str,
    rows: Vec<IdealRow>,
}

/// Exact iid branch DP on the real multiplicative chain, compared by integers.
fn ideal_chain(counts: &mut Counter) -> Ideal {
    let (log2, log43) = (log_bounds(2, 1), log_bounds(4, 3));
    let mut rows = Vec::new();
    for k in [8usize, 16, 32, 64, 128] {
        let tlo = Fraction::from(i64::try_from(3 * k).unwrap()) * &log2.0 / &log43.1;
        let thi = Fraction::from(i64::try_from(3 * k).unwrap()) * &log2.1 / &log43.0;
        let horizon_big = tlo.floor();
        assert!(horizon_big == thi.floor());
        let horizon = usize::try_from(horizon_big).expect("small horizon");
        counts.add("exact_critical_clock_log_brackets", 1);
        let mut active: BTreeMap<usize, BigUint> = BTreeMap::from([(0, BigUint::one())]);
        let (mut hit_numerator, mut payoff_numerator) = (BigUint::zero(), BigUint::zero());
        let powers3: Vec<BigUint> = (0..=horizon).map(|u| BigUint::from(3u32).pow(u32::try_from(u).unwrap())).collect();
        for j in 0..horizon {
            let mut following: BTreeMap<usize, BigUint> = BTreeMap::new();
            for (&u, multiplicity) in &active {
                for upper_branch in [0usize, 1] {
                    let (j2, u2) = (j + 1, u + upper_branch);
                    let consumed = j2 + u2;
                    if consumed > horizon {
                        continue;
                    }
                    counts.add("ideal_chain_exact_dp_transitions", 1);
                    let hit = j2 >= k && powers3[u2] <= (BigUint::one() << (j2 - k));
                    if hit {
                        let mass = multiplicity << (horizon - j2);
                        payoff_numerator += &mass * BigUint::from(horizon - consumed);
                        hit_numerator += mass;
                    } else if consumed < horizon {
                        *following.entry(u2).or_default() += multiplicity;
                    }
                }
            }
            active = following;
        }
        let scale = BigInt::from(BigUint::one() << horizon);
        let cdf = Fraction::new(BigInt::from(hit_numerator), scale.clone());
        let payoff = Fraction::new(BigInt::from(payoff_numerator), scale);
        assert!(Fraction::zero() < cdf && cdf < Fraction::one());
        assert!(Fraction::zero() < payoff && payoff <= fi(horizon) * &cdf);
        rows.push(IdealRow {
            source_floor_ratio: format!("2^{k}"),
            ordinary_clock: horizon,
            probability_absorbed_by_clock: ratio(&cdf),
            remaining_probability: ratio(&(Fraction::one() - &cdf)),
            expected_positive_remaining_clock: ratio(&payoff),
            squared_payoff_divided_by_k: ratio(&(&payoff * &payoff / fi(k))),
        });
    }
    Ideal {
        chain: "Ideal real cutoffs n/2 and 3n/2 with equal probabilities, floor 1, branch clocks 1 and 2.",
        method: "All contributing words grouped exactly by length and upper-branch count; integer comparisons decide first absorption.",
        critical_clock_method: "48-term rational atanh brackets for log 2 and log(4/3); both endpoints have the same floor.",
        limitation: "Illustration only; not actual Collatz trajectories, the rounded cutoff chain, or a Gaussian-limit proof.",
        rows,
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-critical-clock-')`.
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
    let path = env::temp_dir().join(format!("collatz-critical-clock-{suffix}"));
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
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: PyFloat,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n").trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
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
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_blocks(&text);
        if source == SOURCES[SOURCES.len() - 1] {
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
        }
        for (_, axioms) in &roots {
            assert!(axioms
                .split(',')
                .map(str::trim)
                .filter(|a| !a.is_empty())
                .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
        }
        // `round(seconds, 3)`.
        let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: PyFloat(elapsed),
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay<'a> {
    status: &'static str,
    counts: &'a Counter,
    actual_prefixes: &'a PrefixRecord,
    clocked_cutoff_trees: &'a Vec<TreeRow>,
    stopped_sign_trees: &'a Vec<StopRow>,
    ideal_chain_illustration: &'a Ideal,
}

#[derive(Serialize)]
struct AnalyticDependencies {
    critical_order_upper_bound: &'static str,
    limit_identification: &'static str,
    external_predecessor_density: &'static str,
    external_source_replayed: bool,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: OrderedMap<usize>,
    finite_replay_counts: Counter,
    kernel_scope: &'static str,
    written_scope: [&'static str; 4],
    analytic_dependencies: AnalyticDependencies,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Counter,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut prior_counts = OrderedMap::new();
    for path in PRIORS {
        let prior: Value = serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap();
        assert!(prior["status"] == "passed");
        let hashes = prior["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(*expected == digest(&root(filename)).as_str(), "{filename}");
        }
        prior_counts.insert(path, hashes.len());
    }
    let shown: Vec<String> = prior_counts.iter().map(|(k, v)| format!("'{k}': {v}")).collect();
    println!("Authenticated prior manifests: {{{}}}", shown.join(", "));
    let (version, builds) = build();
    let mut counts = Counter::new();
    let (prefixes, window) = actual_prefixes(&mut counts);
    println!("Actual ordinary prefixes and both-parity population checks passed.");
    let trees = timed_trees(&mut counts, &window);
    println!("Exact clocked finite unroll and error-majorant checks passed.");
    let signs = stopped_signs(&mut counts);
    let ideal = ideal_chain(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: &counts,
        actual_prefixes: &prefixes,
        clocked_cutoff_trees: &trees,
        stopped_sign_trees: &signs,
        ideal_chain_illustration: &ideal,
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend(
        [
            SELF_PATH, "docs/CRITICAL-CLOCK-WINDOW.md", "docs/CENSORED-DEFICIT-CLOCK.md",
            "docs/CLOCKED-MINIMUM.md", "docs/CLOCKED-PROGRESSION-MIXING.md", "docs/MINIMUM-LOG-MOMENTS.md",
        ]
        .map(str::to_owned),
    );
    files.extend(PRIORS.map(str::to_owned));
    let mut written: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    written.sort();
    files.extend(written);
    let mut sha = OrderedMap::new();
    for f in &files {
        sha.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: prior_counts,
        finite_replay_counts: counts.clone(),
        kernel_scope: "Actual censored cell bounds, deficit increments and even/odd transport; even population transport; fair-coefficient error bound; finite clocked upper/lower unrolling and cost majorant; clock algebra and stopped-sign mean/second moments.",
        written_scope: [
            "For T=floor(kappa log N+u sqrt(log N)), mean censored cell tends to b Phi(u/sigma).",
            "The mean censored deficit divided by sqrt(log N) tends to b [u Phi(u/sigma)+sigma phi(u/sigma)].",
            "kappa=3/log(4/3), sigma^2=2 (log 6)^2/[log(4/3)]^3; b is the unknown nonconvergent lost-weight mass.",
            "The moving cutoff floor exp((log N)^(1/4)), summable recurrence errors, stopped-sign CLT, and uniform super-logarithmic boundary settling justify these deductions.",
        ],
        analytic_dependencies: AnalyticDependencies {
            critical_order_upper_bound: "Local WRITTEN uniform-in-time progression mixing plus the written cutoff drift, potentials and stopping estimates.",
            limit_identification: "Additionally the earlier WRITTEN minimum-clock concentration, minimum tightness and limiting mean nonconvergent lost weight.",
            external_predecessor_density: "Used only to turn the unproved zero-amplitude criterion into full pointwise Collatz, as in the earlier censored-clock note.",
            external_source_replayed: false,
        },
        finite_scope_limit: "Exact rational bounded-prefix and finite auxiliary-chain checks. The ideal multiplicative chain is separately labeled. No floating-point proof decisions, future arrival decisions, or finite certification of analytic mixing or asymptotic normality.",
        not_proved: [
            "The local analytic mixing premise or Gaussian limit in Lean.",
            "Effective asymptotic constants or convergence rates.",
            "Uniform integrability of lifetime deficit or arrival clocks.",
            "Zero nonconvergent lost-weight mass, either critical zero limit, or full Collatz.",
        ],
        sha256: sha,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts }));
}
