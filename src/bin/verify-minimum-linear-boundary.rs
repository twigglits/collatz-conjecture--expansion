//! Audit of the finite-clock linear boundary in the auxiliary cutoff recurrence: exact finite
//! checks of the boundary profile, parity words, dyadic potentials, literal Lean certificate
//! paths, rounded cutoff trees against actual ordinary prefixes, the ideal size change of
//! measure, and fresh Lean builds. Cutoff paths are not Collatz orbits; no asymptotic Collatz
//! conclusion is inferred from finite samples. It reproduces the output of the Python script
//! `verify_minimum_linear_boundary.py`.

use collatz_search::python_dict::Counter;
use collatz_search::python_float::{round, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::{Number, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-minimum-linear-boundary.rs";
const OUT_DIR: &str = "results/minimum-linear-boundary";
const SOURCES: [&str; 10] = [
    "CollatzContradiction.lean", "CollatzAffine.lean", "lean/ClockedMinimum.lean",
    "lean/DensityCountermodel.lean", "lean/MinimumTailRigidity.lean",
    "lean/MinimumCapTransport.lean", "lean/CensoredProgressionTransport.lean",
    "lean/CutoffDescent.lean", "lean/MinimumLinearBoundary.lean",
    "lean/MinimumLinearBoundaryFinite.lean",
];
const THEOREMS: [(&str, &[&str]); 2] = [
    ("MinimumLinearBoundary", &[
        "three_step_bits_drift", "potential_nonnegative", "potential_upper", "potential_drift",
        "size_drift", "clocked_exact_unroll", "clock_terminal_nonnegative",
        "duration_potential_budget", "duration_dyadic_bound", "stopped_size_balance",
        "rounding_loss_le_duration", "retained_size_lower", "short_boundary_lower",
        "linear_boundary_lower", "signed_cancellation_bound", "one_step_even_sum",
        "one_step_odd_sum", "one_step_sum_lower", "raw_sum_le_tail_plus_floor",
        "short_tail_sum_lower", "tail_mean_nonnegative", "tail_mean_short_lower",
        "tail_mean_below_floor", "actual_linear_boundary", "every_clock_boundary_256",
        "checks_floor_path_sound", "checks_floor_range_sound"]),
    ("MinimumLinearBoundaryFinite", &["closed_prefix_tail_zero", "closed_prefix_tail_stays_zero",
                                      "all_late_signed_cancellation"]),
];
const PRIORS: [&str; 3] = [
    "results/minimum-cap-transport/verification.json",
    "results/cutoff-descent/verification.json",
    "results/critical-clock-window/verification.json",
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

/// An ordered map, like a Python dict.
struct Ordered<T>(Vec<(String, T)>);

impl<T: Serialize> Serialize for Ordered<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn num(v: &BigInt) -> Number {
    Number::from_str(&v.to_string()).unwrap()
}

fn fr(n: u64, d: u64) -> Fraction {
    Fraction::new(n, d)
}

fn fi(n: u64) -> Fraction {
    Fraction::from_int(n)
}

fn fmax(a: &Fraction, b: &Fraction) -> Fraction {
    if b > a { b.clone() } else { a.clone() }
}

fn fmin(a: &Fraction, b: &Fraction) -> Fraction {
    if b < a { b.clone() } else { a.clone() }
}

#[derive(Serialize)]
struct BigPair {
    encoding: &'static str,
    lower: [Number; 2],
    upper: [Number; 2],
    exact_binary_sha256: String,
    exact_numerator_bits: u64,
    exact_denominator_bits: u64,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Pair {
    Small([Number; 2]),
    Big(BigPair),
}

fn pair(value: &Fraction) -> Pair {
    let (n, d) = (value.numerator(), value.denominator());
    let (nb, db) = (n.magnitude().bits(), d.magnitude().bits());
    if nb.max(db) > 8192 {
        let scale = BigInt::from(10u32).pow(12);
        let lower = Fraction::new(n * &scale, d.clone()).floor();
        let bytes = |v: &BigUint| if v.is_zero() { Vec::new() } else { v.to_bytes_be() };
        let (nbytes, dbytes) = (bytes(n.magnitude()), bytes(d.magnitude()));
        let mut encoded = vec![u8::from(n.is_negative())];
        encoded.extend(u64::try_from(nbytes.len()).unwrap().to_be_bytes());
        encoded.extend(&nbytes);
        encoded.extend(&dbytes);
        return Pair::Big(BigPair {
            encoding: "outward_rational_interval",
            upper: [num(&(&lower + 1)), num(&scale)],
            lower: [num(&lower), num(&scale)],
            exact_binary_sha256: hex(&Sha256::digest(&encoded)),
            exact_numerator_bits: nb,
            exact_denominator_bits: db,
        });
    }
    Pair::Small([num(n), num(d)])
}

fn children(n: &BigUint) -> (BigUint, BigUint) {
    let m = if n.is_zero() { BigUint::zero() } else { n - 1u32 };
    (n >> 1usize, (m >> 1usize) * 3u32 + 2u32)
}

fn four_potential(n: &BigUint) -> u64 {
    let (a, b) = children(n);
    let (a1, a2) = children(&a);
    let (b1, b2) = children(&b);
    4 * n.bits() + 2 * (a.bits() + b.bits()) + a1.bits() + a2.bits() + b1.bits() + b2.bits()
}

fn potential(n: u64) -> Fraction {
    fr(four_potential(&BigUint::from(n)), 4)
}

fn children_u(n: u64) -> (u64, u64) {
    (n / 2, 3 * (n.saturating_sub(1) / 2) + 2)
}

fn bits_u(n: u64) -> u64 {
    u64::from(u64::BITS - n.leading_zeros())
}

fn leading_coefficient(t: i64) -> Fraction {
    fr(3, 7) + fr(1, 14) * Fraction::new(-3, 4).pow(t)
}

fn binomial(k: u64, j: u64) -> u64 {
    let mut r = 1u64;
    for i in 0..j {
        r = r.checked_mul(k - i).expect("no overflow") / (i + 1);
    }
    r
}

#[derive(Serialize)]
struct ParityRow {
    shortcut_length: u64,
    all_residue_words_checked: u64,
    mean_rational_word_majorant: Pair,
}

#[derive(Serialize)]
struct Profile {
    leading_coefficient: &'static str,
    even_majorant: Pair,
    odd_majorant: Pair,
    contraction: Pair,
    parity_rows: Vec<ParityRow>,
    scope: &'static str,
}

fn profile_and_parity_checks(counts: &mut Counter) -> Profile {
    let (even_weight, odd_weight, contraction) = (fr(17, 24), fr(49, 40), fr(29, 30));
    assert!(&even_weight * &even_weight >= fr(1, 2) && &odd_weight * &odd_weight >= fr(3, 2));
    assert!((&even_weight + &odd_weight) / fi(2) == contraction && contraction < fi(1));
    let mut sample: Vec<BigUint> = (1u32..=256).map(BigUint::from).collect();
    let p64 = BigUint::one() << 64usize;
    sample.extend([&p64 - 1u32, p64.clone(), &p64 + 1u32]);
    for t in 0i64..257 {
        let coefficient = leading_coefficient(t);
        assert!(fr(3, 8) <= coefficient && coefficient <= fr(1, 2));
        if t >= 2 {
            let (previous, before) = (leading_coefficient(t - 1), leading_coefficient(t - 2));
            assert!(coefficient == (&previous + fi(3) * &before) / fi(4));
            for n in &sample {
                let (a, b) = children(n);
                let nf = Fraction::from_int(BigInt::from(n.clone()));
                let af = Fraction::from_int(BigInt::from(a));
                let bf = Fraction::from_int(BigInt::from(b));
                let residual = &coefficient * &nf - (&previous * &af + &before * &bf) / fi(2);
                let expected = if (n % 2u32).is_zero() { &before / fi(2) } else { (&previous - &before) / fi(4) };
                assert!(residual == expected && -fr(1, 4) <= residual && residual <= fr(1, 4));
                counts.add("exact_leading_profile_rounding_checks", 1);
            }
        }
        counts.add("exact_leading_coefficient_checks", 1);
    }
    let mut rows = Vec::new();
    for k in 0u64..15 {
        let mut words = vec![false; 1usize << k];
        let mut histogram = vec![0u64; usize::try_from(k).unwrap() + 1];
        let mut seen = 0u64;
        for source in 0u64..(1u64 << k) {
            let (mut state, mut odd_count, mut word) = (source, 0u64, 0u64);
            for j in 0..k {
                let bit = state % 2;
                odd_count += bit;
                word += bit * (1u64 << j);
                state = if bit == 1 { (3 * state + 1) / 2 } else { state / 2 };
                counts.add("parity_residue_shortcut_steps", 1);
            }
            let slot = &mut words[usize::try_from(word).unwrap()];
            assert!(!*slot);
            *slot = true;
            seen += 1;
            histogram[usize::try_from(odd_count).unwrap()] += 1;
            let correction = i128::from(1u64 << k) * i128::from(state) - i128::from(3u64.pow(u32::try_from(odd_count).unwrap())) * i128::from(source);
            assert!(0 <= correction && correction <= i128::from(3u64.pow(u32::try_from(k).unwrap()) - (1u64 << k)));
            counts.add("parity_word_and_affine_correction_checks", 1);
        }
        assert!(seen == 1u64 << k);
        for (j, amount) in histogram.iter().enumerate() {
            assert!(*amount == binomial(k, u64::try_from(j).unwrap()));
        }
        let mut weighted = Fraction::zero();
        for (j, amount) in histogram.iter().enumerate() {
            let j = u64::try_from(j).unwrap();
            let weight = even_weight.pow(i64::try_from(k - j).unwrap()) * odd_weight.pow(i64::try_from(j).unwrap());
            let slope = fr(3u64.pow(u32::try_from(j).unwrap()), 1u64 << k);
            assert!(&weight * &weight >= slope && fmin(&fi(1), &slope) <= weight);
            weighted += fi(*amount) * &weight;
            counts.add("rational_word_majorant_checks", 1);
        }
        assert!(weighted == (fi(2) * &contraction).pow(i64::try_from(k).unwrap()));
        rows.push(ParityRow {
            shortcut_length: k,
            all_residue_words_checked: seen,
            mean_rational_word_majorant: pair(&(weighted / fi(1u64 << k))),
        });
    }
    Profile {
        leading_coefficient: "3/7 + (-3/4)^T/14",
        even_majorant: pair(&even_weight),
        odd_majorant: pair(&odd_weight),
        contraction: pair(&contraction),
        parity_rows: rows,
        scope: "Exact finite checks of the written uniform boundary profile and elementary finite-parity mean bound; their all-scale and limiting assembly is not newly kernel formalized.",
    }
}

#[derive(Serialize)]
struct LargeCutoff {
    base: String,
    offsets: [i32; 5],
}

#[derive(Serialize)]
struct Dyadic {
    continuous_cutoff_range: [u64; 2],
    large_cutoffs: Vec<LargeCutoff>,
    scope: &'static str,
}

fn dyadic_check(n: &BigUint, counts: &mut Counter) {
    let (a, b) = children(n);
    let even = u32::from((n % 2u32).is_zero());
    assert!(&a + &b + even == n * 2u32);
    assert!(a.bits() + b.bits() <= 2 * n.bits());
    counts.add("cutoff_size_and_rank_checks", 1);
    let two = BigUint::from(2u32);
    if *n >= two {
        assert!(four_potential(n) <= 12 * n.bits());
        counts.add("dyadic_potential_upper_checks", 1);
    }
    if *n >= BigUint::from(4u32) {
        let mut descendants = vec![n.clone()];
        for _ in 0..3 {
            descendants = descendants
                .iter()
                .flat_map(|x| {
                    let (l, r) = children(x);
                    [l, r]
                })
                .collect();
        }
        assert!(descendants.iter().map(BigUint::bits).sum::<u64>() + 1 <= 8 * n.bits());
        assert!(four_potential(&a) + four_potential(&b) + 1 <= 2 * four_potential(n));
        counts.add("three_step_rank_and_potential_drift_checks", 1);
    }
}

fn dyadic_checks(counts: &mut Counter) -> Dyadic {
    for n in 1u32..65537 {
        dyadic_check(&BigUint::from(n), counts);
    }
    let mut large = Vec::new();
    let ks: Vec<usize> = (3usize..129).chain([256, 512, 1024]).collect();
    for k in ks {
        for offset in [-2i32, -1, 0, 1, 2] {
            let n = (BigInt::one() << k) + offset;
            dyadic_check(&n.to_biguint().unwrap(), counts);
            counts.add("large_dyadic_arithmetic_checks", 1);
        }
        if k >= 128 {
            large.push(LargeCutoff { base: format!("2^{k}"), offsets: [-2, -1, 0, 1, 2] });
        }
    }
    Dyadic {
        continuous_cutoff_range: [1, 65536],
        large_cutoffs: large,
        scope: "Auxiliary cutoff arithmetic only; no Collatz orbit census at these large dyadic cutoffs.",
    }
}

fn short_mean(h: u64, t: i64, n: u64) -> Fraction {
    assert!(n >= 1);
    if n <= h {
        return Fraction::zero();
    }
    assert!(t <= 1);
    if t == 0 {
        let low = n.min(h);
        return fr(n * (n + 1) - low * (low + 1), 2 * n);
    }
    let (a, odd_count) = (n / 2, n.div_ceil(2));
    let even_low = a.min(h);
    let odd_low = (n.min(h) + 1) / 2;
    fr(odd_count * odd_count - odd_low * odd_low, n) + fr(a * (a + 1) - even_low * (even_low + 1), 2 * n)
}

/// `ast.literal_eval` of a list of lists of non-negative integers.
fn parse_paths(text: &str) -> Vec<Vec<u64>> {
    let mut paths: Vec<Vec<u64>> = Vec::new();
    let mut depth = 0;
    let mut digits = String::new();
    let flush = |digits: &mut String, paths: &mut Vec<Vec<u64>>| {
        if !digits.is_empty() {
            paths.last_mut().unwrap().push(digits.parse().unwrap());
            digits.clear();
        }
    };
    for c in text.chars() {
        match c {
            '[' => {
                depth += 1;
                if depth == 2 {
                    paths.push(Vec::new());
                }
            }
            ']' => {
                flush(&mut digits, &mut paths);
                depth -= 1;
            }
            '0'..='9' => digits.push(c),
            ',' => flush(&mut digits, &mut paths),
            c if c.is_whitespace() => flush(&mut digits, &mut paths),
            _ => panic!("unexpected character in the literal"),
        }
    }
    assert!(depth == 0);
    paths
}

#[derive(Serialize)]
struct Closed {
    certified_sources: u64,
    floor: u64,
    clock: u64,
    maximum_supplied_floor_hit: usize,
    tail_sum: u64,
    all_clock_terminal_lower_bound: [u64; 2],
    scope: &'static str,
}

fn short_and_certificate_checks(counts: &mut Counter) -> Closed {
    let source = fs::read_to_string(root(SOURCES[SOURCES.len() - 1])).unwrap();
    let encoded = source
        .split("private def paths : List (List Nat) := ")
        .nth(1)
        .unwrap()
        .split("\n\nset_option")
        .next()
        .unwrap();
    let paths = parse_paths(encoded);
    assert!(paths.len() == 256);
    let mut maximum_hit = 0usize;
    for (n, path) in (1u64..=256).rev().zip(&paths) {
        let mut state = n;
        assert!(path.len() <= 128);
        for &following in path {
            assert!(following == if state % 2 == 0 { state / 2 } else { 3 * state + 1 });
            state = following;
            counts.add("literal_certificate_edge_checks", 1);
        }
        assert!(state <= 4);
        maximum_hit = maximum_hit.max(path.len());
        let (mut current, mut minimum) = (n, n);
        for _ in 0..128 {
            current = if current & 1 == 1 { 3 * current + 1 } else { current / 2 };
            minimum = minimum.min(current);
            counts.add("independent_closed_witness_steps", 1);
        }
        assert!(minimum <= 4);
        counts.add("independent_closed_witness_sources", 1);
    }
    for h in [0u64, 1, 3, 4, 16, 64] {
        let mut sums = [0u64, 0u64];
        let mut raw_one = 0u64;
        for n in 1u64..=1024 {
            let one = n.min(if n % 2 == 0 { n / 2 } else { 3 * n + 1 });
            raw_one += one;
            sums[0] += if n > h { n } else { 0 };
            sums[1] += if one > h { one } else { 0 };
            assert!(8 * raw_one >= 3 * n * n);
            for t in [0usize, 1] {
                let mean = fr(sums[t], n);
                assert!(mean == short_mean(h, i64::try_from(t).unwrap(), n));
                assert!(mean >= fr(3 * n, 8) - fi(h));
                counts.add("short_clock_formula_and_lower_checks", 1);
            }
        }
    }
    Closed {
        certified_sources: 256,
        floor: 4,
        clock: 128,
        maximum_supplied_floor_hit: maximum_hit,
        tail_sum: 0,
        all_clock_terminal_lower_bound: [103, 2],
        scope: "The supplied finite paths are also checked in Lean; persistence and signed cancellation for all later clocks are generic kernel consequences.",
    }
}

type Query = (u64, i64, u64);

fn collect_queries(configurations: &[Query]) -> BTreeSet<Query> {
    let mut queries = BTreeSet::new();
    for &(h, t, n) in configurations {
        let mut stack = vec![(h, t, n)];
        while let Some(state) = stack.pop() {
            if !queries.insert(state) {
                continue;
            }
            let (hh, tt, nn) = state;
            if nn > hh && tt > 1 {
                let (a, b) = children_u(nn);
                stack.extend([(hh, tt - 1, a), (hh, tt - 2, b)]);
            }
        }
    }
    queries
}

#[derive(Serialize)]
struct Census {
    maximum_source: u64,
    ordinary_horizon: i64,
    scope: &'static str,
}

fn actual_prefix_values(queries: &BTreeSet<Query>, counts: &mut Counter) -> (HashMap<Query, Fraction>, Census) {
    let maximum = queries.iter().map(|q| q.2).max().unwrap();
    let horizon = queries.iter().map(|q| q.1).max().unwrap();
    let mut wanted: BTreeMap<i64, BTreeMap<u64, BTreeSet<u64>>> = BTreeMap::new();
    for &(h, t, n) in queries {
        wanted.entry(t).or_default().entry(h).or_default().insert(n);
    }
    let size = usize::try_from(maximum).unwrap() + 1;
    let mut states: Vec<u64> = (0..=maximum).collect();
    let mut minima = states.clone();
    let mut values = HashMap::new();
    for t in 0..=horizon {
        if let Some(by_floor) = wanted.get(&t) {
            for (&h, cutoffs) in by_floor {
                let mut total = 0u64;
                for n in 1..=*cutoffs.iter().max().unwrap() {
                    let value = minima[usize::try_from(n).unwrap()];
                    total += if value > h { value } else { 0 };
                    if cutoffs.contains(&n) {
                        values.insert((h, t, n), fr(total, n));
                        counts.add("actual_prefix_population_values", 1);
                    }
                }
            }
        }
        if t < horizon {
            states = std::iter::once(0)
                .chain(states[1..size].iter().map(|&n| if n & 1 == 1 { 3 * n + 1 } else { n / 2 }))
                .collect();
            minima = states.iter().zip(&minima).map(|(&n, &m)| n.min(m)).collect();
            counts.add("actual_prefix_census_ordinary_steps", maximum);
        }
    }
    (values, Census {
        maximum_source: maximum,
        ordinary_horizon: horizon,
        scope: "Direct ordinary Collatz prefixes for every source, independent of the cutoff recurrence.",
    })
}

type Row6 = [Fraction; 6];

/// `recursive_tree` with its `lru_cache`.
fn recursive_tree(h: u64, t: i64, n: u64, cache: &mut HashMap<Query, Row6>) -> Row6 {
    if let Some(row) = cache.get(&(h, t, n)) {
        return row.clone();
    }
    let result = if n <= h || t <= 1 {
        [fi(n), Fraction::zero(), Fraction::zero(), fi(u64::from(n > h)), short_mean(h, t, n), potential(n)]
    } else {
        let (a, b) = children_u(n);
        let left = recursive_tree(h, t - 1, a, cache);
        let right = recursive_tree(h, t - 2, b, cache);
        let mut row: Row6 = std::array::from_fn(|i| (&left[i] + &right[i]) / fi(2));
        row[1] += fi(1);
        row[2] += fr(u64::from(n % 2 == 0), 2);
        row
    };
    cache.insert((h, t, n), result.clone());
    result
}

#[derive(Serialize)]
struct TreeRow {
    floor: u64,
    initial_clock: i64,
    initial_cutoff: u64,
    actual_prefix_tail_mean: Pair,
    terminal_tail_mean: Pair,
    signed_residual_occupation: Pair,
    positive_residual_occupation: Pair,
    negative_residual_occupation: Pair,
    terminal_cutoff_mean: Pair,
    expected_active_steps: Pair,
    expected_rounding_loss: Pair,
    clock_boundary_probability: Pair,
    terminal_dyadic_potential: Pair,
    leading_boundary_profile: Pair,
    profile_error_occupation: Pair,
    terminal_profile_difference: Pair,
    all_clock_kernel_lower_bound: Pair,
}

fn forward_tree(h: u64, t: i64, n: u64, values: &HashMap<Query, Fraction>, counts: &mut Counter,
                cache: &mut HashMap<Query, Row6>) -> TreeRow {
    let mut frontier: BTreeMap<(i64, u64), u64> = BTreeMap::new();
    frontier.insert((t, n), 1);
    let z = Fraction::zero;
    let (mut size, mut steps, mut rounding, mut clock_probability, mut boundary, mut terminal_potential) =
        (z(), z(), z(), z(), z(), z());
    let (mut signed, mut positive, mut negative, mut total_probability) = (z(), z(), z(), z());
    let (mut profile_occupation, mut terminal_difference) = (z(), z());
    let value = |h: u64, t: i64, n: u64| values.get(&(h, t, n)).expect("a queried state").clone();
    for depth in 0..=t {
        let mut following: BTreeMap<(i64, u64), u64> = BTreeMap::new();
        for (&(remaining, cutoff), &amount) in &frontier {
            let probability = fr(amount, 1u64 << depth);
            if cutoff <= h || remaining <= 1 {
                total_probability += &probability;
                size += &probability * fi(cutoff);
                clock_probability += &probability * fi(u64::from(cutoff > h));
                let endpoint = value(h, remaining, cutoff);
                assert!(endpoint == short_mean(h, remaining, cutoff));
                boundary += &probability * &endpoint;
                terminal_difference += &probability * (&endpoint - leading_coefficient(remaining) * fi(cutoff));
                terminal_potential += &probability * potential(cutoff);
                counts.add("clock_tree_terminal_states", 1);
                continue;
            }
            let (a, b) = children_u(cutoff);
            let error = value(h, remaining, cutoff) - (value(h, remaining - 1, a) + value(h, remaining - 2, b)) / fi(2);
            signed += &probability * &error;
            let profile_error = leading_coefficient(remaining) * fi(cutoff)
                - (leading_coefficient(remaining - 1) * fi(a) + leading_coefficient(remaining - 2) * fi(b)) / fi(2);
            assert!(profile_error.abs() <= fr(1, 4));
            profile_occupation += &probability * &profile_error;
            positive += &probability * fmax(&error, &z());
            negative += &probability * fmin(&error, &z());
            steps += &probability;
            rounding += &probability * fr(u64::from(cutoff % 2 == 0), 2);
            *following.entry((remaining - 1, a)).or_insert(0) += amount;
            *following.entry((remaining - 2, b)).or_insert(0) += amount;
            counts.add("clock_tree_active_states", 1);
        }
        frontier = following;
        if frontier.is_empty() {
            break;
        }
    }
    assert!(frontier.is_empty() && total_probability == fi(1));
    let summary = [size.clone(), steps.clone(), rounding.clone(), clock_probability.clone(),
                   boundary.clone(), terminal_potential.clone()];
    assert!(summary == recursive_tree(h, t, n, cache));
    let root = value(h, t, n);
    assert!(&boundary + &signed == root && signed == &positive + &negative);
    assert!(&size + &rounding == fi(n) && fi(2) * &rounding <= steps);
    assert!(steps <= fi(8) * (potential(n) - &terminal_potential));
    assert!(steps <= fi(24 * bits_u(n)));
    assert!(boundary >= fr(3, 8) * &size - fi(h));
    let lower = fr(3 * n, 8) - fr(9 * bits_u(n), 2) - fi(h);
    assert!(boundary >= lower);
    let profile = leading_coefficient(t) * fi(n);
    assert!(&boundary - &profile == &terminal_difference - &profile_occupation);
    assert!(terminal_difference.abs() <= fi(h + 1));
    assert!(profile_occupation.abs() <= &steps / fi(4));
    assert!((&boundary - &profile).abs() <= fi(h + 1 + 6 * bits_u(n)));
    for k in 0..=t / 2 {
        let upper = (fi(1) + fr(1u64 << k, n)) * fr(29, 30).pow(k) + fr(3, 2).pow(k) / fi(n);
        assert!(&root / fi(n) <= upper);
        counts.add("actual_normalized_prefix_majorant_checks", 1);
    }
    counts.add("independent_clocked_tree_comparisons", 1);
    TreeRow {
        floor: h,
        initial_clock: t,
        initial_cutoff: n,
        actual_prefix_tail_mean: pair(&root),
        terminal_tail_mean: pair(&boundary),
        signed_residual_occupation: pair(&signed),
        positive_residual_occupation: pair(&positive),
        negative_residual_occupation: pair(&negative),
        terminal_cutoff_mean: pair(&size),
        expected_active_steps: pair(&steps),
        expected_rounding_loss: pair(&rounding),
        clock_boundary_probability: pair(&clock_probability),
        terminal_dyadic_potential: pair(&terminal_potential),
        leading_boundary_profile: pair(&profile),
        profile_error_occupation: pair(&profile_occupation),
        terminal_profile_difference: pair(&terminal_difference),
        all_clock_kernel_lower_bound: pair(&lower),
    }
}

#[derive(Serialize)]
struct LongerRow {
    floor: u64,
    clock: i64,
    initial_cutoff: u64,
    clock_boundary_probability: Pair,
    terminal_cutoff_mean: Pair,
    terminal_tail_mean: Pair,
}

#[derive(Serialize)]
struct Trees {
    actual_prefix_census: Census,
    rows: Vec<TreeRow>,
    longer_cutoff_trees: Vec<LongerRow>,
    memoized_exact_cutoff_states: usize,
    longer_tree_scope: &'static str,
}

fn rounded_trees(counts: &mut Counter) -> Trees {
    let mut configurations: Vec<Query> = Vec::new();
    for h in [3u64, 4, 16] {
        for n in [8u64, 16, 32, 64, 128] {
            for t in [2i64, 4, 8, 16, 24, 32] {
                if n > h {
                    configurations.push((h, t, n));
                }
            }
        }
    }
    let queries = collect_queries(&configurations);
    let (values, census) = actual_prefix_values(&queries, counts);
    let mut cache = HashMap::new();
    let records: Vec<TreeRow> = configurations
        .iter()
        .map(|&(h, t, n)| forward_tree(h, t, n, &values, counts, &mut cache))
        .collect();
    let mut longer = Vec::new();
    for t in [8i64, 16, 24, 32, 40, 48, 56, 64] {
        let [size, steps, loss, probability, boundary, endpoint_potential] = recursive_tree(4, t, 64, &mut cache);
        assert!(&size + &loss == fi(64));
        assert!(steps <= fi(8) * (potential(64) - &endpoint_potential));
        assert!(boundary >= fr(3, 8) * &size - fi(4));
        assert!((&boundary - leading_coefficient(t) * fi(64)).abs() <= fi(4 + 1 + 6 * bits_u(64)));
        longer.push(LongerRow {
            floor: 4,
            clock: t,
            initial_cutoff: 64,
            clock_boundary_probability: pair(&probability),
            terminal_cutoff_mean: pair(&size),
            terminal_tail_mean: pair(&boundary),
        });
        counts.add("longer_arithmetic_cutoff_tree_checks", 1);
    }
    Trees {
        actual_prefix_census: census,
        rows: records,
        longer_cutoff_trees: longer,
        memoized_exact_cutoff_states: cache.len(),
        longer_tree_scope: "Cutoff averaging and proved clock-zero/one arithmetic only; no census of long Collatz trajectories at the largest leaf cutoffs.",
    }
}

#[derive(Serialize)]
struct TiltRow {
    initial_cutoff: u64,
    floor: u64,
    clock: i64,
    fair_clock_boundary_probability: Pair,
    size_tilted_clock_boundary_probability: Pair,
    terminal_cutoff_mean: Pair,
}

#[derive(Serialize)]
struct Tilt {
    rows: Vec<TiltRow>,
    fair_branch_probabilities: [[u64; 2]; 2],
    tilted_branch_probabilities: [[u64; 2]; 2],
    scope: &'static str,
}

fn ideal_tilt(counts: &mut Counter) -> Tilt {
    let mut rows = Vec::new();
    for level in [4u32, 8, 16] {
        let initial = 1u64 << level;
        for clock in [32i64, 64, 128, 256] {
            let mut frontier: BTreeMap<i64, BigInt> = BTreeMap::new();
            frontier.insert(0, BigInt::one());
            let (mut fair_clock, mut tilted_clock, mut terminal_size) =
                (Fraction::zero(), Fraction::zero(), Fraction::zero());
            for depth in 0..=clock {
                let mut following: BTreeMap<i64, BigInt> = BTreeMap::new();
                let two_d = BigInt::one() << usize::try_from(depth).unwrap();
                let four_d = BigInt::one() << usize::try_from(2 * depth).unwrap();
                for (&upper_count, amount) in &frontier {
                    let power = BigInt::from(3u32).pow(u32::try_from(upper_count).unwrap());
                    let current = Fraction::new(BigInt::from(initial) * &power, two_d.clone());
                    let remaining = clock - depth - upper_count;
                    let fair = Fraction::new(amount.clone(), two_d.clone());
                    let tilted = Fraction::new(amount * &power, four_d.clone());
                    assert!(&fair * &current == fi(initial) * &tilted);
                    if current <= fi(1) || remaining <= 1 {
                        terminal_size += &fair * &current;
                        if current > fi(1) {
                            fair_clock += &fair;
                            tilted_clock += &tilted;
                        }
                    } else {
                        *following.entry(upper_count).or_insert_with(BigInt::zero) += amount;
                        *following.entry(upper_count + 1).or_insert_with(BigInt::zero) += amount;
                    }
                    counts.add("ideal_exact_tilted_state_checks", 1);
                }
                frontier = following;
                if frontier.is_empty() {
                    break;
                }
            }
            assert!(frontier.is_empty() && terminal_size == fi(initial));
            assert!(tilted_clock >= fi(1) - fr(1, initial));
            rows.push(TiltRow {
                initial_cutoff: initial,
                floor: 1,
                clock,
                fair_clock_boundary_probability: pair(&fair_clock),
                size_tilted_clock_boundary_probability: pair(&tilted_clock),
                terminal_cutoff_mean: pair(&terminal_size),
            });
        }
    }
    Tilt {
        rows,
        fair_branch_probabilities: [[1, 2], [1, 2]],
        tilted_branch_probabilities: [[1, 4], [3, 4]],
        scope: "Ideal unrounded real cutoff chain, not actual Collatz or the rounded integer chain; exact rational change-of-measure checks.",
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
    let path = env::temp_dir().join(format!("collatz-linear-boundary-{suffix}"));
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
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: PyFloat,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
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
        if let Some((_, theorems)) = THEOREMS.iter().find(|(s, _)| *s == stem) {
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = theorems.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == theorems.len());
        }
        for (_, axioms) in &roots {
            assert!(axioms
                .split(',')
                .map(str::trim)
                .filter(|a| !a.is_empty())
                .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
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
    status: &'static str,
    counts: &'a Counter,
    dyadic_potential: &'a Dyadic,
    closed_collatz_witness: &'a Closed,
    boundary_profile_and_finite_parity: &'a Profile,
    rounded_cutoff_trees: &'a Trees,
    ideal_size_tilt: &'a Tilt,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counter,
    kernel_scope: &'static str,
    written_scope: [&'static str; 5],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Counter,
    closed_witness: &'a Closed,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut prior_counts: Vec<(String, usize)> = Vec::new();
    for path in PRIORS {
        let prior: Value = serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap();
        assert!(prior["status"] == "passed");
        let hashes = prior["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(*expected == digest(&root(filename)).as_str(), "{filename}");
        }
        prior_counts.push((path.to_owned(), hashes.len()));
    }
    let shown: Vec<String> = prior_counts.iter().map(|(k, v)| format!("'{k}': {v}")).collect();
    println!("Authenticated prior manifests: {{{}}}", shown.join(", "));
    let (version, builds) = build();
    let mut counts = Counter::new();
    let dyadic = dyadic_checks(&mut counts);
    let closed = short_and_certificate_checks(&mut counts);
    let profile = profile_and_parity_checks(&mut counts);
    println!("Dyadic potential and independent certificate checks passed.");
    let trees = rounded_trees(&mut counts);
    println!("Exact rounded cutoff trees and actual signed recurrence checks passed.");
    let tilted = ideal_tilt(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: &counts,
        dyadic_potential: &dyadic,
        closed_collatz_witness: &closed,
        boundary_profile_and_finite_parity: &profile,
        rounded_cutoff_trees: &trees,
        ideal_size_tilt: &tilted,
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([SELF_PATH, "docs/MINIMUM-LINEAR-BOUNDARY.md"].map(str::to_owned));
    files.extend(PRIORS.map(str::to_owned));
    let mut written: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    written.sort();
    files.extend(written);
    let kernel_roots: usize = THEOREMS.iter().map(|(_, t)| t.len()).sum();
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: kernel_roots,
        prior_hashes_validated: Ordered(prior_counts),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Three-step binary-rank drift and a rational occupation potential; exact clock-stopped unrolling and size balance; a linear terminal lower bound for actual prefix-minimum means at every clock; literal edge certificates for sources 1..256, their all-later-clock floor bound, and the resulting necessary negative signed residual occupation.",
        written_scope: [
            "Almost-sure auxiliary cutoff absorption follows from the finite occupation bound, but its linear terminal size is not uniformly integrable.",
            "The ideal size change of measure reverses logarithmic drift; rounded cutoffs instead give a substochastic size-weighted kernel.",
            "Uniformly in finite clock, the boundary is [3/7+(-3/4)^T/14]*N with absolute error at most H+1+6*bits(N).",
            "An elementary finite-parity majorant with rational contraction 29/30 proves F_T(N)/N -> 0 for every clock function T(N) -> infinity, and therefore the signed occupation divided by N tends to -3/7 at a fixed floor.",
            "The same elementary estimate gives sublinearity for the actual global-minimum mean, so its clockless boundary vanishes without an analytic mixing premise.",
        ],
        external_dependency: "None for the new arguments. Elementary finite-parity counting uses the existing exact affine identity, freshly rebuilt here; the population and limit assembly remains written. Earlier analytic mixing is context only.",
        finite_scope_limit: "Python uses exact integers and rational probabilities. Large rational outputs have explicitly tagged outward rational enclosures and exact binary digests. The ideal chain is separate. Its largest leaf values and large dyadic drift tests are arithmetic, not orbit censuses. Only the supplied finite literal paths are kernel-certified as a population calculation.",
        not_proved: [
            "A signed residual estimate implying the all-cutoff linear-tail budget.",
            "Any uniform first-moment tail bound, vanishing nonconvergent mass or full Collatz.",
            "That a global-minimum boundary remains large; its treatment is explicitly different.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots, counts: &counts, closed_witness: &closed }));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_literal_of_lists_is_parsed() {
        assert_eq!(parse_paths("[\n  [1, 22],\n  [],\n  [3]\n]"), vec![vec![1, 22], vec![], vec![3]]);
    }

    #[test]
    fn short_means_are_exact() {
        assert!(short_mean(0, 0, 4) == fr(5, 2));
        assert!(short_mean(4, 1, 4) == Fraction::zero());
    }

    #[test]
    fn a_small_fraction_is_a_plain_pair() {
        assert_eq!(serde_json::to_string(&pair(&fr(3, 4))).unwrap(), "[3,4]");
    }
}
