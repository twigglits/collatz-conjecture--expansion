//! Exact constants and finite sanity checks for the written mask-span proof.

#[path = "../mask_replay.rs"]
mod mask_replay;

use mask_replay::{gcd, gcd_big, json_integer, mechanical_word, numerator, pow2, pow3, print_report, require};
use num_bigint::BigUint;
use num_traits::Zero;
use serde::Serialize;
use serde_json::Number;
use std::collections::BTreeSet;
use std::time::Instant;

const Q: usize = 1054;
const P: usize = 665;
const WIDTH_NUM: usize = 185001;
const WIDTH_DEN: usize = 1_000_000;
const EPSILON_DEN: usize = 10_000_000;
// A common denominator for all seven slopes, WIDTH, and EPSILON.
// Even j*UNIT for every j in a Q-block fits in i64.
const UNIT: i64 = Q as i64 * 6 * EPSILON_DEN as i64;
const WIDTH: i64 = WIDTH_NUM as i64 * (UNIT / WIDTH_DEN as i64);
const EPSILON: i64 = UNIT / EPSILON_DEN as i64;

fn circle_maximum(slope: i64) -> usize {
    let mut points: Vec<_> = (0..Q as i64).map(|j| (j * slope) % UNIT).collect();
    points.sort_unstable();
    require(points.windows(2).all(|w| w[0] != w[1]), "distinct points at the checked slope");
    let mut doubled = points.clone();
    doubled.extend(points.iter().map(|p| p + UNIT));
    let (mut end, mut largest) = (0, 0);
    for start in 0..Q {
        end = end.max(start);
        while end < start + Q && doubled[end] - doubled[start] < WIDTH {
            end += 1;
        }
        largest = largest.max(end - start);
    }
    largest
}

fn phase_patterns(slope: i64, length: usize) -> usize {
    let offsets: Vec<_> = (0..length as i64).map(|j| (j * slope) % UNIT).collect();
    let boundaries: Vec<_> = offsets.iter()
        .flat_map(|&p| [(-p).rem_euclid(UNIT), (UNIT - WIDTH - p).rem_euclid(UNIT)])
        .collect::<BTreeSet<_>>().into_iter().collect();
    // Use denominator 2*UNIT to keep every midpoint exact.
    let mut phases: Vec<_> = boundaries.iter().map(|p| 2 * p).collect();
    for (i, left) in boundaries.iter().enumerate() {
        let right = boundaries.get(i + 1).copied().unwrap_or(boundaries[0] + UNIT);
        phases.push((left + right) % (2 * UNIT));
    }
    let patterns: BTreeSet<Vec<bool>> = phases.iter().map(|theta| {
        offsets.iter().map(|p| (theta + 2 * p) % (2 * UNIT) >= 2 * (UNIT - WIDTH)).collect()
    }).collect();
    require(patterns.len() <= 2 * length, "two endpoints per phase coordinate");
    patterns.len()
}

#[derive(Serialize)]
struct RationalExample {
    odd_count: usize,
    shortcut_count: usize,
    omitted_indices_divisible_by_three: bool,
    selected_edits: usize,
    span_times_million_floor: Number,
    nonintegral: bool,
}

fn rational_mask(k: usize, n: usize, omit_thirds: bool) -> RationalExample {
    let base = mechanical_word(k, n);
    let layers: Vec<_> = (0..k).map(|i| usize::from(
        i > 0 && base[i - 1] == 2 && base[i] == 1 && 50 * (i * n % k) <= 9 * n
            && (!omit_thirds || i % 3 != 0)
    )).collect();
    let actual: Vec<_> = (0..k).map(|i| base[i] + layers[i] - layers[(i + 1) % k]).collect();
    require(actual.iter().all(|&h| h == 1 || h == 2), "positive mask exponents");
    require(actual.iter().sum::<usize>() == n && gcd(k, n) == 1, "counts and primitivity");
    let (two_n, three_k) = (pow2(n), pow3(k));
    require(pow2(n - 1) < three_k && three_k < two_n, "critical count pair");
    let numerator = numerator(&actual);
    let denominator = two_n - three_k;
    let mut state = numerator.clone();
    let mut states = Vec::with_capacity(k);
    for h in actual {
        let next_scaled = &state * 3_u8 + &denominator;
        states.push(state);
        require((&next_scaled % (1_u8 << h)).is_zero(), "exact cyclic numerator edge");
        state = next_scaled >> h;
    }
    require(state == numerator, "rational cycle closure");
    let minimum = states.iter().min().expect("nonempty cycle");
    let maximum = states.iter().max().expect("nonempty cycle");
    require(minimum == &numerator, "minimum cut in the rational example");
    require(20_u8 * maximum < 49_u8 * minimum, "rational span below 2.45");
    require(!(&numerator % denominator).is_zero(), "nonintegral rational example");

    let folded: Vec<_> = states.iter().zip(&layers).map(|(state, &layer)| (2 - layer) * state).collect();
    let mut ranked: Vec<_> = (0..k).collect();
    ranked.sort_by_key(|i| i * n % k);
    require(ranked.windows(2).all(|w| folded[w[0]] < folded[w[1]]), "folded rank order");
    let (mut p3, mut p2) = (pow3(0), pow2(0));
    for i in 0..k {
        let (left, right) = (&p3 * &folded[0], &p2 * &folded[i]);
        require(left <= right, "folded positive-forcing prefix");
        let phase_num = ((i * n / k) * k) % n;
        if i > 0 {
            require(left < right, "strict interior folded prefix");
            require(phase_num == n - i * n % k, "edit-boundary phase identity");
        }
        if layers[i] != 0 {
            require(phase_num as u64 * WIDTH_DEN as u64 >= (WIDTH_DEN - WIDTH_NUM) as u64 * n as u64,
                "selected center in the allowed phase interval");
        }
        p3 *= 3_u8;
        p2 <<= base[i];
    }
    RationalExample {
        odd_count: k,
        shortcut_count: n,
        omitted_indices_divisible_by_three: omit_thirds,
        selected_edits: layers.iter().sum(),
        span_times_million_floor: json_integer(&(1_000_000_u32 * maximum / minimum)),
        nonintegral: true,
    }
}

#[derive(Serialize)]
struct Report {
    all_exact_checks_passed: bool,
    grid_length: usize,
    allowed_centers_per_grid_block: usize,
    enlarged_arc_times_grid: String,
    finite_slope_examples: usize,
    all_phase_maxima_at_these_slopes: Vec<usize>,
    pattern_window_lengths: [usize; 5],
    all_boundary_and_cell_pattern_counts: Vec<Vec<usize>>,
    rational_examples: Vec<RationalExample>,
    seconds: f64,
    scope: &'static str,
}

fn replay() -> Report {
    let started = Instant::now();
    require(BigUint::from(49_u8).pow(200) < BigUint::from(40_u8).pow(200) * pow3(37), "span logarithm comparison");
    require(pow3(15601) < pow2(24727), "lower rotation-slope comparison");
    require(pow2(Q) < pow3(P), "upper rotation-slope comparison");
    // grid - lower is the following numerator over Q*24727.
    let slope_gap_num = P as i64 * 24727 - 15601 * Q as i64;
    let slope_gap_den = Q as i64 * 24727;
    require(slope_gap_num == 1, "Farey determinant");
    require(slope_gap_num * 100_000_000 + slope_gap_den < 10 * slope_gap_den, "slope padding");
    require(gcd(P, Q) == 1, "permutation of the comparison grid");
    let enlarged = WIDTH + 2 * Q as i64 * EPSILON;
    let enlarged_times_q = Q as i64 * enlarged;
    require(enlarged < UNIT && enlarged_times_q < 196 * UNIT, "uniform grid arc cap");
    require(196 * 16 < 3 * Q, "catalog exponent");
    require(72_u64 * 12000_u64.pow(2) < 1_u64 << 34, "polynomial cutoff");
    let (coefficient_exponent, polynomial_exponent, cutoff) = (197, 34, 300);
    require(coefficient_exponent + polynomial_exponent < cutoff && 40 * cutoff == 12000, "cutoff gap");
    require(pow2(12000) < BigUint::from(10_u8).pow(4000), "overlap with the finite cover");

    let slopes: Vec<_> = (0..=6).map(|j| P as i64 * (UNIT / Q as i64) - EPSILON * j / 6).collect();
    let maxima: Vec<_> = slopes.iter().copied().map(circle_maximum).collect();
    require(maxima.iter().all(|&count| count <= 196), "finite circle-count sanity");
    let lengths = [1, 2, 3, 17, 65];
    let pattern_counts = slopes.iter().map(|&slope| lengths.iter().map(|&length| phase_patterns(slope, length)).collect()).collect();
    let examples = [(306, 485), (2966, 4701)].into_iter()
        .flat_map(|(k, n)| [false, true].map(|sparse| rational_mask(k, n, sparse))).collect();
    let en = BigUint::from(enlarged_times_q as u64);
    let ed = BigUint::from(UNIT as u64);
    let g = gcd_big(en.clone(), ed.clone());
    Report {
        all_exact_checks_passed: true,
        grid_length: Q,
        allowed_centers_per_grid_block: 196,
        enlarged_arc_times_grid: format!("{}/{}", en / &g, ed / g),
        finite_slope_examples: slopes.len(),
        all_phase_maxima_at_these_slopes: maxima,
        pattern_window_lengths: lengths,
        all_boundary_and_cell_pattern_counts: pattern_counts,
        rational_examples: examples,
        seconds: started.elapsed().as_secs_f64(),
        scope: "Exact constants and finite sanity checks. The uniform circle argument, factor catalog, and all-period integer-cycle span theorem remain written proofs. Rational examples are nonintegral.",
    }
}

fn main() {
    // Like the Python entry point, trailing arguments are ignored.
    print_report(&replay());
}
