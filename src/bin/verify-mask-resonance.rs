//! Independent integer replay of the finite mask-resonance cover.

#[path = "../mask_replay.rs"]
mod mask_replay;

use mask_replay::{catalog, gcd_big, json_integer, pow2, pow3, print_report, require};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::Serialize;
use serde_json::Number;
use std::time::Instant;

const BITS: usize = 8192;
const TERMS: usize = 4096;
const FIRST: usize = 1 << 21;

fn dyadic_log_floor(q: u8) -> BigUint {
    let scaled_two = pow2(BITS + 1);
    let mut power = BigUint::from(q);
    let mut total = BigUint::zero();
    for j in 0..TERMS {
        total += &scaled_two / (&power * (2 * j + 1));
        power *= q * q;
    }
    let tail_denominator = BigUint::from(q).pow((2 * TERMS - 1) as u32)
        * (q * q - 1) * (2 * TERMS + 1);
    require(scaled_two < tail_denominator, &format!("scaled series tail for q={q}"));
    total
}

fn choose_window(start: &BigUint) -> usize {
    let mut m = 4 * usize::try_from(start.bits()).expect("bit length fits usize");
    while m > 0 && &catalog(m) >= start {
        m -= 1;
    }
    m
}

// Only nonnegative ratios are used. Reduce the log enclosures once; the
// reciprocal followed by Euclidean remainder preserves coprimality.
#[derive(Clone)]
struct Ratio(BigUint, BigUint);

impl Ratio {
    fn reduced(n: BigUint, d: BigUint) -> Self {
        let g = gcd_big(n.clone(), d.clone());
        Self(n / &g, d / g)
    }

    fn less_than(&self, rhs: &Self) -> bool {
        &self.0 * &rhs.1 < &rhs.0 * &self.1
    }
}

#[derive(Serialize)]
struct Interval {
    first: &'static str,
    last_inclusive: &'static str,
}

#[derive(Serialize)]
struct Report {
    all_exact_checks_passed: bool,
    denominator_interval: Interval,
    dyadic_bits: usize,
    series_terms_per_logarithm: usize,
    common_continued_fraction_terms: usize,
    candidate_terms_consumed: usize,
    accepted_cover_rows: usize,
    skipped_initial_brackets: usize,
    first_window: Option<usize>,
    last_window: Option<usize>,
    minimum_gap_margin_floor: Number,
    seconds: f64,
    scope: &'static str,
}

fn replay() -> Report {
    let tick = Instant::now();
    let log_two = dyadic_log_floor(3);
    let log_three = dyadic_log_floor(2);
    require(!log_two.is_zero() && !log_three.is_zero(), "positive logarithm floors");
    let lower = Ratio::reduced(log_two.clone(), &log_three + (TERMS + 1));
    let upper = Ratio::reduced(log_two + (TERMS + 1), log_three);
    require(lower.less_than(&upper), "ordered ratio enclosure");

    let (mut lo, mut hi) = (lower.clone(), upper.clone());
    let mut coefficients = Vec::new();
    loop {
        let q = &lo.0 / &lo.1;
        if q != &hi.0 / &hi.1 {
            break;
        }
        let lo_remainder = lo.0 % &lo.1;
        let hi_remainder = hi.0 % &hi.1;
        coefficients.push(q);
        require(!lo_remainder.is_zero() && !hi_remainder.is_zero(), "nonzero continued-fraction remainders");
        (lo, hi) = (Ratio(hi.1, hi_remainder), Ratio(lo.1, lo_remainder));
        require(coefficients.len() <= 5000, "continued-fraction generation limit");
    }
    require(coefficients[0].is_zero(), "initial continued-fraction coefficient");

    let (mut a, mut b, mut c, mut d) = (BigUint::zero(), BigUint::one(), BigUint::one(), BigUint::zero());
    let mut start = BigUint::from(FIRST);
    let stop = BigUint::from(10_u8).pow(1000) + 1_u8;
    let (mut rows, mut skipped, mut consumed) = (0, 0, 1);
    let (mut first_window, mut last_window) = (None, None);
    let mut smallest_margin: Option<Ratio> = None;
    for (index, q) in coefficients[1..].iter().enumerate() {
        consumed = index + 2;
        if index % 2 == 0 {
            c += q * &a;
            d += q * &b;
        } else {
            a += q * &c;
            b += q * &d;
        }
        let sum = &b + &d;
        let end = (&stop).min(&sum);
        if end <= &start {
            skipped += 1;
            continue;
        }
        let m = choose_window(&start);
        require(catalog(m) < start, "catalog shorter than covered periods");
        require(!b.is_zero() && !d.is_zero(), "positive Farey denominators");
        require(&b * &c == &a * &d + 1_u8, "Farey determinant");
        require(&upper.0 * &d < &c * &upper.1, "upper enclosure");
        let lhs = &lower.0 * &b;
        let rhs = &a * &lower.1;
        require(lhs > rhs, "positive lower gap before subtraction");
        let margin = Ratio((lhs - rhs) << m, &lower.1 * &b * 4_u8);
        require(margin.0 > margin.1, "separation exceeds the cycle's allowed gap");
        require(&start < end && end <= &sum, "nonempty covered interval");
        first_window.get_or_insert(m);
        last_window = Some(m);
        if smallest_margin.as_ref().is_none_or(|previous| margin.less_than(previous)) {
            smallest_margin = Some(margin);
        }
        rows += 1;
        start = end.clone();
        if start == stop {
            break;
        }
    }
    require(start == stop, "complete denominator coverage through the endpoint");
    require(pow3(101) > pow2(160), "catalog slope constant");
    require(BigUint::from(32_u32 * (3 * 64 + 7)).pow(80) < pow2(17 * 64), "cubic-bound base case");
    require(BigUint::from(17_u8).pow(80) < pow2(337), "cubic-bound induction constant");
    let Ratio(min_num, min_den) = smallest_margin.expect("nonempty cover");
    Report {
        all_exact_checks_passed: true,
        denominator_interval: Interval { first: "2^21", last_inclusive: "10^1000" },
        dyadic_bits: BITS,
        series_terms_per_logarithm: TERMS,
        common_continued_fraction_terms: coefficients.len(),
        candidate_terms_consumed: consumed,
        accepted_cover_rows: rows,
        skipped_initial_brackets: skipped,
        first_window,
        last_window,
        minimum_gap_margin_floor: json_integer(&(min_num / min_den)),
        seconds: tick.elapsed().as_secs_f64(),
        scope: "Independent finite integer replay; real logarithm bounds and the application to all masks are written proofs.",
    }
}

fn main() {
    // Like the Python entry point, trailing arguments are ignored.
    print_report(&replay());
}
