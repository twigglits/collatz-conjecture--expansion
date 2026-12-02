//! The items `complete_pair` and `PRECISION` of `verify_annulus_time_budgets.py`, which the scripts
//! `verify_gradient_clock_obstruction.py` and `verify_signed_arrival_windows.py` imported from it.
#![allow(dead_code)]

use collatz_search::python_dict::Counter;
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// The denominator `2^96` of the integer enclosures of all-time costs.
pub const PRECISION: u128 = 1 << 96;

/// The exact rational sums of one pair, computed only when asked for.
pub struct ExactValues {
    /// The exact all-time energy.
    pub energy: Fraction,
    /// The exact all-time reversed negative cost.
    pub reversed_negative: Fraction,
}

/// What `complete_pair` returns: integer enclosures `[lower, upper]` in units of `1/PRECISION`.
pub struct Cell {
    /// Enclosure of the all-time energy.
    pub energy: [BigInt; 2],
    /// Enclosure of the all-time reversed negative cost.
    pub negative: [BigInt; 2],
    /// Enclosure of the parent-loss charge at clock `first`.
    pub charge: [BigInt; 2],
    /// The clock from which the known-cycle tail starts.
    pub tail_clock: usize,
    /// The data `(x, y, a, b)` at clock `first`.
    pub first_data: (BigInt, BigInt, u64, u64),
    /// The exact sums, present when `exact` was requested.
    pub exact: Option<ExactValues>,
}

/// `divmod(top, bottom)` for a positive `bottom`, rounding toward minus infinity as Python does.
fn floor_divmod(top: &BigInt, bottom: &BigInt) -> (BigInt, BigInt) {
    let (mut q, mut r) = (top / bottom, top % bottom);
    if r.is_negative() {
        q -= 1;
        r += bottom;
    }
    (q, r)
}

fn add_ratio(acc: &mut [BigInt; 2], numerator: &BigInt, denominator: &BigInt) {
    let (q, r) = floor_divmod(&(BigInt::from(PRECISION) * numerator), denominator);
    acc[1] += &q + u32::from(!r.is_zero());
    acc[0] += q;
}

fn step(n: &BigInt) -> BigInt {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1usize } else { n >> 1usize }
}

/// `(scale^2 delta^2, negative part, denominator)` of the current pair.
fn costs(p: &BigInt, q: &BigInt, x: &BigInt, y: &BigInt, t: usize, scale: &BigInt, reversed: bool) -> (BigInt, BigInt, BigInt) {
    let delta = p * y - q * x;
    let denominator = (BigInt::one() << (2 * t)) * x * x * y * y;
    let negative = if reversed && delta.is_positive() { scale * scale * p * &delta * y } else { BigInt::zero() };
    (scale * scale * &delta * &delta, negative, denominator)
}

/// All-future-time costs of the pair `(x, y)`, which must enter `{1, 2}`; it panics where Python asserts.
pub fn complete_pair(x: &BigInt, y: &BigInt, scale: &BigInt, first: usize, child_count: u32, counts: &mut Counter, exact: bool) -> Cell {
    let (mut x, mut y) = (x.clone(), y.clone());
    let (mut a, mut b) = (0u64, u64::from(child_count));
    let (mut p, mut q) = (BigInt::one(), BigInt::from(3).pow(child_count));
    let mut t = 0usize;
    let mut reversed = false;
    let zero2 = || [BigInt::zero(), BigInt::zero()];
    let (mut energy, mut negative, mut charge) = (zero2(), zero2(), zero2());
    let (mut exact_energy, mut exact_negative) = (Fraction::zero(), Fraction::zero());
    let mut cycle_seen: Option<usize> = None;
    let mut first_data = None;
    loop {
        if x <= BigInt::from(2) && y <= BigInt::from(2) && cycle_seen.is_none() {
            assert!(x >= BigInt::one() && y >= BigInt::one());
            cycle_seen = Some(t);
        }
        if t == first {
            first_data = Some((x.clone(), y.clone(), a, b));
            let big = Fraction::new(scale * &p, (BigInt::one() << t) * &x);
            let small = Fraction::new(scale * &p, (BigInt::one() << t) * (&x + 1));
            let budget = Fraction::from(3) * big + Fraction::from(2) * small;
            add_ratio(&mut charge, budget.numerator(), budget.denominator());
        }
        if let Some(c) = cycle_seen {
            if t >= first.max(c + 2) {
                break;
            }
        }
        if t >= first {
            let (en, neg, den) = costs(&p, &q, &x, &y, t, scale, reversed);
            add_ratio(&mut energy, &en, &den);
            add_ratio(&mut negative, &neg, &den);
            if exact {
                exact_energy += Fraction::new(en, den.clone());
                exact_negative += Fraction::new(neg, den);
            }
            counts.add("exact_precycle_cost_terms", 1);
        }
        let (px, py) = (u32::from(x.bit(0)), u32::from(y.bit(0)));
        a += u64::from(px);
        b += u64::from(py);
        p *= BigInt::from(3).pow(px);
        q *= BigInt::from(3).pow(py);
        x = step(&x);
        y = step(&y);
        t += 1;
        reversed |= a > b;
        assert!(t < 10000, "No cycle entry certified within the finite verifier limit.");
    }
    let tail_clock = t;
    let mut tail: Vec<(Fraction, Fraction)> = Vec::new();
    let old_flag = reversed;
    for _ in 0..4 {
        assert!((x == BigInt::one() || x == BigInt::from(2)) && (y == BigInt::one() || y == BigInt::from(2)));
        let (en, neg, den) = costs(&p, &q, &x, &y, t, scale, reversed);
        tail.push((Fraction::new(en, den.clone()), Fraction::new(neg, den)));
        let (px, py) = (u32::from(x.bit(0)), u32::from(y.bit(0)));
        a += u64::from(px);
        b += u64::from(py);
        p *= BigInt::from(3).pow(px);
        q *= BigInt::from(3).pow(py);
        x = step(&x);
        y = step(&y);
        t += 1;
        reversed |= a > b;
        assert!(reversed == old_flag);
    }
    for j in 0..2 {
        assert!(Fraction::from(16) * &tail[j + 2].0 == Fraction::from(9) * &tail[j].0);
        counts.add("exact_cycle_tail_ratio_checks", 1);
        assert!(Fraction::from(16) * &tail[j + 2].1 == Fraction::from(9) * &tail[j].1);
        counts.add("exact_cycle_tail_ratio_checks", 1);
    }
    let sixteen_sevenths = Fraction::new(16, 7);
    let tail_energy = &sixteen_sevenths * (&tail[0].0 + &tail[1].0);
    let tail_negative = &sixteen_sevenths * (&tail[0].1 + &tail[1].1);
    add_ratio(&mut energy, tail_energy.numerator(), tail_energy.denominator());
    add_ratio(&mut negative, tail_negative.numerator(), tail_negative.denominator());
    let mut exact_values = None;
    if exact {
        exact_energy += tail_energy;
        exact_negative += tail_negative;
        let precision = BigInt::from(PRECISION);
        assert!(Fraction::new(energy[0].clone(), precision.clone()) <= exact_energy
            && exact_energy <= Fraction::new(energy[1].clone(), precision.clone()));
        assert!(Fraction::new(negative[0].clone(), precision.clone()) <= exact_negative
            && exact_negative <= Fraction::new(negative[1].clone(), precision));
        exact_values = Some(ExactValues { energy: exact_energy, reversed_negative: exact_negative });
        counts.add("independent_full_rational_sums", 1);
    }
    counts.add("pairs_with_certified_known_cycle_entry", 1);
    Cell {
        energy, negative, charge, tail_clock,
        first_data: first_data.expect("clock `first` is reached"),
        exact: exact_values,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    /// Values recorded from `verify_annulus_time_budgets.complete_pair` in Python.
    #[test]
    fn complete_pair_matches_python() {
        // (x, y, scale, first, child_count, tail_clock, first_data, energy, negative, charge, exact)
        let cases: [(i64, i64, i64, usize, u32, usize, (i64, i64, u64, u64), [&str; 2], [&str; 2], [&str; 2], [(i64, i64); 2], u64); 3] = [
            (1, 5, 1, 0, 1, 5, (1, 5, 0, 1),
             ["18247236179066505252013091061", "18247236179066505252013091062"], ["0", "0"],
             ["316912650057057350374175801344", "316912650057057350374175801344"], [(737, 3200), (0, 1)], 5),
            (37, 113, 32, 5, 1, 16, (11, 32, 2, 3),
             ["41412402631799899128481411895", "41412402631799899128481411903"],
             ["101945807765023947701684635659", "101945807765023947701684635661"],
             ["313311369942772607756287439965", "313311369942772607756287439966"],
             [(283418847729477, 542222935654400), (59029317, 45875200)], 11),
            (17, 16, 9, 0, 0, 10, (17, 16, 0, 0),
             ["18382492734614896444093935804", "18382492734614896444093935811"],
             ["45309247895566198978526504737", "45309247895566198978526504739"],
             ["205061126507507697300937283222", "205061126507507697300937283223"],
             [(259930559493, 1120295321600), (6558813, 11468800)], 10),
        ];
        for (x, y, scale, first, children, tail, data, energy, negative, charge, exact, terms) in cases {
            let mut counts = Counter::new();
            let cell = complete_pair(&BigInt::from(x), &BigInt::from(y), &BigInt::from(scale), first, children, &mut counts, true);
            assert_eq!(cell.tail_clock, tail);
            assert_eq!(cell.first_data, (BigInt::from(data.0), BigInt::from(data.1), data.2, data.3));
            assert_eq!(cell.energy, energy.map(|s| big(s)));
            assert_eq!(cell.negative, negative.map(|s| big(s)));
            assert_eq!(cell.charge, charge.map(|s| big(s)));
            let values = cell.exact.unwrap();
            assert_eq!(values.energy, Fraction::new(exact[0].0, exact[0].1));
            assert_eq!(values.reversed_negative, Fraction::new(exact[1].0, exact[1].1));
            assert_eq!(counts.get("exact_precycle_cost_terms"), terms);
            assert_eq!(counts.get("exact_cycle_tail_ratio_checks"), 4);
            assert_eq!(counts.get("pairs_with_certified_known_cycle_entry"), 1);
        }
    }
}
