//! Items of `verify_return_slope_occupation.py` that other verifiers imported
//! (`verify_all_return_lower_energy.py`, `verify_lower_return_clock_moments.py`,
//! `verify_lower_return_energy.py`, `verify_return_ancestral_overlap.py`): `LOG_PRECISION`,
//! `LN2_LO`, `LN2_HI`, `log2_bounds`, `step` and `v2`.
#![allow(dead_code)]

use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed};
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::OnceLock;

/// `LOG_PRECISION = 1 << 40`.
pub fn log_precision() -> BigInt {
    BigInt::one() << 40usize
}

/// `log_series(x, terms)`: a pair enclosing `ln(x)` for `1 <= x <= 2` by the positive atanh series.
fn log_series(x: &Fraction, terms: u32) -> (Fraction, Fraction) {
    assert!(*x >= Fraction::one() && *x <= Fraction::from_int(2));
    let z = (x - Fraction::one()) / (x + Fraction::one());
    let mut sum = Fraction::zero();
    for j in 0..i64::from(terms) {
        sum += z.pow(2 * j + 1) / Fraction::from_int(2 * j + 1);
    }
    let lo = Fraction::from_int(2) * sum;
    let t = i64::from(terms);
    let tail = Fraction::from_int(2) * z.pow(2 * t + 1)
        / (Fraction::from_int(2 * t + 1) * (Fraction::one() - &z * &z));
    let hi = &lo + tail;
    (lo, hi)
}

fn ln2() -> &'static (Fraction, Fraction) {
    static LN2: OnceLock<(Fraction, Fraction)> = OnceLock::new();
    LN2.get_or_init(|| log_series(&Fraction::from_int(2), 32))
}

/// `LN2_LO`, the lower enclosure of `ln 2` from the 32-term atanh series.
pub fn ln2_lo() -> Fraction {
    ln2().0.clone()
}

/// `LN2_HI`, the upper enclosure of `ln 2` (lower value plus the geometric remainder).
pub fn ln2_hi() -> Fraction {
    ln2().1.clone()
}

thread_local! {
    static CACHE: RefCell<HashMap<BigInt, (BigInt, BigInt)>> = RefCell::new(HashMap::new());
}

/// `log2_bounds(n)`: integers `(lower, upper)` enclosing `log2(n) * LOG_PRECISION`, for `n >= 1`.
pub fn log2_bounds(n: &BigInt) -> (BigInt, BigInt) {
    if let Some(hit) = CACHE.with(|c| c.borrow().get(n).cloned()) {
        return hit;
    }
    assert!(*n >= BigInt::one());
    let e = n.bits() - 1;
    let p = log_precision();
    let power = BigInt::one() << usize::try_from(e).expect("exponent fits");
    let result = if *n == power {
        let v = BigInt::from(e) * &p;
        (v.clone(), v)
    } else {
        let (lo, hi) = log_series(&Fraction::new(n.clone(), power), 32);
        let lower = (Fraction::from_int(e) + lo / ln2_hi()) * Fraction::from_int(p.clone());
        let upper = (Fraction::from_int(e) + hi / ln2_lo()) * Fraction::from_int(p);
        (lower.floor(), upper.ceil())
    };
    CACHE.with(|c| c.borrow_mut().insert(n.clone(), result.clone()));
    result
}

/// `step(n)`: `(3n+1)/2` for odd `n`, otherwise `n/2` (exact, floor division).
pub fn step(n: &BigInt) -> BigInt {
    if n.magnitude().bit(0) { (n * 3 + 1) >> 1usize } else { n >> 1usize }
}

/// `v2(n)`: the exponent of two in the positive integer `n`.
pub fn v2(n: &BigInt) -> u64 {
    assert!(n.is_positive());
    n.trailing_zeros().expect("n is not zero")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(n: u64) -> BigInt {
        BigInt::from(n)
    }

    fn big(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    #[test]
    fn ln2_matches_python() {
        let lo = "4885160137407771253400601118182930934216597868939146496/7047796304186638645984520552020312648059671845278255225";
        let hi = "19540640549631085013602404472731818469789797150617764779/28191185216746554583938082208081250592238687381113020900";
        assert_eq!(ln2_lo().to_string(), lo);
        assert_eq!(ln2_hi().to_string(), hi);
        assert_eq!(log_precision(), b(1099511627776));
    }

    #[test]
    fn log2_bounds_match_python() {
        let cases: [(&str, u64, u64); 9] = [
            ("1", 0, 0),
            ("2", 1099511627776, 1099511627776),
            ("3", 1742684699131, 1742684699132),
            ("5", 2552986939188, 2552986939189),
            ("7", 3086719380096, 3086719380097),
            ("100", 7304997133928, 7304997133929),
            ("1180591620717411303424", 76965813944320, 76965813944320),
            ("1180591620717411315769", 76965813944320, 76965813944321),
            ("12345678901234567890123", 80689226796342, 80689226796343),
        ];
        for (n, lo, hi) in cases {
            assert_eq!(log2_bounds(&big(n)), (b(lo), b(hi)), "{n}");
        }
    }

    #[test]
    fn step_and_v2_match_python() {
        let steps: Vec<BigInt> = [1u64, 2, 3, 27].iter().map(|&n| step(&b(n))).collect();
        assert_eq!(steps, [b(2), b(1), b(5), b(41)]);
        let vs: Vec<u64> = [1u64, 2, 12, 96].iter().map(|&n| v2(&b(n))).collect();
        assert_eq!(vs, [0, 1, 2, 5]);
    }
}
