//! Items of `verify_return_affine_budget.py` that other verifiers imported
//! (`verify_lower_return_energy.py`, and through it `verify_all_return_lower_energy.py`):
//! `PRECISION`, `integer_root` and `power_bounds`.
#![allow(dead_code)]

use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::cell::RefCell;
use std::collections::HashMap;

/// `PRECISION = 1 << 48`.
pub fn precision() -> BigInt {
    BigInt::one() << 48usize
}

/// `integer_root(value, degree)`: the exact floor of the `degree`-th root of `value >= 0`.
pub fn integer_root(value: &BigInt, degree: u32) -> BigInt {
    assert!(*value >= BigInt::zero() && degree >= 1);
    if value.is_zero() || degree == 1 {
        return value.clone();
    }
    let d = usize::try_from(degree).expect("degree fits");
    let bits = usize::try_from(value.bits()).expect("bits fit");
    let mut x = BigInt::one() << ((bits + d - 1) / d);
    loop {
        let y = ((d - 1) * &x + value / x.pow(degree - 1)) / d;
        if y >= x {
            break;
        }
        x = y;
    }
    assert!(x.pow(degree) <= *value && *value < (&x + BigInt::one()).pow(degree));
    x
}

type Key = (BigInt, BigInt, BigInt, BigInt);

thread_local! {
    static CACHE: RefCell<HashMap<Key, (BigInt, BigInt)>> = RefCell::new(HashMap::new());
}

/// `power_bounds(n, d, exponent)`: integers `(lo, hi)` enclosing `(n/d)^exponent * PRECISION`.
pub fn power_bounds(n: &BigInt, d: &BigInt, exponent: &Fraction) -> (BigInt, BigInt) {
    assert!(*n >= BigInt::zero() && *d > BigInt::zero() && exponent.is_positive());
    let key = (n.clone(), d.clone(), exponent.numerator().clone(), exponent.denominator().clone());
    if let Some(hit) = CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return hit;
    }
    let a = u32::try_from(exponent.numerator()).expect("numerator fits");
    let b = u32::try_from(exponent.denominator()).expect("denominator fits");
    let num = n.pow(a) * precision().pow(b);
    let den = d.pow(a);
    let lo = integer_root(&(&num / &den), b);
    assert!(lo.pow(b) * &den <= num && num < (&lo + BigInt::one()).pow(b) * &den);
    let hi = if lo.pow(b) * &den == num { lo.clone() } else { &lo + BigInt::one() };
    CACHE.with(|c| c.borrow_mut().insert(key, (lo.clone(), hi.clone())));
    (lo, hi)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(n: &str) -> BigInt {
        n.parse().unwrap()
    }

    #[test]
    fn roots_match_python() {
        assert_eq!(integer_root(&(big("1000000000000000000000000000000") + 7), 3), big("10000000000"));
        assert_eq!(integer_root(&(BigInt::one() << 100usize), 7), big("19972"));
        assert_eq!(integer_root(&big("99"), 2), big("9"));
        assert_eq!(integer_root(&big("0"), 5), big("0"));
        assert_eq!(integer_root(&big("5"), 1), big("5"));
    }

    #[test]
    fn bounds_match_python() {
        assert_eq!(precision(), big("281474976710656"));
        let cases = [
            (5, 3, 3, 4, "412882384361159", "412882384361160"),
            (1, 1, 3, 4, "281474976710656", "281474976710656"),
            (31, 1, 1, 2, "1567186344358000", "1567186344358001"),
            (0, 1, 3, 2, "0", "0"),
            (7, 2, 9, 8, "1152169413192057", "1152169413192058"),
        ];
        for (n, d, p, q, lo, hi) in cases {
            let got = power_bounds(&BigInt::from(n), &BigInt::from(d), &Fraction::new(p, q));
            assert_eq!(got, (big(lo), big(hi)));
        }
    }
}
