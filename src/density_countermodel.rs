//! The comparison map of `verify_density_countermodel.py` (an explicitly altered odd branch, not
//! Collatz) and its escaping spine, as `verify-density-countermodel` and the Python script
//! `verify_minimum_tail_rigidity.py` use them: `step`, `spine` and `spine_index`, which that script
//! imported from `verify_density_countermodel.py`, plus the helpers `step` needs.
#![allow(dead_code)]

use num_bigint::BigInt;
use num_traits::{One, Zero};

/// The bit length of a positive integer, as Python's `int.bit_length`, as a `usize`.
fn bit_length(n: &BigInt) -> usize {
    usize::try_from(n.bits()).expect("bit length fits")
}

/// Whether `n` is a positive power of two.
pub fn power(n: &BigInt) -> bool {
    n > &BigInt::zero() && (n & (n - 1u32)).is_zero()
}

/// The pair `(c, m)` with `n + c = 4 m` and `c` equal to 3 for `n = 1 mod 4` and 1 otherwise, for odd `n`.
pub fn split_odd(n: &BigInt) -> (u32, BigInt) {
    assert!(n > &BigInt::zero() && (n % 2u32) == BigInt::one());
    let c: u32 = if n % 4u32 == BigInt::one() { 3 } else { 1 };
    (c, (n + c) / 4u32)
}

/// The pair `(v, q)` with `n = 2^v q` and `q` odd, for positive `n`.
pub fn split_even(n: &BigInt) -> (usize, BigInt) {
    assert!(n > &BigInt::zero());
    let v = usize::try_from(n.trailing_zeros().expect("positive")).expect("fits");
    (v, n >> v)
}

/// The image of the positive integer `n` under the comparison map.
pub fn step(n: &BigInt) -> BigInt {
    assert!(n > &BigInt::zero());
    if (n % 2u32).is_zero() {
        return n / 2u32;
    }
    if n.is_one() {
        return BigInt::from(4);
    }
    let (c, m) = split_odd(n);
    let l = bit_length(&m) - 1;
    if power(&m) {
        return if c == 3 {
            2u32 * (4u32 * (&m / 2u32) - 3u32)
        } else {
            2u32 * (8u32 * &m - 1u32)
        };
    }
    let r = &m - (BigInt::one() << l);
    let h = if c == 3 && r.is_one() { l + 2 } else { l - (bit_length(&r) - 1) + 1 };
    (BigInt::one() << h) * (4u32 * r - c)
}

/// The spine value `4 * 2^k - 1`.
pub fn spine(k: usize) -> BigInt {
    (BigInt::from(4) << k) - 1u32
}

/// The index `k` with `n = spine(k)` (for `n = 3 mod 4` and `(n + 1) / 4` a power of two), or `None`.
pub fn spine_index(n: &BigInt) -> Option<usize> {
    if n % 4u32 == BigInt::from(3) {
        let quarter = (n + 1u32) / 4u32;
        if power(&quarter) {
            return Some(bit_length(&quarter) - 1);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    #[test]
    fn step_spine_and_spine_index_agree_with_the_python_functions() {
        let inputs = [1u32, 2, 3, 5, 7, 9, 11, 13, 27, 31, 63, 95, 127, 100, 255, 1023];
        let images = [4u32, 1, 14, 2, 30, 8, 12, 10, 44, 126, 254, 124, 510, 50, 1022, 4094];
        for (n, image) in inputs.iter().zip(images) {
            assert_eq!(step(&BigInt::from(*n)), BigInt::from(image));
        }
        let spines = [(0usize, "3", "14"), (1, "7", "30"), (5, "127", "510"),
                      (70, "4722366482869645213695", "18889465931478580854782")];
        for (k, s, image) in spines {
            assert_eq!(spine(k), b(s));
            assert_eq!(step(&spine(k)), b(image));
            assert_eq!(spine_index(&spine(k)), Some(k));
        }
        let from = [3u32, 15, 31, 63, 127, 5, 1, 2];
        let want = [Some(0usize), Some(2), Some(3), Some(4), Some(5), None, None, None];
        for (n, w) in from.iter().zip(want) {
            assert_eq!(spine_index(&BigInt::from(*n)), w);
        }
        assert_eq!(spine_index(&(spine(70) + 2u32)), None);
        assert_eq!(spine_index(&(4u32 * spine(70))), None);
        assert_eq!(step(&b("1180591620717411303423")), b("4722366482869645213694"));
        assert_eq!(step(&b("55340232221128654849")), b("73786976294838206468"));
    }
}
