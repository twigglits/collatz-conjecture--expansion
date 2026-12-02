//! Items from the Python script `verify_weighted_dissipation.py`: `ordinary` and `path_to_one`.
//! The script `verify_censored_deficit_clock.py` imported them.
#![allow(dead_code)]

use num_bigint::BigInt;
use num_traits::One;
use std::collections::BTreeSet;

/// The ordinary Collatz image of a positive integer: `3n + 1` if `n` is odd, else `n / 2`.
pub fn ordinary(n: &BigInt) -> BigInt {
    if n.bit(0) { n * 3u32 + 1u32 } else { n >> 1u32 }
}

/// The orbit of `n` up to and including its first visit to 1; panics on a cycle or 100000 steps.
pub fn path_to_one(n: &BigInt) -> Vec<BigInt> {
    let mut n = n.clone();
    let (mut path, mut seen) = (Vec::new(), BTreeSet::new());
    while !n.is_one() {
        assert!(!seen.contains(&n), "unexpected cycle {n}");
        seen.insert(n.clone());
        path.push(n.clone());
        n = ordinary(&n);
        assert!(path.len() < 100000, "unresolved path, not a divergence certificate");
    }
    path.push(BigInt::one());
    path
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    /// Values obtained from the Python functions.
    #[test]
    fn ordinary_matches_python() {
        let cases = [("1", "4"), ("2", "1"), ("3", "10"), ("27", "82"),
            ("1180591620717411303425", "3541774862152233910276"),
            ("1180591620717411303424", "590295810358705651712")];
        for (n, expected) in cases {
            assert_eq!(ordinary(&big(n)), big(expected));
        }
    }

    #[test]
    fn path_to_one_matches_python() {
        let p27 = path_to_one(&big("27"));
        let head: Vec<BigInt> = [27, 82, 41, 124, 62, 31, 94, 47, 142, 71, 214, 107].map(BigInt::from).to_vec();
        assert_eq!(&p27[..12], &head[..]);
        assert_eq!(p27.len(), 112);
        assert_eq!(p27.iter().max().unwrap(), &BigInt::from(9232));
        let p97 = path_to_one(&big("97"));
        assert_eq!((p97.len(), p97.last().unwrap().clone()), (119, BigInt::one()));
        assert_eq!(path_to_one(&big("1")), vec![BigInt::one()]);
        let p6: Vec<BigInt> = [6, 3, 10, 5, 16, 8, 4, 2, 1].map(BigInt::from).to_vec();
        assert_eq!(path_to_one(&big("6")), p6);
    }
}
