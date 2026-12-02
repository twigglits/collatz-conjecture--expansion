//! Shared item of the Python script `verify_record_scale_mixing.py`: the shape recurrence
//! `shape_recurrence`. The Python script `verify_record_tilt_singularity.py` imports it from there
//! (`import verify_record_scale_mixing as scale`, then `scale.shape_recurrence(T)`).
#![allow(dead_code)]

use num_bigint::BigUint;
use num_traits::{One, Zero};

/// The tuples `(k, h, even, odd)` for `k` from 1 while `h`, the bit length of `3^k`, is at most `clock`:
/// the sums of the even-indexed and of the odd-indexed entries of the live counts at depth `k`.
pub fn shape_recurrence(clock: u64) -> Vec<(u64, u64, BigUint, BigUint)> {
    let mut alive = vec![BigUint::one()];
    let mut p3 = BigUint::one();
    let mut shapes = Vec::new();
    for k in 1..clock {
        p3 *= 3u8;
        let h = p3.bits();
        if h > clock {
            break;
        }
        assert!((BigUint::one() << (h - 1)) < p3 && p3 < (BigUint::one() << h));
        let even: BigUint = alive.iter().step_by(2).sum();
        let odd: BigUint = alive.iter().skip(1).step_by(2).sum();
        shapes.push((k, h, even, odd));
        let mut next = Vec::new();
        let mut running = BigUint::zero();
        for t in 0..usize::try_from(h).expect("small") {
            next.push(running.clone());
            if t < alive.len() {
                running += &alive[t];
            }
        }
        alive = next;
    }
    shapes
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tuple(k: u64, h: u64, even: u32, odd: u32) -> (u64, u64, BigUint, BigUint) {
        (k, h, BigUint::from(even), BigUint::from(odd))
    }

    /// Values of the Python function `shape_recurrence`.
    #[test]
    fn small_arguments_match_python() {
        assert!(shape_recurrence(1).is_empty());
        assert_eq!(shape_recurrence(2), vec![tuple(1, 2, 1, 0)]);
        assert_eq!(
            shape_recurrence(12),
            vec![
                tuple(1, 2, 1, 0),
                tuple(2, 4, 0, 1),
                tuple(3, 5, 1, 1),
                tuple(4, 7, 2, 1),
                tuple(5, 8, 4, 3),
                tuple(6, 10, 4, 8),
                tuple(7, 12, 13, 17)
            ]
        );
    }

    /// Residues of the values of the Python function `shape_recurrence(300)`.
    #[test]
    fn large_argument_matches_python_residues() {
        let shapes = shape_recurrence(300);
        assert_eq!(shapes.len(), 189);
        let (k, h, even, odd) = shapes.last().unwrap();
        assert_eq!((*k, *h), (189, 300));
        assert_eq!(even % 1_000_000_007u32, BigUint::from(855_888_449u32));
        assert_eq!(odd % 1_000_000_007u32, BigUint::from(591_775_732u32));
        let modulus = (BigUint::one() << 61u32) - 1u8;
        let (mut first, mut second) = (BigUint::zero(), BigUint::zero());
        for (k, h, even, odd) in &shapes {
            first += even * *k + odd * (*k + 7);
            second += even * *h;
        }
        assert_eq!(first % &modulus, BigUint::from(1_156_618_653_467_491_253u64));
        assert_eq!(second % &modulus, BigUint::from(1_281_764_940_897_679_727u64));
    }
}
