//! Shared item of the Python script `verify_record_height_transport.py`: `actual_records`, the
//! odd-record replay of the shortcut map. The Python script `verify_record_scale_mixing.py`
//! imports it from there (`height.actual_records(y, 12)`).
#![allow(dead_code)]

use crate::record_waiting_law::T;
use num_bigint::BigUint;

/// The strict odd records `(t, K, z, B)` of the shortcut orbit of `y` within clock `h`: the clock,
/// the number of odd steps, the new odd minimum `z` and the affine offset `B`, with `2^t z = 3^K y + B`.
pub fn actual_records(y: &BigUint, h: u64) -> Vec<(u64, u64, BigUint, BigUint)> {
    let one = BigUint::from(1u8);
    if *y == one {
        return Vec::new();
    }
    let (mut z, mut best) = (y.clone(), y.clone());
    let (mut k, mut b) = (0u64, BigUint::from(0u8));
    let mut result = Vec::new();
    for t in 1..=h {
        let odd = z.bit(0);
        if odd {
            b = &b * 3u8 + (&one << (t - 1));
            k += 1;
        }
        z = T(&z);
        assert!((&z << t) == BigUint::from(3u8).pow(u32::try_from(k).expect("small")) * y + &b);
        if z.bit(0) && z < best {
            assert!(
                BigUint::from(3u8).pow(u32::try_from(k).expect("small")) < (&one << t)
                    && &b * 3u8 <= (BigUint::from(k) << t)
            );
            result.push((t, k, z.clone(), b.clone()));
            best = z.clone();
            if z == one {
                break;
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn records(y: u64) -> Vec<(u64, u64, u64, u64)> {
        let to = |n: &BigUint| u64::try_from(n).unwrap();
        actual_records(&BigUint::from(y), 12).iter().map(|(t, k, z, b)| (*t, *k, to(z), to(b))).collect()
    }

    /// Values obtained from the Python function `actual_records(y, 12)`.
    #[test]
    fn matches_python() {
        assert!(records(1).is_empty());
        assert!(records(27).is_empty());
        assert_eq!(records(3), [(5, 2, 1, 5)]);
        assert_eq!(records(7), [(7, 4, 5, 73), (11, 5, 1, 347)]);
        assert_eq!(records(9), [(2, 1, 7, 1), (9, 5, 5, 373)]);
        assert_eq!(records(25), [(2, 1, 19, 1), (6, 3, 11, 29), (12, 6, 5, 2255)]);
        assert_eq!(records(97), [(2, 1, 73, 1), (4, 2, 55, 7), (9, 5, 47, 493)]);
        assert_eq!(records(12345), [(2, 1, 9259, 1), (7, 4, 7813, 119), (11, 5, 1465, 485)]);
        assert_eq!(records(6563), [(6, 2, 923, 5)]);
    }
}
