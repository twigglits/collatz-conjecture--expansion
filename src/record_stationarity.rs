//! Shared items of the Python script `verify_record_stationarity.py`: the enumeration of the
//! compositions of a total, `compositions`, and the first-drop test `first_drop`. The Python scripts
//! `verify_record_fair_transfer.py`, `verify_record_height_transport.py`,
//! `verify_record_residue_response.py`, `verify_record_scale_mixing.py` and
//! `verify_record_tilt_singularity.py` import these names from it. A Python word (a tuple) is a
//! `Vec<u64>` or a `&[u64]`; the Python generator is an iterator in the same order.
#![allow(dead_code)]

use num_bigint::BigUint;
use num_traits::One;

/// The compositions of `total` into positive parts (total at least 1 and below 64), in the order
/// of the Python generator: the cut mask runs through `0..2^(total-1)`, bit `i-1` cutting after `i`.
pub fn compositions(total: u32) -> impl Iterator<Item = Vec<u64>> {
    assert!((1..64).contains(&total), "total out of range");
    (0..1u64 << (total - 1)).map(move |cuts| {
        let mut word = Vec::new();
        let mut last = 0u32;
        for i in 1..total {
            if cuts >> (i - 1) & 1 == 1 {
                word.push(u64::from(i - last));
                last = i;
            }
        }
        word.push(u64::from(total - last));
        word
    })
}

/// Whether the first prefix with `3^i < 2^(a_1+...+a_i)` is the whole word (false if there is none).
pub fn first_drop(word: &[u64]) -> bool {
    let mut total = 0u64;
    let mut power = BigUint::one();
    for (i, a) in word.iter().enumerate() {
        total = total.checked_add(*a).expect("no overflow");
        power *= 3u8;
        if power < (BigUint::one() << total) {
            return i + 1 == word.len();
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Values of Python's `compositions` and `first_drop` (from `verify_record_stationarity`).
    #[test]
    fn compositions_and_first_drop_match_python() {
        assert_eq!(compositions(3).collect::<Vec<_>>(), vec![vec![3], vec![1, 2], vec![2, 1], vec![1, 1, 1]]);
        assert_eq!(
            compositions(4).collect::<Vec<_>>(),
            vec![vec![4], vec![1, 3], vec![2, 2], vec![1, 1, 2], vec![3, 1], vec![1, 2, 1], vec![2, 1, 1], vec![1, 1, 1, 1]]
        );
        assert_eq!(compositions(5).count(), 16);
        let flags: Vec<bool> = compositions(4).map(|w| first_drop(&w)).collect();
        assert_eq!(flags, vec![true, true, false, false, false, false, false, false]);
        let all = (1..=12).flat_map(compositions).filter(|w| first_drop(w)).count();
        assert_eq!(all, 155);
        let words: [&[u64]; 9] =
            [&[1], &[2], &[1, 1], &[1, 2], &[2, 2], &[3, 1], &[1, 1, 2], &[2, 1, 1, 3], &[1, 1, 1, 1, 2, 2, 3]];
        let flags: Vec<bool> = words.iter().map(|w| first_drop(w)).collect();
        assert_eq!(flags, vec![false, true, false, false, false, false, false, false, false]);
        assert!(!first_drop(&[]));
    }
}
