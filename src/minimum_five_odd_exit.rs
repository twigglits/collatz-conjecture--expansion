//! Items that another Python verifier (`verify_minimum_five_even_exit.py`) imported from
//! `verify_minimum_five_odd_exit.py`: `replay_word`, which replays one shortcut word with the
//! ordinary, shortcut and inverse operations. Exact integer arithmetic.
#![allow(dead_code)]

use crate::minimum_inverse_locality::{ordinary, paired};
use crate::minimum_ladder_block_exit::{Counts, inverse, shortcut};
use crate::minimum_seventeen_fourth::endpoint;
use num_bigint::BigInt;

/// Replays `word` from `n` to `expected` by ordinary steps (with `checkpoints`, pairs of step number and expected value), optionally also against the paired path, then by shortcut and inverse edges, adding to `counts`; returns the clock `len(word)` plus the number of `O` letters.
pub fn replay_word(
    n: &BigInt, word: &str, expected: &BigInt, counts: &mut Counts, key: &str,
    checkpoints: Option<&[(u64, BigInt)]>, paired_check: bool,
) -> u64 {
    let clock = u64::try_from(word.len() + word.matches('O').count()).expect("fits");
    assert!(endpoint(n, clock, counts, key, checkpoints) == *expected);
    if paired_check {
        let path = ordinary(n, clock);
        assert!(path == paired(n, clock) && path.last().expect("clock is positive") == expected);
        counts.add("paired_path_comparisons", 1);
    }
    assert!(shortcut(n, word, counts) == *expected);
    let reversed: String = word.chars().rev().collect();
    assert!(inverse(expected, &reversed, counts) == *n);
    clock
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(n: u64) -> BigInt {
        BigInt::from(n)
    }

    fn counters(c: &Counts, keys: &[&str]) -> Vec<u64> {
        keys.iter().map(|k| c.get(k)).collect()
    }

    // The values below were obtained from Python (`import verify_minimum_five_odd_exit`) on 2026-12-02.
    #[test]
    fn replay_matches_python() {
        let mut c = Counts::default();
        assert_eq!(replay_word(&int(10), "EOEE", &int(2), &mut c, "k", None, true), 5);
        assert_eq!(counters(&c, &["k", "paired_path_comparisons", "shortcut_edges", "inverse_edges"]), [5, 1, 4, 4]);
        let mut c = Counts::default();
        let points = [(1, int(5)), (2, int(16))];
        assert_eq!(replay_word(&int(10), "EOEE", &int(2), &mut c, "k", Some(&points), false), 5);
        assert_eq!(counters(&c, &["ordinary_checkpoints", "k", "shortcut_edges", "inverse_edges"]), [2, 5, 4, 4]);
        // l = 2, z = 1, g = 3: d = 9, endpoints 20 and 2, companion 3d-4 = 23.
        let mut c = Counts::default();
        assert_eq!(replay_word(&int(22), "EOOEO", &int(20), &mut c, "a", None, true), 8);
        assert_eq!(replay_word(&int(13), "OEEOEE", &int(2), &mut c, "b", None, true), 8);
        assert_eq!(replay_word(&int(23), "OOOEE", &int(20), &mut c, "c", None, false), 8);
        assert_eq!(
            counters(&c, &["a", "b", "c", "paired_path_comparisons", "shortcut_edges", "inverse_edges"]),
            [8, 8, 8, 2, 16, 16]
        );
    }
}
