//! Items that other Python verifiers imported from `verify_minimum_five_transition.py`: `N_BRIDGE`,
//! `S_BRIDGE` and `FIVE_CYCLE` (the verifiers `verify_minimum_five_predecessor.py`,
//! `verify_minimum_five_odd_exit.py` and `verify_minimum_five_even_exit.py` import them).
#![allow(dead_code)]

/// The shortcut word of the `N` bridge (9 clocks).
pub const N_BRIDGE: &str = "OOEEOE";
/// The shortcut word of the `S` bridge (4 clocks).
pub const S_BRIDGE: &str = "EOE";
/// The shortcut word of one five-clock cycle.
pub const FIVE_CYCLE: &str = "OOE";

#[cfg(test)]
mod tests {
    use super::*;

    /// Applies a shortcut word to `n`, checking each letter against the parity.
    fn walk(mut n: u128, word: &str) -> u128 {
        for letter in word.chars() {
            let odd = n % 2 == 1;
            assert_eq!(letter, if odd { 'O' } else { 'E' });
            n = if odd { (3 * n + 1) / 2 } else { n / 2 };
        }
        n
    }

    // Python: the bridges map 64q-13 to 27q-5 and 48q-14 to 18q-5, and a cycle adds five clocks.
    #[test]
    fn words_match_python() {
        assert_eq!((N_BRIDGE, S_BRIDGE, FIVE_CYCLE), ("OOEEOE", "EOE", "OOE"));
        for q in 1..=200u128 {
            assert_eq!(walk(64 * q - 13, N_BRIDGE), 27 * q - 5);
            assert_eq!(walk(48 * q - 14, S_BRIDGE), 18 * q - 5);
        }
        for w in [N_BRIDGE, S_BRIDGE, FIVE_CYCLE] {
            assert_eq!(w.len() + w.matches('O').count(), [9, 4, 5][[N_BRIDGE, S_BRIDGE, FIVE_CYCLE].iter().position(|x| *x == w).unwrap()]);
        }
    }
}
