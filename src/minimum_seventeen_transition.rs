//! Items that other Python verifiers imported from `verify_minimum_seventeen_transition.py`:
//! `BRIDGES`, `CYCLE`, `shadow_word` and `complete_word`. Exact integer arithmetic throughout.
#![allow(dead_code)]

use num_bigint::BigInt;
use num_traits::One;

/// The Collatz-shortcut word of one full cycle through negative seventeen.
pub const CYCLE: &str = "OOOOEOOOEEE";

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// The word of `O` and `E` steps that takes the positive `magnitude` down to 17 by `(3m-1)/2` and `m/2`.
pub fn shadow_word(magnitude: &BigInt) -> String {
    let mut magnitude = magnitude.clone();
    let mut word = String::new();
    while magnitude != BigInt::from(17) {
        assert!(word.len() < 1000);
        if is_odd(&magnitude) {
            magnitude = (&magnitude * 3 - BigInt::one()) / 2;
            word.push('O');
        } else {
            magnitude /= 2;
            word.push('E');
        }
    }
    word
}

/// The three bridge words, the shadow words of 33, 1702 and 100442350.
pub fn bridges() -> Vec<String> {
    let words: Vec<String> = [33u64, 1702, 100442350].iter().map(|c| shadow_word(&BigInt::from(*c))).collect();
    let shape: Vec<(usize, usize)> =
        words.iter().map(|w| (w.len() - w.matches('O').count(), w.matches('O').count())).collect();
    assert!(shape == [(5, 7), (13, 11), (33, 18)]);
    words
}

/// The word of `O`/`E` steps that spends exactly `t` clock ticks from `n` (odd step 2, even step 1) and the value reached.
pub fn complete_word(n: &BigInt, t: u64) -> (String, BigInt) {
    let mut n = n.clone();
    let mut t = t;
    let mut word = String::new();
    while t != 0 {
        if is_odd(&n) {
            assert!(t >= 2);
            n = (&n * 3 + BigInt::one()) / 2;
            word.push('O');
            t -= 2;
        } else {
            n /= 2;
            word.push('E');
            t -= 1;
        }
    }
    (word, n)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(n: u64) -> BigInt {
        BigInt::from(n)
    }

    // Values below were obtained from the Python script `verify_minimum_seventeen_transition.py`.
    #[test]
    fn constants_and_words_match_python() {
        assert_eq!(CYCLE, "OOOOEOOOEEE");
        assert_eq!(
            bridges(),
            [
                "OOOOOEEOOEEE",
                "EOEEOEOEOEEOEEOOOEOOOEEE",
                "EOEOOOEOOEOEOEEEEEEOEEOEEEOEEEOEEEOEEOOEEOEOEEEEEOE",
            ]
        );
        assert_eq!(shadow_word(&int(17)), "");
        assert_eq!(shadow_word(&int(34)), "E");
        assert_eq!(shadow_word(&int(25)), "OOOEOOOEEE");
        assert_eq!(
            shadow_word(&int(11160262)),
            "EOEEOOEOOEOOEEEOOOEOOOOEEEEOOOEEOEEEEOEEOOEOEOOOOOEOEEEOOEEOOOOEOOEOOOOEOEEEEEEOOOOOEEEEOEOEOEEOEEOOOEOOOEEE"
        );
    }

    #[test]
    fn complete_words_match_python() {
        let big = int(2).pow(80) + 3;
        assert_eq!(complete_word(&int(4 * 1385 - 17), 11), ("OOEEOOE".to_string(), int(3496)));
        assert_eq!(complete_word(&int(3 * 1385 - 17), 8), ("EOEEEEE".to_string(), int(97)));
        assert_eq!(complete_word(&big, 12), ("OOEEEOEO".to_string(), "382511685112441262309378".parse().unwrap()));
        assert_eq!(complete_word(&int(6), 3), ("EO".to_string(), int(5)));
        assert_eq!(complete_word(&int(7), 0), (String::new(), int(7)));
        assert_eq!(complete_word(&int(5), 2), ("O".to_string(), int(8)));
    }
}
