//! Items that another Python verifier (`verify_minimum_five_even_exit.py`) imported from
//! `verify_minimum_five_inverse_cone.py`: `forward_check`. Exact integer arithmetic throughout.
#![allow(dead_code)]

use crate::minimum_inverse_locality::{ordinary, paired};
use crate::minimum_ladder_block_exit::Counts;
use num_bigint::BigInt;

/// Replays the `e + o` shortcut steps from `p` and the ordinary steps from `p`, asserts that both end at `target` with `e` even and `o` odd inputs, and adds to `inverse_states_replayed` and `inverse_forward_ordinary_steps` in `counts`.
pub fn forward_check(p: &BigInt, e: u64, o: u64, target: &BigInt, counts: &mut Counts) {
    let (mut cur, mut odds, mut evens) = (p.clone(), 0u64, 0u64);
    for _ in 0..e + o {
        if cur.magnitude().bit(0) {
            cur = (&cur * 3 + 1) >> 1usize;
            odds += 1;
        } else {
            cur >>= 1usize;
            evens += 1;
        }
    }
    assert!(cur == *target && evens == e && odds == o);
    let steps = e + 2 * o;
    let path = ordinary(p, steps);
    assert!(path.last().unwrap() == target);
    assert!(path == paired(p, steps));
    counts.add("inverse_states_replayed", 1);
    counts.add("inverse_forward_ordinary_steps", steps);
}

#[cfg(test)]
mod tests {
    use super::*;

    // The counts below were obtained from Python (`forward_check(*args, Counter())`) on 2026-12-02.
    #[test]
    fn forward_check_matches_python() {
        for ((p, e, o, target), steps) in [((3, 1, 2, 4), 5), ((39, 2, 5, 76), 12), ((6, 1, 0, 3), 1)] {
            let mut counts = Counts::default();
            forward_check(&BigInt::from(p), e, o, &BigInt::from(target), &mut counts);
            assert_eq!(counts.get("inverse_states_replayed"), 1);
            assert_eq!(counts.get("inverse_forward_ordinary_steps"), steps);
        }
    }

    // Python's `forward_check(7, 3, 2, 13, Counter())` fails its assertion.
    #[test]
    #[should_panic]
    fn forward_check_rejects_wrong_target() {
        forward_check(&BigInt::from(7), 3, 2, &BigInt::from(13), &mut Counts::default());
    }
}
