//! The item `first_arrivals` of `verify_known_basin_nonfusion_trace.py`, which the scripts
//! `verify_gradient_clock_obstruction.py` and `verify_signed_arrival_windows.py` imported from it:
//! the first-arrival clock and odd count at 1 of every source up to a bound, certified link by link.
#![allow(dead_code)]

use collatz_search::python_dict::Counter;
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet};

/// The shortcut step `n -> (3n+1)/2` for odd `n` and `n -> n/2` for even `n`.
fn step(n: u64) -> u64 {
    if n & 1 == 1 { n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { n / 2 }
}

/// The dictionary `memo` of `first_arrivals`: every `n` (the sources up to `maximum` and the orbit
/// points met on the way) mapped to `(clock, odd count)` of its orbit up to the first arrival at 1.
/// It panics where Python's asserts fail.
pub fn first_arrivals(maximum: u64, counts: &mut Counter) -> HashMap<u64, (u64, u64)> {
    let mut memo: HashMap<u64, (u64, u64)> = HashMap::new();
    memo.insert(1, (0, 0));
    for n in 2..=maximum {
        let (mut x, mut trail, mut seen) = (n, Vec::<u64>::new(), HashSet::<u64>::new());
        while !memo.contains_key(&x) {
            assert!(!seen.contains(&x), "unexpected cycle {n} {x}");
            assert!(trail.len() < 10000, "Unresolved source; not a divergence certificate.");
            seen.insert(x);
            trail.push(x);
            x = step(x);
        }
        let (mut t, mut a) = memo[&x];
        for &x in trail.iter().rev() {
            t += 1;
            a += x & 1;
            memo.insert(x, (t, a));
            counts.add("certified_first_arrival_links", 1);
        }
    }
    for n in 1..=maximum {
        let (t, a) = memo[&n];
        assert!(BigUint::from(n) * BigUint::from(3u32).pow(u32::try_from(a).expect("small")) <= BigUint::from(1u32) << usize::try_from(t).expect("small"));
        if n <= 2048 || n & (n - 1) == 0 {
            let (mut x, mut odds, mut clock) = (n, 0u64, 0u64);
            while x != 1 {
                odds += x & 1;
                x = step(x);
                clock += 1;
                assert!(clock <= t);
            }
            assert_eq!((clock, odds), (t, a));
            counts.add("independent_first_arrival_replays", 1);
        }
        counts.add("certified_sources_and_first_hit_weights", 1);
    }
    memo
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Values recorded from `verify_known_basin_nonfusion_trace.first_arrivals` in Python.
    #[test]
    fn first_arrivals_match_python() {
        let mut counts = Counter::new();
        let memo = first_arrivals(1, &mut counts);
        assert_eq!(memo.len(), 1);
        assert_eq!(memo[&1], (0, 0));
        assert_eq!(counts.get("certified_first_arrival_links"), 0);
        assert_eq!(counts.get("independent_first_arrival_replays"), 1);
        assert_eq!(counts.iter().map(|(k, _)| k.to_owned()).collect::<Vec<_>>(),
                   ["independent_first_arrival_replays", "certified_sources_and_first_hit_weights"]);

        let mut counts = Counter::new();
        let memo = first_arrivals(27, &mut counts);
        assert_eq!(memo.len(), 93);
        assert_eq!(memo[&27], (70, 41));
        assert_eq!(memo[&2], (1, 0));
        assert_eq!(counts.get("certified_first_arrival_links"), 92);
        assert_eq!(counts.get("independent_first_arrival_replays"), 27);
        assert_eq!(counts.get("certified_sources_and_first_hit_weights"), 27);

        let mut counts = Counter::new();
        let memo = first_arrivals(100, &mut counts);
        assert_eq!(memo.len(), 180);
        assert_eq!(memo[&27], (70, 41));
        assert_eq!(memo[&4616], (25, 8));
        assert_eq!(memo[&3077], (26, 9));
        assert_eq!(memo[&100], (18, 7));
        assert_eq!(counts.get("certified_first_arrival_links"), 179);
    }
}
