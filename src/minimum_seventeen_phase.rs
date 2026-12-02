//! Items that other Python verifiers imported from `verify_minimum_seventeen_phase.py`: `coordinates`,
//! `four_windows` and `secondary_window`, with the helpers they need (`valuation`, `phase_orbit`,
//! `phase_pair`). Exact integer arithmetic throughout.
#![allow(dead_code)]

use crate::minimum_ladder_block_exit::Counts;
use crate::minimum_seventeen_fourth::fourth_bridge;
use crate::minimum_seventeen_separation::{paired_stream, separated_windows};
use crate::minimum_seventeen_transition::{CYCLE, bridges};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::HashSet;

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    int(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn shl(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("shift fits")
}

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

fn repeat(word: &str, n: u64) -> String {
    word.repeat(usize::try_from(n).expect("fits"))
}

/// The exponent of 2 in the positive integer `n`.
pub fn valuation(n: &BigInt) -> u64 {
    assert!(*n > BigInt::zero());
    n.trailing_zeros().expect("nonzero")
}

/// The list of states `(c, h)` visited from `(c, 0)` before one repeats (odd `c` goes to `3c-m`, even `c` to `c/2` with `h` advanced mod `l`), and the index where the cycle starts.
pub fn phase_orbit(m: i64, l: u64, c: i64) -> (Vec<(i64, u64)>, usize) {
    let (mut states, mut seen) = (Vec::new(), HashSet::new());
    let (mut c, mut h) = (c, 0u64);
    while !seen.contains(&(c, h)) {
        seen.insert((c, h));
        states.push((c, h));
        if c & 1 == 1 {
            c = c.checked_mul(3).and_then(|t| t.checked_sub(m)).expect("no overflow");
        } else {
            c >>= 1;
            h = (h + 1) % l;
        }
    }
    let index = states.iter().position(|s| *s == (c, h)).expect("the orbit repeats");
    (states, index)
}

/// Checks that the windows of `h+1` clocks of the two sources `n` and `p` have disjoint exact phase signatures (and disjoint value sets when `h <= 128`), adding to the counters `<kind>_phase_states`, `<kind>_actual_value_pairs`, `<kind>_phase_pairs` and `<kind>_phase_steps`, and returns nothing.
pub fn phase_pair(
    m: i64, l: u64, bits: u64, n: &BigInt, p: &BigInt, c: i64, d: i64, a: u64, dd: u64, h: u64,
    counts: &mut Counts, kind: &str,
) {
    let bm = BigInt::from(m);
    let allowed: [HashSet<(i64, u64)>; 2] = [
        phase_orbit(m, l, c).0.into_iter().collect(),
        phase_orbit(m, l, d).0.into_iter().collect(),
    ];
    let initial = [valuation(&(&bm * n + c)), valuation(&(&bm * p + d))];
    let k = initial[0].checked_sub(a).expect("no underflow");
    assert!(initial[1] == k + dd && k >= h + bits);
    let key_states = format!("{kind}_phase_states");
    let (mut signatures, mut values): (Vec<HashSet<(i64, u64)>>, Vec<HashSet<BigInt>>) = (Vec::new(), Vec::new());
    for ((start, shadow0), (e0, states)) in [(n, c), (p, d)].into_iter().zip(initial.into_iter().zip(&allowed)) {
        let (mut x, mut shadow, mut hh, mut e) = (start.clone(), shadow0, 0u64, e0);
        let mut u: BigInt = (&bm * start + shadow0) >> usize::try_from(e0).expect("shift fits");
        assert!(is_odd(&u));
        let mut other = paired_stream(start);
        let (mut sig, mut exact_values) = (HashSet::new(), HashSet::new());
        for t in 0..=h {
            assert!(x == other.next().expect("endless") && x > BigInt::zero());
            assert!(m <= shadow && shadow < (1i64 << bits) && states.contains(&(shadow, hh % l)));
            let z: BigInt = &bm * &x + shadow;
            assert!(z == (&u << usize::try_from(e).expect("shift fits")) && is_odd(&u));
            assert!(valuation(&z) == e && e0.checked_sub(hh) == Some(e) && e >= bits);
            assert!(modulo(&(-(&bm * &x)), &shl(bits)) == BigInt::from(shadow));
            sig.insert((shadow, e % l));
            if h <= 128 {
                exact_values.insert(x.clone());
            }
            counts.add(&key_states, 1);
            if t != h {
                assert!(is_odd(&x) == (shadow % 2 == 1));
                if is_odd(&x) {
                    x = &x * 3 + 1;
                    shadow = 3 * shadow - m;
                    u = &u * 3;
                } else {
                    x >>= 1usize;
                    shadow >>= 1;
                    hh += 1;
                    e -= 1;
                }
            }
        }
        signatures.push(sig);
        values.push(exact_values);
    }
    assert!(signatures[0].is_disjoint(&signatures[1]));
    if h <= 128 {
        assert!(values[0].is_disjoint(&values[1]));
        counts.add(&format!("{kind}_actual_value_pairs"), 1);
    }
    counts.add(&format!("{kind}_phase_pairs"), 1);
    counts.add(&format!("{kind}_phase_steps"), 2 * h);
}

/// Checks the main window `72a-17` against the three scalar partners (`separated_windows`) and against the phase pair `48a-17` for horizon `h`, adding to `counts`, and returns nothing.
pub fn four_windows(a: &BigInt, h: u64, counts: &mut Counts) {
    assert!(modulo(&(a * 9 + 1), &shl(h + 13)).is_zero());
    separated_windows(a, h, counts);
    phase_pair(9, 11, 13, &(a * 72 - 17), &(a * 48 - 17), 225, 201, 3, 4, h, counts, "primary");
}

/// Checks the secondary windows `4b-17` and `3b-17` of horizon `h` (needs `b >= 6` and `2^(h+6)` dividing `b-1`), adding to `counts`, and returns nothing.
pub fn secondary_window(b: &BigInt, h: u64, counts: &mut Counts) {
    assert!(*b >= int(6) && modulo(&(b - 1), &shl(h + 6)).is_zero());
    phase_pair(1, 3, 6, &(b * 4 - 17), &(b * 3 - 17), 13, 14, 2, 0, h, counts, "secondary");
}

/// The six values of Python's `coordinates(R, r, w)`, with the Python names.
pub struct Coordinates {
    /// The four sources.
    pub starts: [BigInt; 4],
    /// The four primary exit endpoints.
    pub ends: [BigInt; 4],
    /// The four exit clocks.
    pub clocks: [u64; 4],
    /// The four source words.
    pub words: [String; 4],
    pub a: BigInt,
    /// Python's `X`.
    pub x: BigInt,
}

/// The sources, endpoints, clocks, words and scalars `a` and `X = 9^R*w` for exponent `big_r`, block count `r` and weight `w`, after checking the coordinate conditions.
pub fn coordinates(big_r: u64, r: u64, w: &BigInt) -> Coordinates {
    assert!(big_r >= 14 && r >= 5 && *w > BigInt::zero());
    let x: BigInt = pow(9, big_r) * w;
    let shift = usize::try_from(57 + 11 * r).expect("shift fits");
    let t: BigInt = &x + 7;
    let u: BigInt = &t >> shift;
    let rem: BigInt = &t - (&u << shift);
    assert!(rem.is_zero() && u > BigInt::zero());
    let a: BigInt = pow(3, 33 + 7 * r) * u;
    let starts = [
        (shl(3 * big_r) * 4) * w - 5,
        shl(2 * big_r + 5) * w - 1,
        shl(2 * big_r + 15) * w - 1,
        shl(2 * big_r + 13) * w - 1,
    ];
    assert!(BigInt::zero() < starts[1] && starts[1] < starts[3] && starts[3] < starts[2] && starts[2] < starts[0]);
    let ends = [&a * 72 - 17, &a * 81 - 17, &a * 64 - 17, &a * 48 - 17];
    let clocks = [5 * big_r + 91 + 18 * r, 4 * big_r + 99 + 18 * r, 4 * big_r + 99 + 18 * r, 4 * big_r + 100 + 18 * r];
    let bridge = bridges();
    let words = [
        repeat("OOE", big_r) + &bridge[0] + &repeat(CYCLE, r + 4),
        repeat("O", 2 * big_r + 5) + &bridge[1] + &repeat(CYCLE, r + 3),
        repeat("O", 2 * big_r + 15) + &bridge[2] + &repeat(CYCLE, r),
        repeat("O", 2 * big_r + 13) + &fourth_bridge() + &repeat(CYCLE, r - 5),
    ];
    Coordinates { starts, ends, clocks, words, a, x }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The values below were obtained from Python (`import verify_minimum_seventeen_phase`) on 2026-12-02.
    fn text(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    fn counters(c: &Counts, keys: &[&str]) -> Vec<u64> {
        keys.iter().map(|k| c.get(k)).collect()
    }

    #[test]
    fn orbit_and_valuation_match_python() {
        let (states, index) = phase_orbit(1, 3, 13);
        assert_eq!(states, [(13, 0), (38, 0), (19, 1), (56, 1), (28, 2), (14, 0), (7, 1), (20, 1), (10, 2), (5, 0)]);
        assert_eq!(index, 5);
        assert_eq!(valuation(&int(96)), 5);
    }

    #[test]
    fn coordinates_match_python() {
        // Python: unit_weight(14, 5, 1, 128), then coordinates(14, 5, w).
        let w = text("16768443090418316695505142264862585407984927798814999280451083865077921806854985");
        let c = coordinates(14, 5, &w);
        assert_eq!(c.a, text("20548195072195440621094760366623231858836712548878002400723561314579788865695754528110703047"));
        assert_eq!(c.x, text("383608192372324660893006256627385304924853052190739321295699999389249247307402049176670830585"));
        assert_eq!(c.starts[3], text("36874196315230126677281472628435033221786666064297825005466079912070630733868743265060126719"));
        assert_eq!(c.ends[0], text("1479470045198071724718822746396872693836243303519216172852096414649744798330094326023970619367"));
        assert_eq!(c.ends[3], text("986313363465381149812548497597915129224162202346144115234730943099829865553396217349313746239"));
        assert_eq!(c.clocks, [251, 245, 245, 246]);
        assert_eq!(c.words.each_ref().map(String::len), [153, 145, 149, 149]);
        assert!(c.words[0].starts_with("OOEOOEOOEOOEOOEOOEOO") && c.words[0].ends_with("EOOOOEOOOEEE"));
        assert!(c.words[1].starts_with("OOOOOOOOOOOOOOOOOOOO") && c.words[3].ends_with("EEOOOEOOOEEE"));
    }

    #[test]
    fn windows_match_python() {
        let w = text("16768443090418316695505142264862585407984927798814999280451083865077921806854985");
        let c = coordinates(14, 5, &w);
        let mut counts = Counts::default();
        four_windows(&c.a, 7, &mut counts);
        let keys = ["window_states_replayed", "windows_with_actual_value_sets", "separated_triples", "window_ordinary_steps",
            "primary_phase_states", "primary_actual_value_pairs", "primary_phase_pairs", "primary_phase_steps"];
        assert_eq!(counters(&counts, &keys), [24, 1, 1, 21, 16, 1, 1, 14]);
        let b: BigInt = pow(3, 13) * ((&c.a * 9 + 1) >> 20usize);
        let mut counts = Counts::default();
        secondary_window(&b, 128, &mut counts);
        let keys = ["secondary_phase_states", "secondary_actual_value_pairs", "secondary_phase_pairs", "secondary_phase_steps"];
        assert_eq!(counters(&counts, &keys), [258, 1, 1, 256]);
        let mut counts = Counts::default();
        secondary_window(&int(4097), 3, &mut counts);
        assert_eq!(counters(&counts, &keys), [8, 1, 1, 6]);
    }
}
