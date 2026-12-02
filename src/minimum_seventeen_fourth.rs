//! Items that other Python verifiers imported from `verify_minimum_seventeen_fourth.py`:
//! `SECOND_BRIDGE`, `FOURTH_BRIDGE`, `endpoint`, `weight` and `full_meeting`, with the coordinates and
//! the meeting row they need. Exact integer arithmetic throughout.
#![allow(dead_code)]

use crate::minimum_inverse_locality::step;
use crate::minimum_ladder_block_exit::{Counts, inverse, shortcut};
use crate::minimum_seventeen_separation::separated_windows;
use crate::minimum_seventeen_transition::{CYCLE, bridges, complete_word, shadow_word};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    int(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn shl(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("shift fits")
}

fn small(x: &BigInt) -> u64 {
    u64::try_from(x.clone()).expect("fits in 64 bits")
}

fn bits(x: &BigInt) -> u64 {
    x.magnitude().bits()
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: &BigInt, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(modulo(base, m).magnitude().modpow(exp.magnitude(), m.magnitude()))
}

/// Python's `pow(x, -1, m)` for odd `x` and `m` a power of two.
fn inverse_mod(x: &BigInt, m: &BigInt) -> BigInt {
    let mut inv = BigInt::one();
    while modulo(&(x * &inv), m) != BigInt::one() {
        inv = modulo(&(&inv * (int(2) - x * &inv)), m);
    }
    inv
}

/// Python's `divmod(x, 1 << e)` for nonnegative `x`.
fn divmod_pow2(x: &BigInt, e: u64) -> (BigInt, BigInt) {
    let q = x >> usize::try_from(e).expect("shift fits");
    let r = x - (&q << usize::try_from(e).expect("shift fits"));
    (q, r)
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

fn repeat(word: &str, n: u64) -> String {
    word.repeat(usize::try_from(n).expect("fits"))
}

/// The shadow word of 11160262 (Python's `FOURTH_BRIDGE`), of length 108 with 56 letters `O`.
pub fn fourth_bridge() -> String {
    let word = shadow_word(&int(11160262));
    assert!(word.len() == 108 && word.matches('O').count() == 56);
    word
}

/// The shadow word of 25 (Python's `SECOND_BRIDGE`), of length 10 with 6 letters `O`.
pub fn second_bridge() -> String {
    let word = shadow_word(&int(25));
    assert!(word.len() == 10 && word.matches('O').count() == 6);
    word
}

/// Applies `steps` ordinary Collatz steps to `n` (each value must stay positive), checking `checkpoints` (pairs of step number and expected value, counted in `ordinary_checkpoints`), adding `steps` to `counts[key]`, and returns the value reached.
pub fn endpoint(n: &BigInt, steps: u64, counts: &mut Counts, key: &str, checkpoints: Option<&[(u64, BigInt)]>) -> BigInt {
    let checkpoints = checkpoints.unwrap_or(&[]);
    let mut n = n.clone();
    for t in 1..=steps {
        n = step(&n);
        assert!(n > BigInt::zero());
        if let Some((_, expected)) = checkpoints.iter().rev().find(|(c, _)| *c == t) {
            assert!(n == *expected);
            counts.add("ordinary_checkpoints", 1);
        }
    }
    counts.add(key, steps);
    n
}

/// The positive odd weight `w` for exponent `big_r`, block counts `r` and `j`, plus `offset` multiples of the modulus.
pub fn weight(big_r: u64, r: u64, j: u64, offset: u64) -> BigInt {
    let (m, k) = (57 + 11 * r, 9 + 11 * j);
    let (d, e) = (shl(m), shl(k));
    let modulus: BigInt = &d * &e * 64;
    let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
    let eps = (int(23) * inverse_mod(&modpow(&int(3), &int(6 + 7 * j), &int(64)), &int(64))) % 64;
    let x = modpow(&int(9), &int(big_r), &modulus);
    let numerator: BigInt = &d * &e * &eps - &a * 7 - &d;
    let mut w = modulo(&(numerator * inverse_mod(&(&a * x), &modulus)), &modulus);
    w += int(offset) * &modulus;
    assert!(w > BigInt::zero() && small(&modulo(&w, &int(2))) == 1);
    w
}

/// The coordinates of Python's `coordinates(R, r, j, w)`.
pub struct Coordinates {
    /// The four sources `N, P, Q, S`.
    pub starts: [BigInt; 4],
    /// The four exit endpoints.
    pub ends: [BigInt; 4],
    /// The four exit clocks.
    pub clocks: [u64; 4],
    pub a: BigInt,
    pub b: BigInt,
    pub x: BigInt,
    pub q: BigInt,
}

/// The sources, exit endpoints, clocks and scalars `a, b, X, q` of the weight `w`, after checking every coordinate condition.
pub fn coordinates(big_r: u64, r: u64, j: u64, w: &BigInt) -> Coordinates {
    assert!(big_r >= 14 && r >= 5 && *w > BigInt::zero());
    let x: BigInt = pow(9, big_r) * w;
    let (u, rem) = divmod_pow2(&(&x + 7), 57 + 11 * r);
    assert!(rem.is_zero() && u > BigInt::zero() && small(&modulo(&u, &int(2))) == 1);
    let a: BigInt = pow(3, 33 + 7 * r) * &u;
    let (q, rem) = divmod_pow2(&(&a * 9 + 1), 9 + 11 * j);
    assert!(rem.is_zero() && q > BigInt::zero() && small(&modulo(&q, &int(2))) == 1);
    let b: BigInt = pow(3, 6 + 7 * j) * &q;
    assert!(small(&modulo(&a, &int(64))) == 7 && small(&modulo(&b, &int(64))) == 23);
    let n: BigInt = (shl(3 * big_r) * 4) * w - 5;
    let p: BigInt = shl(2 * big_r + 5) * w - 1;
    let big_q: BigInt = shl(2 * big_r + 15) * w - 1;
    let s: BigInt = shl(2 * big_r + 13) * w - 1;
    assert!(BigInt::zero() < p && p < s && s < big_q && big_q < n);
    let ends = [&a * 72 - 17, &a * 81 - 17, &a * 64 - 17, &a * 48 - 17];
    let clocks = [5 * big_r + 91 + 18 * r, 4 * big_r + 99 + 18 * r, 4 * big_r + 99 + 18 * r, 4 * big_r + 100 + 18 * r];
    Coordinates { starts: [n, p, big_q, s], ends, clocks, a, b, x, q }
}

/// The row that `full_meeting` returns (the Python dict, with `old_separated_horizon` null when `j` is 0).
pub struct Meeting {
    pub big_r: u64,
    pub r: u64,
    pub j: u64,
    pub weight_bits: u64,
    pub n_bits: u64,
    pub s_bits: u64,
    pub a_bits: u64,
    pub b_bits: u64,
    pub n_clock: u64,
    pub s_clock: u64,
    pub old_separated_horizon: Option<u64>,
}

impl Meeting {
    /// The row's keys and values in the Python dict's order (`None` for a null value).
    pub fn fields(&self) -> [(&'static str, Option<u64>); 11] {
        [
            ("R", Some(self.big_r)),
            ("r", Some(self.r)),
            ("j", Some(self.j)),
            ("weight_bits", Some(self.weight_bits)),
            ("N_bits", Some(self.n_bits)),
            ("S_bits", Some(self.s_bits)),
            ("a_bits", Some(self.a_bits)),
            ("b_bits", Some(self.b_bits)),
            ("N_clock", Some(self.n_clock)),
            ("S_clock", Some(self.s_clock)),
            ("old_separated_horizon", self.old_separated_horizon),
        ]
    }
}

impl Serialize for Meeting {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(11))?;
        for (key, value) in self.fields() {
            map.serialize_entry(key, &value)?;
        }
        map.end()
    }
}

/// Replays the full meeting of the main and fourth sources and the old partners' prefixes for weight `w`, adding to `counts`, and returns the row of sizes and clocks.
pub fn full_meeting(big_r: u64, r: u64, j: u64, w: &BigInt, counts: &mut Counts) -> Meeting {
    let c = coordinates(big_r, r, j, w);
    let [n, p, q, s] = &c.starts;
    let (a, b) = (&c.a, &c.b);
    let (nlocal, target) = complete_word(&(b * 4 - 17), 11);
    let (slocal, same) = complete_word(&(b * 3 - 17), 8);
    assert!(target == same);
    let (bridge, second, fourth) = (bridges(), second_bridge(), fourth_bridge());
    let nw = repeat("OOE", big_r) + &bridge[0] + &repeat(CYCLE, r + 4) + &second + &repeat(CYCLE, j) + &nlocal;
    let sw = repeat("O", 2 * big_r + 13)
        + &fourth
        + &repeat(CYCLE, r - 5)
        + "O"
        + &bridge[0]
        + &repeat(CYCLE, j)
        + &slocal;
    let nclock = 5 * big_r + 118 + 18 * r + 18 * j;
    let sclock = 4 * big_r + 129 + 18 * r + 18 * j;
    assert!(u64::try_from(nw.len() + nw.matches('O').count()).unwrap() == nclock);
    assert!(u64::try_from(sw.len() + sw.matches('O').count()).unwrap() == sclock);
    let npoints = [(c.clocks[0], c.ends[0].clone()), (c.clocks[0] + 16 + 18 * j, b * 4 - 17)];
    assert!(endpoint(n, nclock, counts, "complete_N_steps", Some(&npoints)) == target);
    let spoints = [
        (c.clocks[3], c.ends[3].clone()),
        (c.clocks[3] + 2, a * 72 - 25),
        (c.clocks[3] + 21 + 18 * j, b * 3 - 17),
    ];
    assert!(endpoint(s, sclock, counts, "complete_S_steps", Some(&spoints)) == target);
    let (from_n, from_s) = (shortcut(n, &nw, counts), shortcut(s, &sw, counts));
    assert!(from_n == from_s && from_s == target);
    assert!(inverse(&target, &reversed(&nw), counts) == *n);
    assert!(inverse(&target, &reversed(&sw), counts) == *s);
    let old_words = [
        repeat("O", 2 * big_r + 5) + &bridge[1] + &repeat(CYCLE, r + 3),
        repeat("O", 2 * big_r + 15) + &bridge[2] + &repeat(CYCLE, r),
    ];
    for (((start, t), end), word) in [p, q].into_iter().zip(&c.clocks[1..3]).zip(&c.ends[1..3]).zip(&old_words) {
        assert!(u64::try_from(word.len() + word.matches('O').count()).unwrap() == *t);
        assert!(endpoint(start, *t, counts, "old_partner_prefix_steps", None) == *end);
        assert!(shortcut(start, word, counts) == *end);
        assert!(inverse(end, &reversed(word), counts) == *start);
    }
    if j > 0 {
        separated_windows(a, 11 * j - 3, counts);
        counts.add("meeting_cases_with_old_separation", 1);
    }
    counts.add("complete_four_source_cases", 1);
    Meeting {
        big_r,
        r,
        j,
        weight_bits: bits(w),
        n_bits: bits(n),
        s_bits: bits(s),
        a_bits: bits(a),
        b_bits: bits(b),
        n_clock: nclock,
        s_clock: sclock,
        old_separated_horizon: (j > 0).then(|| 11 * j - 3),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The values below were obtained from Python (`import verify_minimum_seventeen_fourth`) on 2026-12-02.
    fn text(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    #[test]
    fn bridges_match_python() {
        assert_eq!(
            fourth_bridge(),
            "EOEEOOEOOEOOEEEOOOEOOOOEEEEOOOEEOEEEEOEEOOEOEOOOOOEOEEEOOEEOOOOEOOEOOOOEOEEEEEEOOOOOEEEEOEOEOEEOEEOOOEOOOEEE"
        );
        assert_eq!(second_bridge(), "OOOEOOOEEE");
    }

    #[test]
    fn endpoint_matches_python() {
        let mut c = Counts::default();
        let n = text("12345678901234567890");
        let points = [(7, endpoint(&n, 7, &mut Counts::default(), "z", None)), (100, endpoint(&n, 100, &mut Counts::default(), "z", None))];
        assert_eq!(endpoint(&n, 300, &mut c, "k", Some(&points)), int(3959513));
        assert_eq!((c.get("ordinary_checkpoints"), c.get("k")), (2, 300));
    }

    #[test]
    fn weight_matches_python() {
        assert_eq!(weight(14, 5, 0, 0), text("137159092254150318896603307479717161801"));
        assert_eq!(weight(14, 5, 0, 1), text("307300275714619550628290611195601267529"));
        assert_eq!(weight(20, 7, 3, 0), text("2323306716730783928270415276741307497006002009529957593"));
        assert_eq!(weight(128, 5, 1, 1), text("432993207323294392658034932234140296588281"));
    }

    #[test]
    fn full_meeting_matches_python() {
        let mut c = Counts::default();
        let row = full_meeting(14, 5, 0, &weight(14, 5, 0, 0), &mut c);
        let expected = [Some(14), Some(5), Some(0), Some(127), Some(171), Some(168), Some(167), Some(171), Some(278), Some(275), None];
        assert_eq!(row.fields().map(|(_, v)| v), expected);
        let w = weight(15, 6, 2, 0);
        assert_eq!(w, text("783841072497992429895846531497789348317967393089"));
        let row = full_meeting(15, 6, 2, &w, &mut c);
        assert_eq!(row.fields().map(|(_, v)| v), [15, 6, 2, 160, 207, 203, 203, 207, 337, 333, 19].map(Some));
        let got = ["ordinary_checkpoints", "complete_N_steps", "complete_S_steps", "shortcut_edges", "inverse_edges", "old_partner_prefix_steps", "complete_four_source_cases", "window_states_replayed", "windows_with_actual_value_sets", "separated_triples", "window_ordinary_steps", "meeting_cases_with_old_separation"].map(|k| c.get(k));
        assert_eq!(got, [10, 615, 608, 1363, 1363, 1024, 2, 60, 1, 1, 57, 1]);
    }
}
