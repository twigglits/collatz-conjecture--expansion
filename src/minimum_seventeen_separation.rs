//! Items that other Python verifiers imported from `verify_minimum_seventeen_separation.py`:
//! `affine_seed`, `separated_windows`, `paired_stream` and `weight`, with the shadow tables they need.
//! Exact integer arithmetic throughout.
#![allow(dead_code)]

use crate::minimum_ladder_block_exit::Counts;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::HashSet;
use std::sync::OnceLock;

/// The three starting shadow values of the three transition sources.
pub const STARTS: [u64; 3] = [225, 234, 217];
/// The modulus that bounds every shadow value.
pub const MODULUS: u64 = 4096;

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn shl(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("shift fits")
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Python's `pow(base, exp, m)` for nonnegative `exp` and positive `m`.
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

/// The shadow step: `3c-9` for odd `c`, `c/2` for even `c`.
pub fn shadow_step(c: u64) -> u64 {
    if c % 2 == 1 {
        c.checked_mul(3).expect("no overflow").checked_sub(9).expect("no underflow")
    } else {
        c / 2
    }
}

/// The values of the shadow orbit of `c` in order of first visit, and the index at which the orbit closes.
pub fn shadow_set(c: u64) -> (Vec<u64>, usize) {
    let mut values = Vec::new();
    let mut c = c;
    while !values.contains(&c) {
        values.push(c);
        c = shadow_step(c);
    }
    let index = values.iter().position(|v| *v == c).unwrap();
    (values, index)
}

/// The three shadow sets, one per entry of `STARTS`.
pub fn shadows() -> &'static Vec<Vec<u64>> {
    static SHADOWS: OnceLock<Vec<Vec<u64>>> = OnceLock::new();
    SHADOWS.get_or_init(|| STARTS.iter().map(|c| shadow_set(*c).0).collect())
}

/// An endless iterator over the shortcut-paired Collatz stream of `n`: `n`, then `3n+1` and `(3n+1)/2` for odd values, `n/2` for even ones.
pub struct PairedStream {
    n: BigInt,
    started: bool,
    pending: Option<BigInt>,
}

impl Iterator for PairedStream {
    type Item = BigInt;
    fn next(&mut self) -> Option<BigInt> {
        if !self.started {
            self.started = true;
            return Some(self.n.clone());
        }
        if let Some(value) = self.pending.take() {
            return Some(value);
        }
        if self.n.magnitude().bit(0) {
            let tripled: BigInt = &self.n * 3 + 1;
            self.n = &tripled >> 1usize;
            self.pending = Some(self.n.clone());
            Some(tripled)
        } else {
            self.n = &self.n >> 1usize;
            Some(self.n.clone())
        }
    }
}

/// The endless stream of Python's `paired_stream(n)`; take the first so many values with `.take(k)`.
pub fn paired_stream(n: &BigInt) -> PairedStream {
    PairedStream { n: n.clone(), started: false, pending: None }
}

/// Replays the three exit windows of length `h+1` for the scalar `a` (checking residue and shadow congruences), adding to `counts`, and returns nothing.
pub fn separated_windows(a: &BigInt, h: u64, counts: &mut Counts) {
    assert!(*a > BigInt::zero() && modulo(&(a * 9 + 1), &shl(h + 12)).is_zero());
    assert!(modulo(a, &int(64)) == int(7));
    let mut residues: Vec<HashSet<u64>> = Vec::new();
    let mut actual_sets: Vec<HashSet<BigInt>> = Vec::new();
    for ((factor, c0), allowed) in [72u64, 81, 64].into_iter().zip(STARTS).zip(shadows()) {
        let mut n: BigInt = a * factor - 17;
        let mut c = c0;
        let mut other = paired_stream(&n);
        let (mut rs, mut values) = (HashSet::new(), HashSet::new());
        for t in 0..=h {
            assert!(n == other.next().unwrap() && n > BigInt::zero());
            assert!(allowed.contains(&c) && (9..MODULUS).contains(&c));
            let total: BigInt = &n * 9 + c;
            assert!(total.trailing_zeros().expect("nonzero") >= h + 12 - t);
            let residue = u64::try_from(modulo(&(&n * 9), &int(MODULUS))).expect("fits");
            assert!(residue == (MODULUS - c) % MODULUS);
            rs.insert(residue);
            if h <= 128 {
                values.insert(n.clone());
            }
            counts.add("window_states_replayed", 1);
            if t != h {
                n = if n.magnitude().bit(0) { &n * 3 + 1 } else { &n >> 1usize };
                c = shadow_step(c);
            }
        }
        residues.push(rs);
        actual_sets.push(values);
    }
    assert!(residues[0].is_disjoint(&residues[1]));
    assert!(residues[0].is_disjoint(&residues[2]));
    if h <= 128 {
        assert!(actual_sets[0].is_disjoint(&actual_sets[1]));
        assert!(actual_sets[0].is_disjoint(&actual_sets[2]));
        counts.add("windows_with_actual_value_sets", 1);
    }
    counts.add("separated_triples", 1);
    counts.add("window_ordinary_steps", 3 * h);
}

/// The positive weight `w` (plus `offset` multiples of the modulus `2^(57+11r+h+12)`) for exponent `big_r` and block count `r`.
pub fn weight(big_r: u64, r: u64, h: u64, offset: u64) -> BigInt {
    let m = 57 + 11 * r;
    let modulus = shl(m + h + 12);
    let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
    let x = modpow(&int(9), &int(big_r), &modulus);
    let seven_a: BigInt = &a * 7;
    let numerator: BigInt = -seven_a - shl(m);
    let mut w = modulo(&(numerator * inverse_mod(&(&a * x), &modulus)), &modulus);
    w += int(offset) * &modulus;
    assert!(w > BigInt::zero());
    w
}

/// For `a+c` divisible by 8, returns the `b < 2^j` with `a*9^b+c` divisible by `2^(j+3)`.
pub fn affine_seed(j: u64, a: &BigInt, c: &BigInt) -> BigInt {
    let modulus = shl(j + 3);
    let (mut b, mut z, mut power) = (BigInt::zero(), modulo(a, &modulus), modulo(&int(9), &modulus));
    assert!(modulo(&(a + c), &int(8)).is_zero());
    for k in 0..j {
        if modulo(&(&z + c), &shl(k + 4)) >= shl(k + 3) {
            b += shl(k);
            z = modulo(&(&z * &power), &modulus);
        }
        assert!(modulo(&(&z + c), &shl(k + 4)).is_zero());
        power = modulo(&(&power * &power), &modulus);
    }
    assert!(b < shl(j) && modulo(&(a * modpow(&int(9), &b, &modulus) + c), &modulus).is_zero());
    b
}

#[cfg(test)]
mod tests {
    use super::*;

    // The values below were obtained from Python (`import verify_minimum_seventeen_separation`) on 2026-12-02.
    fn text(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    #[test]
    fn weight_matches_python() {
        assert_eq!(weight(14, 0, 16, 0), text("18198797280787889813236553"));
        assert_eq!(weight(14, 0, 16, 1), text("56884423508456023403834185"));
        assert_eq!(weight(20, 3, 64, 0), text("35073386969223831235213575687769524085661611375833"));
        assert_eq!(weight(128, 7, 16, 1), text("7729844051850870929080432093402632287655991618553"));
        assert_eq!(
            weight(14, 16, 128, 0),
            text("8627771011227005518276105450909964558993310650627432446076281623001664092278848574830097798292961473664540257097")
        );
    }

    #[test]
    fn affine_seed_matches_python() {
        assert_eq!(affine_seed(9, &int(3), &int(5)), int(133));
        let a = modpow(&int(3), &int(35), &shl(23));
        assert_eq!(affine_seed(20, &a, &(&a * 7 + shl(57))), int(393815));
        let a = modpow(&int(3), &int(35), &shl(80));
        assert_eq!(affine_seed(70, &a, &(&a * 7 + shl(57))), text("394087360976470278743"));
    }

    #[test]
    fn paired_stream_matches_python() {
        let first = |n: &BigInt, k: usize| paired_stream(n).take(k).collect::<Vec<_>>();
        let ints = |v: &[u64]| v.iter().map(|x| int(*x)).collect::<Vec<_>>();
        assert_eq!(first(&int(7), 12), ints(&[7, 22, 11, 34, 17, 52, 26, 13, 40, 20, 10, 5]));
        assert_eq!(first(&int(10), 6), ints(&[10, 5, 16, 8, 4, 2]));
        let n = shl(70) + 1;
        assert_eq!(
            first(&n, 5),
            ["1180591620717411303425", "3541774862152233910276", "1770887431076116955138", "885443715538058477569", "2656331146614175432708"].map(text)
        );
    }

    #[test]
    fn separated_windows_match_python() {
        let mut c = Counts::default();
        separated_windows(&int(29127), 3, &mut c);
        assert_eq!(
            [c.get("window_states_replayed"), c.get("windows_with_actual_value_sets"), c.get("separated_triples"), c.get("window_ordinary_steps")],
            [12, 1, 1, 9]
        );
        let mut c = Counts::default();
        separated_windows(&text("97256027671369662033919660244605354345525703"), 130, &mut c);
        assert_eq!(
            [c.get("window_states_replayed"), c.get("windows_with_actual_value_sets"), c.get("separated_triples"), c.get("window_ordinary_steps")],
            [393, 0, 1, 390]
        );
    }

    #[test]
    fn shadows_match_python() {
        assert_eq!(shadows()[0], [225, 666, 333, 990, 495, 1476, 738, 369, 1098, 549, 1638, 819, 2448, 1224, 612, 306, 153, 450]);
        assert_eq!(shadows()[1], [234, 117, 342, 171, 504, 252, 126, 63, 180, 90, 45]);
        assert_eq!(shadows()[2].len(), 21);
        assert_eq!(shadow_set(234).1, 6);
    }
}
