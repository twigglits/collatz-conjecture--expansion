//! Items that other Python verifiers imported from `verify_minimum_ladder_block_exit.py`: `inverse`,
//! `shortcut`, `factor`, `lift` and `seed`, with the counter they add to. Exact integer arithmetic.
#![allow(dead_code)]

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};

/// A `collections.Counter`: keys serialize in the order they were first used.
#[derive(Clone, Default)]
pub struct Counts(Vec<(String, u64)>);

impl Counts {
    fn slot(&mut self, key: &str) -> &mut u64 {
        let i = self.0.iter().position(|(k, _)| k == key).unwrap_or_else(|| {
            self.0.push((key.to_string(), 0));
            self.0.len() - 1
        });
        &mut self.0[i].1
    }

    /// Adds `amount` to the count of `key`, creating the key at the end if it is new.
    pub fn add(&mut self, key: &str, amount: u64) {
        let v = self.slot(key);
        *v = v.checked_add(amount).expect("no overflow");
    }

    /// Sets the count of `key` to `value`, creating the key at the end if it is new.
    pub fn set(&mut self, key: &str, value: u64) {
        *self.slot(key) = value;
    }

    /// The count of `key`, or 0 if it was never used.
    pub fn get(&self, key: &str) -> u64 {
        self.0.iter().find(|(k, _)| k == key).map_or(0, |(_, v)| *v)
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Python's `pow(base, exp, m)` for nonnegative `base` and `exp` and positive `m`.
fn modpow(base: &BigInt, exp: &BigUint, m: &BigInt) -> BigInt {
    BigInt::from(modulo(base, m).magnitude().modpow(exp, m.magnitude()))
}

/// The value reached by walking the inverse word from `b` (`E` doubles, `O` steps back through `3x+1)/2`), counting `inverse_edges`.
pub fn inverse(b: &BigInt, word: &str, counts: &mut Counts) -> BigInt {
    let mut b = b.clone();
    for letter in word.chars() {
        if letter == 'E' {
            b *= 2;
        } else {
            assert!(&b % 3 == BigInt::from(2));
            b = (&b * 2 - 1) / 3;
        }
        assert!(b > BigInt::zero());
        counts.add("inverse_edges", 1);
    }
    b
}

/// The value reached by the shortcut word from `n`, asserting each letter is the parity of the current value and counting `shortcut_edges`.
pub fn shortcut(n: &BigInt, word: &str, counts: &mut Counts) -> BigInt {
    let mut n = n.clone();
    for letter in word.chars() {
        let odd = is_odd(&n);
        assert!((if odd { 'O' } else { 'E' }) == letter);
        n = if odd { (&n * 3 + 1) >> 1usize } else { n >> 1usize };
        counts.add("shortcut_edges", 1);
    }
    n
}

/// For odd `R`, returns `(9^R, k, q)` with `3*9^R+5 = 2^(k+4)*q` and `q` odd.
pub fn factor(r: &BigInt) -> (BigInt, u64, BigInt) {
    let exponent = u32::try_from(r.clone()).expect("exponent fits");
    let x = BigInt::from(9).pow(exponent);
    let value: BigInt = &x * 3 + 5;
    let shift = value.trailing_zeros().expect("nonzero");
    assert!(shift >= 4 && r % 2 == BigInt::one());
    let q = &value >> usize::try_from(shift).expect("fits");
    assert!(is_odd(&q));
    (x, shift - 4, q)
}

/// For odd `A` with `A+C` divisible by 8, returns the `r < 2^j` with `A*9^r+C` divisible by `2^(j+3)`, adding to `lift_bit_checks`.
pub fn lift(j: u64, a: &BigInt, c: &BigInt, counts: &mut Counts) -> BigInt {
    assert!(is_odd(a) && modulo(&(a + c), &BigInt::from(8)).is_zero());
    let nine = BigInt::from(9);
    let mut r = BigUint::zero();
    for bit in 0..j {
        let m = BigInt::one() << usize::try_from(bit + 4).expect("fits");
        let half = &m >> 1usize;
        let at = |r: &BigUint| modulo(&(a * modpow(&nine, r, &m) + c), &m);
        let residue = at(&r);
        assert!(residue.is_zero() || residue == half);
        let step = BigUint::one() << usize::try_from(bit).expect("fits");
        assert!(modpow(&nine, &step, &m) == BigInt::one() + &half);
        assert!(at(&(&r + &step)) == modulo(&(&residue + &half), &m));
        if !residue.is_zero() {
            r += &step;
        }
        assert!(at(&r).is_zero());
        counts.add("lift_bit_checks", 1);
    }
    let bound = BigUint::one() << usize::try_from(j).expect("fits");
    assert!(r < bound);
    let m = BigInt::one() << usize::try_from(j + 3).expect("fits");
    assert!(modulo(&(a * modpow(&nine, &r, &m) + c), &m).is_zero());
    BigInt::from(r)
}

/// For `k >= 0`, returns the odd seed `r` with `3*9^r+5 = 2^(k+4)*eps` modulo `2^(k+6)`, `eps` being 3 for even `k` and 1 for odd `k`.
pub fn seed(k: u64, counts: &mut Counts) -> BigInt {
    let d = BigInt::one() << usize::try_from(k + 4).expect("fits");
    let eps = BigInt::from(if k % 2 == 0 { 3 } else { 1 });
    let r = lift(k + 3, &BigInt::from(3), &(&d * (4 - &eps) + 5), counts);
    let four_d = &d * 4;
    assert!(modulo(&(modpow(&BigInt::from(9), r.magnitude(), &four_d) * 3 + 5), &four_d) == &d * &eps);
    let three_k = modpow(&BigInt::from(3), &BigUint::from(k), &BigInt::from(4));
    assert!(three_k * &eps % 4 == BigInt::from(3));
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The values that the functions of `verify_minimum_ladder_block_exit.py` return, recorded from
    /// Python 3.15.2 on 2026-12-02.
    #[test]
    fn the_functions_match_python() {
        let big = |x: i64| BigInt::from(x);
        let text = |s: &str| s.parse::<BigInt>().unwrap();
        let mut c = Counts::default();
        assert_eq!(inverse(&big(5), "EEOE", &mut c), big(26));
        assert_eq!(inverse(&big(9 * 7 + 5), "EEOE", &mut c), big(362));
        assert_eq!(inverse(&((big(1) << 70usize) + 1), "EE", &mut c), text("4722366482869645213700"));
        assert_eq!(c.get("inverse_edges"), 10);
        let mut c = Counts::default();
        assert_eq!(shortcut(&big(3), "OOEE", &mut c), big(2));
        assert_eq!(shortcut(&((big(1) << 70usize) + 1), "O", &mut c), text("1770887431076116955138"));
        assert_eq!(c.get("shortcut_edges"), 5);
        let two64 = text("18446744073709551616");
        for (r, k, q, x) in [(3, 0, "137", 729), (5, 6, "173", 59049), (9, 1, "36320671", 417780), (17, 1, "1563485784343741", 211849), (515, 0, "5464697101535354761", 465356)] {
            let (nine, kk, qq) = factor(&big(r));
            assert_eq!((kk, &qq % &two64, &nine % 1000007), (k, text(q), big(x)));
        }
        for (j, a, cc, r) in [(0, 1, 7, 0), (3, 5, 3, 3), (10, 31, 25, 671), (5, 1, 15, 6), (12, 7, 17, 3203)] {
            let mut c = Counts::default();
            assert_eq!(lift(j, &big(a), &big(cc), &mut c), big(r));
            assert_eq!(c.get("lift_bit_checks"), j);
        }
        for (k, r) in [(0, "7"), (1, "1"), (2, "13"), (3, "53"), (10, "1669"), (40, "6837233786501"), (128, "880671164145453099273318163313275969157")] {
            let mut c = Counts::default();
            assert_eq!(seed(k, &mut c), text(r));
            assert_eq!(c.get("lift_bit_checks"), k + 3);
        }
    }
}
