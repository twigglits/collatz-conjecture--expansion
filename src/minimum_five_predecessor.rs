//! Items that another Python verifier (`verify_minimum_five_inverse_cone.py`) imported from
//! `verify_minimum_five_predecessor.py`: `weight` and `coordinates`, with `small_region` that
//! `coordinates` needs. Exact integer arithmetic throughout.
#![allow(dead_code)]

use crate::minimum_seventeen_phase::coordinates as base_coordinates;
use num_bigint::BigInt;
use num_traits::{One, Zero};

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

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: &BigInt, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(modulo(base, m).magnitude().modpow(exp.magnitude(), m.magnitude()))
}

/// Python's `pow(x, -1, m)` for odd `x` and `m` a power of two.
fn inverse_pow2(x: &BigInt, m: &BigInt) -> BigInt {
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

/// Whether `(s, t)` lies below and to the left of one of the corners `(6,19)`, `(8,18)`, `(10,17)`, `(11,16)`, `(13,15)`, `(15,14)`.
pub fn small_region(s: u64, t: u64) -> bool {
    [(6, 19), (8, 18), (10, 17), (11, 16), (13, 15), (15, 14)].iter().any(|&(a, b)| s <= a && t <= b)
}

/// The positive odd weight for exponent `big_r` and block counts `r`, `j`, `k`, plus `offset` multiples of the modulus `M = 2^(70+11(r+j)+3k)`.
pub fn weight(big_r: u64, r: u64, j: u64, k: u64, offset: u64) -> BigInt {
    let (d, e, t) = (shl(57 + 11 * r), shl(9 + 11 * j), shl(3 * k + 4));
    let m: BigInt = &d * &e * &t * 2;
    let a = modpow(&int(3), &int(35 + 7 * r), &m);
    let c = modpow(&int(3), &int(6 + 7 * j), &m);
    let numerator: BigInt = &d * &e * (&t + 1) - &c * &d - &c * &a * 7;
    let base: BigInt = &c * &a * modpow(&int(9), &int(big_r), &m);
    let w = modulo(&(numerator * inverse_pow2(&modulo(&base, &m), &m)), &m) + int(offset) * &m;
    assert!(w > BigInt::zero() && is_odd(&w));
    w
}

/// The nine values of Python's `coordinates(R, r, j, k, w)`, with the Python names.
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
    pub b: BigInt,
    pub v: BigInt,
    pub d: BigInt,
}

/// The phase coordinates of `(big_r, r, w)` plus `b`, `v` and `d = 9^(k+1)*v`, after checking the odd-unit, size and region conditions.
pub fn coordinates(big_r: u64, r: u64, j: u64, k: u64, w: &BigInt) -> Coordinates {
    let base = base_coordinates(big_r, r, w);
    let (u, rem) = divmod_pow2(&(&base.x + 7), 57 + 11 * r);
    assert!(rem.is_zero() && u > BigInt::zero() && is_odd(&u));
    let (q, rem) = divmod_pow2(&(&base.a * 9 + 1), 9 + 11 * j);
    assert!(rem.is_zero() && q > BigInt::zero() && is_odd(&q));
    let b: BigInt = pow(3, 6 + 7 * j) * q;
    let (v, rem) = divmod_pow2(&(&b - 1), 3 * k + 4);
    assert!(rem.is_zero() && v > BigInt::zero() && is_odd(&v));
    let d: BigInt = pow(9, k + 1) * &v;
    let (dd, e) = (shl(57 + 11 * r), shl(9 + 11 * j));
    let den = shl(70 + 11 * (r + j) + 3 * k);
    let fac = pow(3, 43 + 7 * (r + j) + 2 * k);
    let padding: BigInt = &fac * 7 + pow(9, k + 1) * &dd * (pow(3, 6 + 7 * j) - &e);
    assert!(&den * &d == &fac * &base.x + &padding && padding <= &fac * 10);
    let two = int(2);
    assert!(d > two && (&d - 2) * 3 + 1 == &d * 3 - 5);
    let inside = small_region(r + j, big_r + k);
    assert!(((&d - 2) < base.starts[0]) == inside);
    assert!((base.starts[0] < (&d - 2)) == !inside);
    let crate::minimum_seventeen_phase::Coordinates { starts, ends, clocks, words, a, x } = base;
    Coordinates { starts, ends, clocks, words, a, x, b, v, d }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    // The values below were obtained from Python (`import verify_minimum_five_predecessor`) on 2026-12-02.
    #[test]
    fn weight_and_coordinates_match_python() {
        let cases = [
            ((14, 5, 0, 0, 0), "36137764574496712555913970898410974025",
             "635742277623851975013019960926907890912790472294395", "44283529004200936430330479081726034321059685766087",
             "567469206633910827967574752451571310899360543576753", "35466825414619426747973422028223206931210033973547",
             "319201428731574840731760798254008862380890305761923", [251, 245, 245, 246]),
            ((15, 6, 1, 6, 1), "152208052992432581766056531799593474540810319143233",
             "21421379085609627620804484365236240359351547922333973699230695419", "1792585625285129203290373039092062052562138337641702941851939271",
             "24530071665528457089421898587455141859477267005877871355304607745", "5848424831754793426852678915847573723668400527448146666361",
             "27972834669113392562040130821452553845520526002368134612658005809", [274, 267, 267, 268]),
        ];
        for ((r0, r, j, k, o), w, n, a, b, v, d, clocks) in cases {
            let wt = weight(r0, r, j, k, o);
            assert_eq!(wt, text(w));
            let c = coordinates(r0, r, j, k, &wt);
            assert_eq!(c.starts[0], text(n));
            assert_eq!((c.a, c.b, c.v, c.d), (text(a), text(b), text(v), text(d)));
            assert_eq!(c.clocks, clocks);
        }
        assert!(small_region(15, 14) && !small_region(15, 15) && small_region(6, 19));
    }
}
