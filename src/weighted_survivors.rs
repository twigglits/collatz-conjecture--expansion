//! The items that the Python script `verify_weighted_basin_barrier.py` imported from
//! `verify_weighted_survivors.py`: `SCALE`, `infinite_totals` and `weight_floor`, with the
//! constants and the square-root helper they need. Exact integer arithmetic throughout.
#![allow(dead_code)]

use num_bigint::BigUint;

/// The fixed-point scale `2^96`.
pub const SCALE: u128 = 1 << 96;
pub const TAIL_CUTOFF: u128 = 1 << 16;
pub const ODD_ENDPOINT: u128 = 98;

/// `SCALE^2 = 2^192` as a big integer.
fn scale_squared() -> BigUint {
    BigUint::from(1u8) << 192usize
}

/// The exact integer square root of `n`, checked by `r*r <= n < (r+1)*(r+1)`.
fn isqrt(n: &BigUint) -> BigUint {
    let r = n.sqrt();
    let next = &r + 1u8;
    assert!(&r * &r <= *n && *n < &next * &next);
    r
}

/// The integer `a` with `a/SCALE <= n^(-3/2) < (a+1)/SCALE`, checked by squaring.
pub fn weight_floor(n: u128) -> u128 {
    let cube = BigUint::from(n).pow(3);
    let s2 = scale_squared();
    let a = isqrt(&(&s2 / &cube));
    let next = &a + 1u8;
    assert!(&a * &a * &cube <= s2 && s2 < &next * &next * &cube);
    u128::try_from(a).expect("a fits in 128 bits")
}

/// The integer `a` with `a/SCALE <= n^(-1/2) < (a+1)/SCALE`, checked by squaring.
fn root_floor(n: u128) -> u128 {
    let n = BigUint::from(n);
    let s2 = scale_squared();
    let a = isqrt(&(&s2 / &n));
    let next = &a + 1u8;
    assert!(&a * &a * &n <= s2 && s2 < &next * &next * &n);
    u128::try_from(a).expect("a fits in 128 bits")
}

/// Scaled integer enclosures `((zeta_lo, zeta_hi), (progression_lo, progression_hi))` of
/// zeta(3/2) and of the sum of `n^(-3/2)` over `n >= 98`, `n = 2 mod 3`, by integral tails.
pub fn infinite_totals() -> ((u128, u128), (u128, u128)) {
    let add = |a: u128, b: u128| a.checked_add(b).expect("no overflow");
    let (mut total, mut qtotal, mut qcount) = (0u128, 0u128, 0u128);
    for n in 1..=TAIL_CUTOFF {
        let a = weight_floor(n);
        total = add(total, a);
        if n >= ODD_ENDPOINT && n % 3 == 2 {
            qtotal = add(qtotal, a);
            qcount += 1;
        }
    }
    // Integral from N+1 is a lower bound; integral from N is an upper bound.
    let zeta = (
        add(total, 2 * root_floor(TAIL_CUTOFF + 1)),
        add(add(total, TAIL_CUTOFF), 2 * (root_floor(TAIL_CUTOFF) + 1)),
    );
    let mut first = TAIL_CUTOFF + 1;
    first += (2 + 3 - first % 3) % 3;
    let b = root_floor(first);
    // For f(j)=(first+3j)^(-3/2), integral <= sum <= f(0)+integral.
    let qtail_lo = 2 * b / 3;
    let qtail_hi = add(add(weight_floor(first), 1), (2 * (b + 1) + 2) / 3);
    let progression = (add(qtotal, qtail_lo), add(add(qtotal, qcount), qtail_hi));
    (zeta, progression)
}
