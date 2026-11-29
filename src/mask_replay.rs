//! Exact helpers for the mask replays. `catalog` and `require` also mirror
//! the Python helpers imported by `verify_explicit_log_gap.py`.

// Each binary includes this module and uses only the helpers it needs.
#![allow(dead_code)]

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::Serialize;
use serde_json::Number;

pub fn json_integer(n: &BigUint) -> Number {
    n.to_string().parse().expect("valid JSON integer")
}

pub fn print_report(report: &impl Serialize) {
    println!("{}", serde_json::to_string_pretty(report).expect("serialize replay report"));
}

pub fn require(condition: bool, description: &str) {
    assert!(condition, "{description}");
}

pub fn pow2(exponent: usize) -> BigUint {
    BigUint::one() << exponent
}

pub fn pow3(exponent: usize) -> BigUint {
    BigUint::from(3_u8).pow(u32::try_from(exponent).expect("replay exponent fits u32"))
}

pub fn catalog(m: usize) -> BigUint {
    pow2(21 * (m + 1) / 80 + 3) * (m + 4)
}

pub fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub fn gcd_big(mut a: BigUint, mut b: BigUint) -> BigUint {
    while !b.is_zero() {
        let remainder = a % &b;
        (a, b) = (b, remainder);
    }
    a
}

pub fn mechanical_word(k: usize, n: usize) -> Vec<usize> {
    (0..k).map(|i| (i + 1) * n / k - i * n / k).collect()
}

pub fn numerator(word: &[usize]) -> BigUint {
    let mut value = BigUint::zero();
    let mut power = BigUint::one();
    for &h in word {
        value = value * 3_u8 + &power;
        power <<= h;
    }
    value
}
