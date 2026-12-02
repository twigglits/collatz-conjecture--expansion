//! The three items that other Python scripts imported from `verify_syracuse_collision.py`
//! (`verify_horizon_transfer.py`, `verify_syracuse_diagonal.py` and `verify_syracuse_energy.py`
//! import `forward_laws`, `advance` and `overlap_functions`), with the exact rational type that
//! stands for `fractions.Fraction`.
#![allow(dead_code)]

use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::ops::{Add, Div, Mul, Sub};

/// An exact rational number, always reduced with a positive denominator, like `Fraction`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frac {
    num: BigInt,
    den: BigInt,
}

fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut a, mut b) = (a.abs(), b.abs());
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Frac {
    /// The reduced fraction `num/den`; the denominator must not be zero.
    pub fn new(num: BigInt, den: BigInt) -> Frac {
        assert!(!den.is_zero(), "zero denominator");
        let g = gcd(&num, &den);
        let (mut num, mut den) = (num / &g, den / &g);
        if den.sign() == Sign::Minus {
            num = -num;
            den = -den;
        }
        Frac { num, den }
    }

    /// The integer `n` as a fraction.
    pub fn int(n: impl Into<BigInt>) -> Frac {
        Frac { num: n.into(), den: BigInt::one() }
    }

    /// The numerator of the reduced fraction; it carries the sign.
    pub fn numerator(&self) -> &BigInt {
        &self.num
    }

    /// The denominator of the reduced fraction; it is positive.
    pub fn denominator(&self) -> &BigInt {
        &self.den
    }

    /// Whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    /// Whether the value is greater than zero.
    pub fn is_positive(&self) -> bool {
        self.num.sign() == Sign::Plus
    }

    /// The sum of the fractions, starting from zero.
    pub fn sum<I: IntoIterator<Item = Frac>>(items: I) -> Frac {
        items.into_iter().fold(Frac::int(0), |a, b| a + b)
    }
}

impl fmt::Display for Frac {
    /// Python's `str(Fraction)`: `3/4`, or `2` when the denominator is one.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.den.is_one() { write!(f, "{}", self.num) } else { write!(f, "{}/{}", self.num, self.den) }
    }
}

impl PartialOrd for Frac {
    fn partial_cmp(&self, other: &Frac) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Frac {
    fn cmp(&self, other: &Frac) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl Add for Frac {
    type Output = Frac;
    fn add(self, o: Frac) -> Frac {
        Frac::new(&self.num * &o.den + &o.num * &self.den, self.den * o.den)
    }
}

impl Sub for Frac {
    type Output = Frac;
    fn sub(self, o: Frac) -> Frac {
        Frac::new(&self.num * &o.den - &o.num * &self.den, self.den * o.den)
    }
}

impl Mul for Frac {
    type Output = Frac;
    fn mul(self, o: Frac) -> Frac {
        Frac::new(self.num * o.num, self.den * o.den)
    }
}

impl Div for Frac {
    type Output = Frac;
    fn div(self, o: Frac) -> Frac {
        Frac::new(self.num * o.den, self.den * o.num)
    }
}

/// `2^e` as an exact integer.
pub fn pow2(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("exponent fits")
}

/// `3^e` as an exact integer.
pub fn pow3(e: u64) -> BigInt {
    BigInt::from(3u32).pow(u32::try_from(e).expect("exponent fits"))
}

/// The residue of `x` modulo the positive `m`, never negative, like Python's `%`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    let r = x % m;
    if r.sign() == Sign::Minus { r + m } else { r }
}

/// A state `(p, q, c)` of the affine-pair recurrence.
pub type State = (u64, u64, BigInt);

/// The exact laws of the Syracuse step modulo `3^n`, for `n = 0..=levels` (needs `levels >= 2`).
pub fn forward_laws(levels: u64) -> Vec<Vec<Frac>> {
    let mut laws: Vec<Vec<Frac>> = vec![vec![Frac::int(1)]];
    for n in 1..=levels {
        let q = pow3(n);
        let qu = u128::try_from(&q).expect("modulus fits");
        let period = 2 * 3u64.pow(u32::try_from(n - 1).expect("level fits"));
        let denominator: BigInt = pow2(period) - BigInt::one();
        let weights: Vec<Frac> =
            (1..=period).map(|a| Frac::new(pow2(period - a), denominator.clone())).collect();
        let half = (qu + 1) / 2; // the inverse of 2 modulo the odd q
        let mut law = vec![Frac::int(0); usize::try_from(qu).expect("size fits")];
        for (x, mass) in laws.last().unwrap().iter().enumerate() {
            if mass.is_zero() {
                continue;
            }
            let mut y = (3 * u128::try_from(x).unwrap() + 1) % qu;
            for weight in &weights {
                y = y * half % qu;
                let slot = &mut law[usize::try_from(y).unwrap()];
                *slot = slot.clone() + mass.clone() * weight.clone();
            }
        }
        assert!(Frac::sum(law.iter().cloned()) == Frac::int(1));
        assert!(law.iter().enumerate().all(|(x, mass)| mass.is_positive() == (x % 3 != 0)));
        let third = law.len() / 3;
        for x in 0..third {
            let total = Frac::sum(law.iter().skip(x).step_by(third).cloned());
            assert!(total == laws.last().unwrap()[x]);
        }
        laws.push(law);
    }
    assert!(laws[1] == vec![Frac::int(0), Frac::new(1.into(), 3.into()), Frac::new(2.into(), 3.into())]);
    let expected = [0, 8, 16, 0, 11, 4, 0, 2, 22].map(|x| Frac::new(x.into(), 63.into()));
    assert!(laws[2] == expected.to_vec());
    laws
}

/// The successor state `(p + a - h, q + b - h, 2^(a+b-h) * (2^q + c - 2^p)/3)` with `h = min(p+a, q+b)`.
pub fn advance(s: &State, a: u64, b: u64) -> State {
    let (p, q, c) = s;
    let numerator: BigInt = pow2(*q) + c - pow2(*p);
    assert!((&numerator % BigInt::from(3)).is_zero() && a >= 1 && b >= 1);
    let pa = p.checked_add(a).expect("no overflow");
    let qb = q.checked_add(b).expect("no overflow");
    let h = pa.min(qb);
    let ab = a.checked_add(b).expect("no overflow");
    assert!(ab > h);
    (pa - h, qb - h, pow2(ab - h) * (numerator / 3))
}

/// The overlap function `pair(n, s)`: the exact overlap of level `n` at state `s`, memoized.
pub fn overlap_functions(laws: &[Vec<Frac>]) -> impl FnMut(usize, &State) -> Frac + '_ {
    let mut cache: HashMap<(usize, BigInt, BigInt), Frac> = HashMap::new();
    move |n, s| {
        let (p, q, c) = s;
        let modulus = pow3(u64::try_from(n).expect("level fits") + 1);
        let half: BigInt = (&modulus + BigInt::one()) / BigInt::from(2);
        let inv = half.modpow(&BigInt::from(*p), &modulus);
        let alpha = modulo(&(pow2(*q) % &modulus * &inv), &modulus);
        let tau = modulo(&(c * &inv), &modulus);
        let three = BigInt::from(3);
        let t: BigInt = &alpha + &tau - BigInt::one();
        if !(&t % &three).is_zero() {
            return Frac::int(0);
        }
        let third = &modulus / &three;
        let key = (n, &alpha % &third, modulo(&(t / &three), &third));
        if let Some(value) = cache.get(&key) {
            return value.clone();
        }
        let law = &laws[n];
        let size = u128::try_from(law.len()).unwrap();
        let (alpha, beta) = (u128::try_from(&key.1).unwrap(), u128::try_from(&key.2).unwrap());
        let mut total = Frac::int(0);
        for (x, mass) in law.iter().enumerate() {
            if mass.is_zero() {
                continue;
            }
            let index = usize::try_from((alpha * u128::try_from(x).unwrap() + beta) % size).unwrap();
            total = total + mass.clone() * law[index].clone();
        }
        let value = Frac::int(size) * total;
        cache.insert(key, value.clone());
        value
    }
}
