//! Exact finite replay of fixed-block pumping conditions, not an automaton proof.

use num_bigint::BigInt;
use serde::Serialize;
use std::collections::BTreeSet;

fn affine(word: &[bool]) -> (i128, i128, i128) {
    let (mut a, mut b, mut d) = (1, 0, 1);
    for &odd in word {
        if odd {
            a *= 3;
            b = 3 * b + d;
        }
        d *= 2;
    }
    (a, b, d)
}

// The short-word replay takes at most six blocks of eight steps from 128.
// The orbit values and products in its direction identities fit in i128
// (each affine power factor is at most 3^48).
fn forward_small(word: &[bool], mut n: i128) -> Option<i128> {
    for &odd in word {
        if (n % 2 != 0) != odd {
            return None;
        }
        n = if odd { (3 * n + 1) / 2 } else { n / 2 };
    }
    Some(n)
}

fn backward_small(word: &[bool], mut n: i128) -> Option<i128> {
    for &odd in word.iter().rev() {
        if odd {
            let numerator = 2 * n - 1;
            if numerator % 3 != 0 {
                return None;
            }
            n = numerator / 3;
        } else {
            n *= 2;
        }
    }
    Some(n)
}

fn forward(word: &[bool], mut n: BigInt) -> Option<BigInt> {
    for &odd in word {
        if n.bit(0) != odd {
            return None;
        }
        n = if odd {
            (3u32 * n + 1u32) >> 1u32
        } else {
            n >> 1u32
        };
    }
    Some(n)
}

fn backward(word: &[bool], mut n: BigInt) -> Option<BigInt> {
    for &odd in word.iter().rev() {
        if odd {
            let numerator = 2u32 * n - 1u32;
            if &numerator % 3u32 != BigInt::ZERO {
                return None;
            }
            n = numerator / 3u32;
        } else {
            n <<= 1u32;
        }
    }
    Some(n)
}

fn valuation(mut n: BigInt, prime: u32) -> u32 {
    // Divisibility is unchanged by the sign of n.
    assert_ne!(n, BigInt::ZERO);
    let mut result = 0;
    while &n % prime == BigInt::ZERO {
        n /= prime;
        result += 1;
    }
    result
}

fn gcd<T>(mut a: T, mut b: T, zero: T) -> T
where
    T: PartialEq,
    for<'a> &'a T: std::ops::Rem<Output = T>,
{
    while b != zero {
        let remainder = &a % &b;
        a = b;
        b = remainder;
    }
    a
}

// Homogeneous Horner evaluation: the returned fraction need not be reduced
// for nonzero tests or for the difference of numerator/denominator valuations.
fn polynomial(coefficients: &[i32], num: &BigInt, den: &BigInt) -> (BigInt, BigInt) {
    let mut result = BigInt::ZERO;
    let mut denominator = BigInt::from(1);
    for (i, &coefficient) in coefficients.iter().rev().enumerate() {
        if i != 0 {
            denominator *= den;
        }
        result = result * num + coefficient * &denominator;
    }
    (result, denominator)
}

#[derive(Serialize)]
struct Lift {
    lift: u64,
    start_hex: String,
    end_hex: String,
    valuations: Vec<Vec<u32>>,
}

#[derive(Serialize)]
struct Witness<'a> {
    primes: &'a [u32],
    modulus: u64,
    polynomials_low_degree_first: &'a [&'a [i32]],
    odd_steps: u32,
    final_even_steps: u32,
    fixed_point: String,
    progression_hex: String,
    precision: VecPrecision,
    witnesses: Vec<Lift>,
}

// Preserve the order in which the Python replay inserts the prime keys.
struct VecPrecision(Vec<(u32, u32)>);

impl Serialize for VecPrecision {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (prime, exponent) in &self.0 {
            map.serialize_entry(prime, exponent)?;
        }
        map.end()
    }
}

fn polynomial_ranking_witness<'a>(
    primes: &'a [u32],
    modulus: u64,
    polynomials: &'a [&'a [i32]],
) -> Witness<'a> {
    let mut remaining = modulus;
    for &prime in primes {
        let p = u64::from(prime);
        while remaining % p == 0 {
            remaining /= p;
        }
    }
    assert!(remaining == 1 && primes.contains(&2) && primes.contains(&3));
    let period = primes
        .iter()
        .copied()
        .filter(|&p| p > 3)
        .fold(1, |l, p| l / gcd(l, p - 1, 0) * (p - 1));
    let mut j = period;
    let (a, b, d, num, den) = loop {
        let a = BigInt::from(3).pow(j);
        let b = &a - (BigInt::from(1) << j);
        let d = BigInt::from(1) << (j + 1);
        let mut num = b.clone();
        let mut den = &d - &a;
        if den < BigInt::ZERO {
            num = -num;
            den = -den;
        }
        let common = gcd(
            num.magnitude().clone(),
            den.magnitude().clone(),
            Default::default(),
        );
        let common = BigInt::from(common);
        num /= &common;
        den /= common;
        if j >= 2
            && polynomials
                .iter()
                .all(|f| polynomial(f, &num, &den).0 != BigInt::ZERO)
        {
            break (a, b, d, num, den);
        }
        j += period;
    };
    assert!(a > d && num < BigInt::ZERO);
    let mut precision = Vec::new();
    let mut progression = BigInt::from(1);
    for &prime in primes {
        assert_ne!(&den % prime, BigInt::ZERO);
        let local_max = polynomials
            .iter()
            .map(|f| {
                let (n, d) = polynomial(f, &num, &den);
                let vn = valuation(n, prime);
                let vd = valuation(d, prime);
                assert!(vn >= vd);
                vn - vd
            })
            .max()
            .unwrap();
        let exponent = 1.max(valuation(modulus.into(), prime)).max(1 + local_max);
        precision.push((prime, exponent));
        progression *= BigInt::from(prime).pow(exponent + if prime == 2 { j + 1 } else { 0 });
    }
    let inverse = den
        .modinv(&progression)
        .expect("invertible fixed point denominator");
    let residue = ((&num * inverse) % &progression + &progression) % &progression;
    let mut word = vec![true; j as usize];
    word.push(false);
    let witnesses = [1u64, 2, 1 << 40]
        .into_iter()
        .map(|lift| {
            let n = &residue + &progression * lift;
            let m = forward(&word, n.clone()).expect("witness follows its parity word");
            assert!(m > n);
            assert_eq!(&m % modulus, &n % modulus);
            assert_eq!(&d * &m, &a * &n + &b);
            let valuations = polynomials
                .iter()
                .map(|f| {
                    let before = polynomial(f, &n, &1.into()).0;
                    let after = polynomial(f, &m, &1.into()).0;
                    let row: Vec<_> = primes
                        .iter()
                        .map(|&p| valuation(before.clone(), p))
                        .collect();
                    assert!(
                        row.iter()
                            .copied()
                            .eq(primes.iter().map(|&p| valuation(after.clone(), p)))
                    );
                    row
                })
                .collect();
            Lift {
                lift,
                start_hex: format!("{n:#x}"),
                end_hex: format!("{m:#x}"),
                valuations,
            }
        })
        .collect();
    Witness {
        primes,
        modulus,
        polynomials_low_degree_first: polynomials,
        odd_steps: j,
        final_even_steps: 1,
        fixed_point: if den == 1.into() {
            num.to_string()
        } else {
            format!("{num}/{den}")
        },
        progression_hex: format!("{progression:#x}"),
        precision: VecPrecision(precision),
        witnesses,
    }
}

#[derive(Serialize)]
struct Report<'a> {
    all_checks_passed: bool,
    words: usize,
    max_word_length: u32,
    positive_endpoints_per_word: u32,
    max_repetitions: u32,
    direction_checks: u32,
    odd_prefix_pumping_checks: u32,
    positive_fixed_points_seen: BTreeSet<i128>,
    expanding_feature_family_checks: u32,
    polynomial_feature_witnesses: Vec<Witness<'a>>,
    scope: &'static str,
}

fn main() {
    let mut direction_checks = 0;
    let mut words = 0;
    let mut fixed_points = BTreeSet::new();
    for length in 1..=8 {
        for bits in 0..1 << length {
            let word: Vec<_> = (0..length).rev().map(|i| (bits >> i) & 1 != 0).collect();
            words += 1;
            let (a, b, d) = affine(&word);
            if d > a && b % (d - a) == 0 {
                let fixed = b / (d - a);
                if fixed > 0 {
                    assert_eq!(forward_small(&word, fixed), Some(fixed));
                    fixed_points.insert(fixed);
                }
            }
            for endpoint in 1..=128 {
                let delta = (d - a) * endpoint - b;
                let (mut left, mut right) = (Some(endpoint), Some(endpoint));
                for repeats in 0..=5 {
                    let (ar, dr) = (a.pow(repeats), d.pow(repeats));
                    assert_eq!(left.is_some(), delta % ar == 0);
                    assert_eq!(right.is_some(), delta % dr == 0);
                    if let Some(x) = left {
                        assert!(x > 0);
                        assert_eq!(ar * ((d - a) * x - b), dr * delta);
                    }
                    if let Some(x) = right {
                        assert!(x > 0);
                        assert_eq!(dr * ((d - a) * x - b), ar * delta);
                    }
                    direction_checks += 2;
                    left = left.and_then(|x| backward_small(&word, x));
                    right = right.and_then(|x| forward_small(&word, x));
                }
            }
        }
    }

    let mut pumping_checks = 0;
    let odds = [true; 128 + 16];
    for k in 1..=128usize {
        let endpoint = BigInt::from(3).pow(k as u32) - 1u32;
        assert_eq!(
            forward(&odds[..k], (BigInt::from(1) << k) - 1u32),
            Some(endpoint.clone())
        );
        for added in 1..=16 {
            assert!(backward(&odds[..k + added], endpoint.clone()).is_none());
            pumping_checks += 1;
        }
    }

    let mut feature_family_checks = 0;
    for modulus in [1u32, 2, 3, 9, 16, 25, 72, 1024, 65537] {
        for multiplier in [1u128, 2, 17, (1 << 80) + 1] {
            let s = BigInt::from(multiplier) * modulus;
            let (n, m) = (192u32 * &s - 5u32, 216u32 * &s - 5u32);
            assert_eq!(forward(&[true, true, false], n.clone()), Some(m.clone()));
            assert!(m > n && n > 2.into());
            assert_eq!(&n % modulus, &m % modulus);
            let features = |x: &BigInt| {
                [
                    valuation(x.clone(), 2),
                    valuation(x + 1u32, 2),
                    valuation(x.clone(), 3),
                    valuation(x + 1u32, 3),
                ]
            };
            assert_eq!(features(&n), features(&m));
            assert_eq!(features(&m), [0, 2, 0, 0]);
            feature_family_checks += 1;
        }
    }
    let polynomials: &[&[i32]] = &[
        &[0, 1],
        &[1, 1],
        &[5, 1],
        &[1, 1, 1],
        &[1, 0, 1],
        &[7, 5],
        &[1, 2, 1],
    ];
    let cases: &[(&[u32], u64)] = &[
        (&[2, 3], 1),
        (&[2, 3], 72),
        (&[2, 3, 5, 7], 2880),
        (&[2, 3, 5, 7, 11, 13], 720720),
        (&[2, 3, 17, 19], (1 << 20) * 3u64.pow(4) * 17 * 19),
    ];
    let report = Report {
        all_checks_passed: true,
        words,
        max_word_length: 8,
        positive_endpoints_per_word: 128,
        max_repetitions: 5,
        direction_checks,
        odd_prefix_pumping_checks: pumping_checks,
        positive_fixed_points_seen: fixed_points,
        expanding_feature_family_checks: feature_family_checks,
        polynomial_feature_witnesses: cases
            .iter()
            .map(|&(p, m)| polynomial_ranking_witness(p, m, polynomials))
            .collect(),
        scope: "Finite exact checks of both directions of the block divisibility criterion. Not an all-input convergence certificate or a formal automaton proof.",
    };
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
