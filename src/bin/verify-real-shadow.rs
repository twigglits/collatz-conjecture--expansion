//! Exact finite replay of the real/2-adic shadow separation example.
//! Infinite deductions and their scope are in APERIODIC-ATTEMPT.md §6.

use num_bigint::BigInt;
use serde::Serialize;

// Unreduced fractions with positive denominator; equality uses cross products.
struct Fraction {
    num: BigInt,
    den: BigInt,
}

impl Fraction {
    fn equals(&self, num: &BigInt, den: &BigInt) -> bool {
        &self.num * den == num * &self.den
    }

    fn subtract(&mut self, num: &BigInt, den: &BigInt) {
        self.num = &self.num * den - num * &self.den;
        self.den *= den;
    }
}

#[derive(Serialize)]
struct Sample {
    length: usize,
    ones: usize,
    residue_hex: String,
    real_error_numerator_bits: u64,
    real_error_denominator_bits: u64,
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    steps: usize,
    ones: usize,
    prefix: String,
    samples: Vec<Sample>,
    scope: &'static str,
}

fn verify() -> Replay {
    let mut y = Fraction {
        num: 2.into(),
        den: 1.into(),
    };
    let mut partial = Fraction {
        num: 0.into(),
        den: 1.into(),
    };
    let mut a = BigInt::from(2);
    let mut signed_sum_numerator = BigInt::from(0);
    let (mut pow3, mut pow5, mut pow13) = (BigInt::from(1), BigInt::from(1), BigInt::from(1));
    let mut ones = 0;
    let mut word = Vec::new();
    let mut samples = Vec::new();
    let mut previous = None::<(BigInt, BigInt)>;
    for t in 0usize..2000 {
        let dyadic = BigInt::from(1) << t;
        let modulus = &dyadic * 2u32;
        let bit = t == 0 || a < modulus;
        assert_eq!(bit, t == 0 || y.num < &y.den * 2u32);
        word.push(bit);
        if bit {
            a = 3u32 * a - &dyadic;
            signed_sum_numerator = 3u32 * signed_sum_numerator - &dyadic;
            pow3 *= 3u32;
            pow5 *= 5u32;
            pow13 *= 13u32;
            if t < 128 {
                partial.subtract(&dyadic, &BigInt::from(3).pow(ones as u32 + 1));
            }
            ones += 1;
        }
        // Separate rational state and branch update for the short replay.
        if t < 128 {
            if bit {
                y.num = 3u32 * y.num - &y.den;
            }
            y.den *= 2u32;
        }
        assert!(a.bit(0));
        assert!(modulus <= a && 2u32 * &a <= 5u32 * &modulus);
        assert!(&pow5 * &a <= 2u32 * &pow13);
        assert_eq!(signed_sum_numerator, &a - 2u32 * &pow3);
        if t < 128 {
            assert!(y.equals(&a, &modulus));
            assert!(partial.equals(&(&a - 2u32 * &pow3), &pow3));
        } else {
            y = Fraction {
                num: a.clone(),
                den: modulus.clone(),
            };
        }
        let length = t + 1;
        if [64, 128, 512, 2000].contains(&length) {
            let inv = pow3
                .modinv(&modulus)
                .expect("odd denominator is invertible");
            let residue = ((&signed_sum_numerator * inv) % &modulus + &modulus) % &modulus;
            assert!(residue.bit(0) && !BigInt::from(-2).bit(0));
            if let Some((old_modulus, old_residue)) = &previous {
                assert_eq!(&residue % old_modulus, *old_residue);
            }
            let mut x = residue.clone();
            for &expected in &word {
                assert_eq!(x.bit(0), expected);
                x = if x.bit(0) {
                    (3u32 * x + 1u32) / 2u32
                } else {
                    x / 2u32
                };
            }
            samples.push(Sample {
                length,
                ones,
                residue_hex: format!("{residue:#x}"),
                real_error_numerator_bits: a.bits(),
                real_error_denominator_bits: pow3.bits(),
            });
            previous = Some((modulus, residue));
        }
    }
    Replay {
        all_checks_passed: true,
        steps: word.len(),
        ones,
        prefix: word
            .iter()
            .take(100)
            .map(|&bit| if bit { '1' } else { '0' })
            .collect(),
        samples,
        scope: "Exact finite shadow and parity-prefix checks; not an integer counterexample to Collatz.",
    }
}

fn main() {
    println!("{}", serde_json::to_string_pretty(&verify()).unwrap());
}
