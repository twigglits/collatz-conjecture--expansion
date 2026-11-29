//! Shared exact arithmetic for the linear and quadratic valuation rank replays.

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use serde::Deserialize;
use serde_json::{Number, Value};
use std::{fs, path::Path};

pub type Features = [u32; 4];
pub type Row = (Vec<i128>, bool);

#[derive(Deserialize)]
pub struct Pattern {
    pub seed: Number,
    modulus: Number,
    source: Features,
    neighbors: Vec<Neighbor>,
}

#[derive(Deserialize)]
struct Neighbor {
    kind: Kind,
    slope: Number,
    seed: Number,
    features: Features,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Odd,
    Even,
    Double,
    Inverse,
}

pub fn load(path: &str) -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

pub fn integer(n: &Number) -> BigInt {
    n.to_string().parse().expect("expected a JSON integer")
}

fn valuation(mut n: BigInt, p: u32) -> u32 {
    assert!(n.is_positive() && [2, 3].contains(&p));
    let mut k = 0;
    while (&n % p).is_zero() {
        n /= p;
        k += 1;
    }
    k
}

pub fn features(n: &BigInt) -> Features {
    let next = n + 1u32;
    [
        valuation(n.clone(), 2),
        valuation(next.clone(), 2),
        valuation(n.clone(), 3),
        valuation(next, 3),
    ]
}

fn step(n: &BigInt) -> BigInt {
    if n.bit(0) {
        (3u32 * n + 1u32) / 2u32
    } else {
        n / 2u32
    }
}

fn stable(slope: &BigInt, seed: &BigInt, expected: Features) {
    assert_eq!(features(seed), expected);
    // A multiple of p^(k+1) preserves exact valuation k for every quotient.
    for (p, k) in [2u32, 2, 3, 3].into_iter().zip(expected) {
        assert!((slope % BigInt::from(p).pow(k + 1)).is_zero());
    }
}

pub fn reconstruct(
    patterns: &[Pattern],
    forward_only_at_multiples_of_three: bool,
    expand: impl Fn(Features) -> Vec<i128>,
) -> (Vec<Vec<Row>>, usize) {
    use Kind::*;
    let qs = [0, 1, 2, 17]
        .map(BigInt::from)
        .into_iter()
        .chain([(BigInt::from(1) << 80usize) + 13u32])
        .collect::<Vec<_>>();
    let mut rows = Vec::new();
    let mut lifted_checks = 0;
    for pattern in patterns {
        let n = integer(&pattern.seed);
        let modulus = integer(&pattern.modulus);
        let source = pattern.source;
        assert!(modulus.is_positive() && (&modulus % 6u32).is_zero());
        stable(&modulus, &n, source);
        let mut kinds = vec![if n.bit(0) { Odd } else { Even }, Double];
        if &n % 3u32 == BigInt::from(2) {
            kinds.push(Inverse);
        }
        assert!(pattern.neighbors.iter().map(|v| &v.kind).eq(&kinds));
        let mut options = Vec::new();
        for v in &pattern.neighbors {
            let slope = integer(&v.slope);
            let seed = integer(&v.seed);
            stable(&slope, &seed, v.features);
            let logs = match v.kind {
                Odd => {
                    assert_eq!(2u32 * &slope, 3u32 * &modulus);
                    assert_eq!(2u32 * &seed, 3u32 * &n + 1u32);
                    [0, -1]
                }
                Even => {
                    assert_eq!(2u32 * &slope, modulus);
                    assert_eq!(2u32 * &seed, n);
                    [1, 0]
                }
                Double => {
                    assert_eq!(slope, 2u32 * &modulus);
                    assert_eq!(seed, 2u32 * &n);
                    [-1, 0]
                }
                Inverse => {
                    assert_eq!(3u32 * &slope, 2u32 * &modulus);
                    assert_eq!(3u32 * &seed, 2u32 * &n - 1u32);
                    assert!(!slope.bit(0) && seed.bit(0));
                    [0, 1]
                }
            };
            let forward = matches!(v.kind, Odd | Even);
            for q in &qs {
                let x = &modulus * q + &n;
                let y = &slope * q + &seed;
                assert!(features(&x) == source && features(&y) == v.features);
                if forward {
                    assert_eq!(step(&x), y);
                } else {
                    assert_eq!(step(&y), x);
                }
                lifted_checks += 1;
            }
            // The quadratic argument restricts these rows, but still
            // checks all of their lifted edges before discarding any.
            if forward_only_at_multiples_of_three && (&n % 3u32).is_zero() && !forward {
                continue;
            }
            let delta = expand(source)
                .into_iter()
                .zip(expand(v.features))
                .map(|(x, y)| x - y);
            options.push((logs.into_iter().chain(delta).collect(), v.kind != Inverse));
        }
        rows.push(options);
    }
    (rows, lifted_checks)
}

pub fn check_certificates(
    data: &Value,
    base: &[Row],
    rows: &[Vec<Row>],
    expected: usize,
    width: usize,
) -> (usize, Number) {
    assert_eq!(data["rows"], serde_json::to_value(rows).unwrap());
    // Cartesian product in Python's itertools.product order.
    let mut choices = vec![Vec::new()];
    for row in rows {
        choices = choices
            .into_iter()
            .flat_map(|prefix| {
                (0..row.len()).map(move |j| {
                    let mut next = prefix.clone();
                    next.push(j);
                    next
                })
            })
            .collect();
    }
    assert_eq!(choices.len(), expected);
    let certificates = data["certificates"].as_array().unwrap();
    assert_eq!(certificates.len(), choices.len());
    let mut maximum = BigInt::ZERO;
    for (cert, choice) in certificates.iter().zip(&choices) {
        assert_eq!(cert["choices"], serde_json::to_value(choice).unwrap());
        let inequalities: Vec<_> = base
            .iter()
            .chain(choice.iter().enumerate().map(|(i, &j)| &rows[i][j]))
            .collect();
        let weights = cert["weights"].as_array().unwrap();
        assert_eq!(weights.len(), base.len() + rows.len());
        assert_eq!(weights.len(), inequalities.len());
        let weights: Vec<_> = weights
            .iter()
            .map(|w| {
                let w = integer(w.as_number().expect("expected a JSON integer weight"));
                assert!(!w.is_negative());
                if w > maximum {
                    maximum = w.clone();
                }
                w
            })
            .collect();
        for j in 0..width {
            let total: BigInt = weights
                .iter()
                .zip(&inequalities)
                .map(|(w, (row, _))| w * row[j])
                .sum();
            assert!(total.is_zero());
        }
        let strict_weight: BigInt = weights
            .iter()
            .zip(&inequalities)
            .filter(|(_, (_, strict))| *strict)
            .map(|(w, _)| w)
            .sum();
        assert!(strict_weight.is_positive());
    }
    (choices.len(), maximum.to_string().parse().unwrap())
}
