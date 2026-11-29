//! Exact finite replay of the separated-block binary-window identities.

use num_bigint::BigUint;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::HashMap;

const WEIGHTS: [i64; 4] = [2, 1, 1, 1];

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) {
        (n * 3u32 + 1u32) >> 1
    } else {
        n >> 1
    }
}

type Counts = HashMap<u64, i64>;

fn counts(n: &BigUint, width: u32) -> Counts {
    assert!(n.bits() > 0 && (1..=64).contains(&width));
    let mask = u64::MAX >> (64 - width);
    let mut result = Counts::new();
    // The leading width-1 zeros are implicit in the initial window. Count
    // one window per bit of n, then shift in the trailing width-1 zeros.
    let mut window = 0;
    for bit in (0..n.bits()).rev() {
        window = ((window << 1) | u64::from(n.bit(bit))) & mask;
        *result.entry(window).or_default() += 1;
    }
    for _ in 1..width {
        window = (window << 1) & mask;
        *result.entry(window).or_default() += 1;
    }
    result
}

fn add_scaled(total: &mut Counts, factor: i64, vector: &Counts) {
    for (&key, &value) in vector {
        *total.entry(key).or_default() += factor * value;
    }
}

fn integer_digest(starts: &[BigUint; 4], ends: &[BigUint; 4]) -> String {
    // Match json.dumps(..., sort_keys=True): keys are alphabetical, with
    // spaces after separators. All elements are decimal strings.
    fn quoted_decimals(values: &[BigUint; 4]) -> String {
        values
            .iter()
            .map(|n| format!("\"{n}\""))
            .collect::<Vec<_>>()
            .join(", ")
    }
    let payload = format!(
        "{{\"ends\": [{}], \"starts\": [{}]}}",
        quoted_decimals(ends),
        quoted_decimals(starts)
    );
    format!("{:x}", Sha256::digest(payload))
}

#[derive(Serialize)]
struct Case {
    width: u32,
    exponent: u64,
    minimum_start_bits: u64,
    maximum_endpoint_bits: u64,
    integers_sha256: String,
}

#[derive(Serialize)]
struct Report {
    all_checks_passed: bool,
    block_law_checks: usize,
    family_vector_checks: usize,
    certificate_weights: [i64; 4],
    cases: Vec<Case>,
    scope: &'static str,
}

fn verify() -> Report {
    let mut cases = Vec::new();
    let mut block_law_checks = 0;
    for width in 1..=64 {
        for (a, b) in [(1u32, 1u32), (3, 9), (7, 21), (85, 32), (187, 211)] {
            let (a, b) = (BigUint::from(a), BigUint::from(b));
            // Include the minimum gap allowed by the separated-block law.
            for extra in [0, 1, 17] {
                let k = b.bits() + u64::from(width) - 1 + extra;
                let n = (&a << k) + &b;
                assert_eq!(n.bits(), a.bits() + k);
                let n_counts = counts(&n, width);
                let mut residual = n_counts.clone();
                add_scaled(&mut residual, -1, &counts(&a, width));
                add_scaled(&mut residual, -1, &counts(&b, width));
                *residual.entry(0).or_default() -= extra as i64;
                assert!(residual.values().all(|&value| value == 0));

                let mut residual = counts(&(&n << 1u32), width);
                add_scaled(&mut residual, -1, &n_counts);
                *residual.entry(0).or_default() -= 1;
                assert!(residual.values().all(|&value| value == 0));
                block_law_checks += 1;
            }
        }
        for k in [u64::from(width) + 5, u64::from(width) + 23, 4096] {
            let q = BigUint::from(1u32) << k;
            let starts = [(2u32, 2u32), (2, 21), (6, 9), (14, 1)].map(|(a, b)| &q * a + b);
            let ends = [(1u32, 1u32), (3, 32), (9, 14), (21, 2)].map(|(a, b)| &q * a + b);
            assert_eq!(starts.each_ref().map(step), ends);
            let mut bits_delta = 0;
            let mut residual = Counts::new();
            for ((a, b), weight) in starts.iter().zip(&ends).zip(WEIGHTS) {
                bits_delta += weight * (b.bits() as i64 - a.bits() as i64);
                add_scaled(&mut residual, weight, &counts(b, width));
                add_scaled(&mut residual, -weight, &counts(a, width));
            }
            assert_eq!(bits_delta, 0);
            assert!(residual.values().all(|&value| value == 0));
            cases.push(Case {
                width,
                exponent: k,
                minimum_start_bits: starts.iter().map(BigUint::bits).min().unwrap(),
                maximum_endpoint_bits: ends.iter().map(BigUint::bits).max().unwrap(),
                integers_sha256: integer_digest(&starts, &ends),
            });
        }
    }
    Report {
        all_checks_passed: true,
        block_law_checks,
        family_vector_checks: cases.len(),
        certificate_weights: WEIGHTS,
        cases,
        scope: "Finite exact window-count replay; the universal block-score contradiction is kernel proved, and its all-window real-score interpretation is written. Not a Collatz proof.",
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("{}", serde_json::to_string_pretty(&verify())?);
    Ok(())
}
