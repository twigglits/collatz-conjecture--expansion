//! Exact finite part of docs/SYNCHRONIZED-PACKING.md. Prints to stdout.
//! The separate Lean replay builds its initial table by reversing odd steps.
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::collections::BTreeSet;

const D: usize = 16;
const FLOOR_BITS: usize = 71;
const LAST: usize = 420;
const SCALE: u64 = 1_000_000_000_000;

// Count (number of odd steps, endpoint residue) pairs first attainable
// at depth d. The endpoint of a word from [0,2^d) is already in [0,3^j).
fn fresh_endpoints(depth: usize) -> Vec<u64> {
    let mut seen = BTreeSet::new();
    let mut row = vec![0; depth + 1];
    for d in 1..=depth {
        for x in (1..1u64 << d).step_by(2) {
            let mut y = x;
            let mut j = 0;
            for _ in 0..d {
                if y % 2 == 1 {
                    y = 3 * y + 1;
                    j += 1;
                }
                y /= 2;
            }
            assert!(y < 3u64.pow(j as u32));
            if seen.insert((j, y)) && d == depth {
                row[j] += 1;
            }
        }
    }
    row
}

fn horizon(l: usize) -> usize {
    if l <= 74 {
        l - 33
    } else {
        (200 * l - 420) / 317
    }
}

fn price(d: usize) -> u64 {
    [100, 100, 84, 76, 73][d.min(4)]
}

fn advance(row: &mut Vec<BigUint>, floor_bits: Option<usize>) {
    row.push(BigUint::zero());
    for j in (1..row.len()).rev() {
        let (prev, curr) = row.split_at_mut(j);
        curr[0] += &prev[j - 1];
    }
    if let Some(bits) = floor_bits {
        let mut p = BigUint::one();
        let bound = BigUint::one() << bits;
        for val in row {
            if p > bound {
                break;
            }
            *val = BigUint::zero();
            p *= 3u8;
        }
    }
}

// For the first twelve octaves discard prefixes at height at most
// the verified floor even when started from the top of the octave.
fn octave(l: usize, initial: &[u64]) -> u64 {
    let k = horizon(l);
    assert!(D <= k && 317 * k < 200 * l);
    let mut row: Vec<_> = initial.iter().copied().map(BigUint::from).collect();
    let mut sum = BigUint::zero();
    for i in D + 1..=l {
        let bits = if l < 84 {
            (FLOOR_BITS + i).checked_sub(l)
        } else {
            None
        };
        advance(&mut row, bits);
        let n: BigUint = row.iter().skip(k + 1).sum();
        sum += (n * price(l - i)) << (l - i);
    }
    let den = BigUint::from(200 * l - 317 * k) << l;
    ((sum * (2 * SCALE) + &den - 1u8) / den).to_u64().unwrap()
}

fn power_checks() {
    let p = |x: u64, n| BigUint::from(x).pow(n);
    assert!(p(3 * (1 << 14) + 1, 200) < p(2, 14 * 200 + 317));
    assert!(p(1350, 100) * p(10, 63) < p(967, 100) * p(17, 63));
    assert!(p(967, 421) * 6u8 * 1000u32 * 5000u32 < p(1000, 421) * 33u8);
}

fn main() {
    power_checks();
    let initial = fresh_endpoints(D);
    let screened: u64 = (72..84).map(|l| octave(l, &initial)).sum();
    let rest: u64 = (84..=LAST).map(|l| octave(l, &initial)).sum();
    assert!((screened + rest) * 1000 < 249 * SCALE);
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "fresh_endpoints_at_16": initial,
            "scale": SCALE,
            "rounded_up_72_to_83": screened,
            "rounded_up_84_to_420": rest,
            "rounded_up_72_to_420": screened + rest,
            "tail_bound": "1/5000",
            "reciprocal_bound": "1/4",
            "scope": "Finite arithmetic only. Assumes the external floor and written packing argument."
        })).unwrap()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_occurrences() {
        assert_eq!(fresh_endpoints(1), [0, 1]);
        assert_eq!(fresh_endpoints(3), [0, 0, 2, 1]);
        assert_eq!(
            fresh_endpoints(D),
            [
                0, 0, 0, 0, 0, 0, 3, 142, 878, 2122, 2543, 1907, 991, 364, 91, 15, 1
            ]
        );
    }

    #[test]
    fn tail_choices() {
        power_checks();
        for l in 75..=LAST + 317 {
            let k = horizon(l);
            assert!((420..737).contains(&(200 * l - 317 * k)));
            assert!(100 * (k + 3) >= 63 * l);
        }
    }

    #[test]
    fn strict_cut() {
        let mut row = vec![1u32.into(), 1u32.into()];
        advance(&mut row, Some(0));
        assert_eq!(row, vec![0u32.into(), 2u32.into(), 1u32.into()]);
    }
}
