//! Exact finite partition and interval transport checks for first-passage packing.

use num_bigint::BigUint;
use serde::Serialize;
use serde_json::Number;
use std::collections::{HashMap, HashSet};

fn shortcut(n: BigUint) -> BigUint {
    if n.bit(0) {
        (n * 3u32 + 1u32) >> 1usize
    } else {
        n >> 1usize
    }
}

fn survivors(length: usize, slack: usize) -> BigUint {
    let one = BigUint::from(1u32);
    let mut p3 = vec![one.clone()];
    for j in 0..length {
        p3.push(&p3[j] * 3u32);
    }
    let mut counts = vec![one.clone()];
    for t in 1..=length {
        let mut new = vec![BigUint::default(); t + 1];
        let threshold = &one << t;
        for j in 0..=t {
            if (&p3[j] << slack) >= threshold {
                if j < t {
                    new[j] += &counts[j];
                }
                if j > 0 {
                    new[j] += &counts[j - 1];
                }
            }
        }
        counts = new;
    }
    counts.into_iter().sum()
}

#[derive(Serialize)]
struct SurvivorCount {
    length: usize,
    slack: usize,
    surviving_words: Number,
}

#[derive(Serialize)]
struct Report {
    all_checks_passed: bool,
    image_checks: usize,
    partition_checks: usize,
    survivor_counts: Vec<SurvivorCount>,
    scope: &'static str,
}

fn main() {
    let mut image_checks = 0;
    let mut partition_checks = 0;
    for ell in 2..=10 {
        // Only the quotient, iterates and image endpoints need BigUint here.
        let width = 1u32 << ell;
        for q in [
            BigUint::from(0u32),
            BigUint::from(7u32),
            (BigUint::from(1u32) << 80usize) + 3u32,
        ] {
            let next_q = &q + 1u32;
            let block_start = &q * width;
            for b in 1..ell {
                let mut groups = HashMap::new();
                let mut survivors_seen = 0u32;
                let mut parity_codes = HashSet::new();
                for offset in 0..width {
                    let mut x = &block_start + offset;
                    let mut j = 0;
                    let mut first = None;
                    let mut code = 0;
                    for t in 1..=ell {
                        let bit = u32::from(x.bit(0));
                        code |= bit << (t - 1);
                        j += bit;
                        x = shortcut(x);
                        let weight = 3u32.pow(j);
                        let size = (1u32 << (ell - t)) * weight;
                        assert!(&q * size <= x && x < &next_q * size);
                        image_checks += 1;
                        if first.is_none() && (weight << b) < (1u32 << t) {
                            assert_eq!(bit, 0);
                            assert!((1u32 << t) <= (weight << (b + 1)));
                            assert!(size < (1u32 << (ell - b)));
                            assert_eq!(*groups.entry(t).or_insert(j), j);
                            first = Some(t);
                        }
                    }
                    parity_codes.insert(code);
                    survivors_seen += u32::from(first.is_none());
                }
                assert_eq!(parity_codes.len(), width as usize);
                assert_eq!(BigUint::from(survivors_seen), survivors(ell, b));
                assert!(groups.len() <= ell);
                partition_checks += 1;
            }
        }
    }

    let survivor_counts = [16, 32, 64, 128, 256, 512, 1024]
        .into_iter()
        .map(|length| {
            let slack = 4;
            let count = survivors(length, slack);
            SurvivorCount {
                length,
                slack,
                // serde_json's arbitrary_precision feature emits an exact JSON number.
                surviving_words: count.to_str_radix(10).parse().unwrap(),
            }
        })
        .collect();
    let report = Report {
        all_checks_passed: true,
        image_checks,
        partition_checks,
        survivor_counts,
        scope: "Finite exact transport and word-count checks. No numerical claim about the unspecified universal constant.",
    };
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
