//! Exhaustive finite inverse-fibre counts and exact shifted certificate replay.

use num_bigint::BigUint;
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

const MAX_DEPTH: usize = 20;

#[derive(Deserialize)]
struct Certificate {
    depth: usize,
    weight: usize,
    endpoint: u64,
    members: Vec<u64>,
}

// For n < 2^20 and k <= 20, even the upper bound obtained by iterating
// n -> 3n + 1 stays below 3^20 * 2^20, so u64 is exact here.
fn endpoint(mut n: u64, depth: usize) -> (usize, u64) {
    let mut weight = 0;
    for _ in 0..depth {
        if n & 1 != 0 {
            weight += 1;
            n = (3 * n + 1) >> 1;
        } else {
            n >>= 1;
        }
    }
    (weight, n)
}

fn shifted_endpoint(mut n: BigUint, depth: usize) -> (usize, BigUint) {
    let mut weight = 0;
    for _ in 0..depth {
        if n.bit(0) {
            weight += 1;
            n = n * 3u32 + 1u32;
        }
        n >>= 1u32;
    }
    (weight, n)
}

#[derive(Serialize)]
struct Record {
    depth: usize,
    maximizing_weight: usize,
    endpoint: u64,
    maximum_multiplicity: u64,
    weighted_pigeonhole_bound: u64,
    weightwise_pigeonhole_bound: u64,
    weight_histogram: Vec<u64>,
}

#[derive(Serialize)]
struct Report {
    all_checks_passed: bool,
    certificate_members: usize,
    shifted_member_checks: usize,
    enumerated_depths: [usize; 2],
    residue_inputs: u64,
    records: Vec<Record>,
    scope: &'static str,
}

struct Fibre {
    count: u64,
    first_residue: u64,
}

fn verify(certificate: Certificate) -> Report {
    let Certificate {
        depth,
        weight,
        endpoint: target,
        members,
    } = certificate;
    assert_eq!((depth, weight, target), (16, 4, 2));
    assert_eq!(members.len(), 48);
    assert_eq!(members.iter().collect::<HashSet<_>>().len(), 48);
    assert!(
        members
            .iter()
            .all(|&n| { 0 < n && n < (1 << depth) && endpoint(n, depth) == (weight, target) })
    );

    let one = BigUint::from(1u32);
    let mut shifted_member_checks = 0;
    for q in [
        BigUint::from(0u32),
        one.clone(),
        BigUint::from(2u32),
        BigUint::from(17u32),
        (&one << 128u32) + &one,
        (&one << 256u32) - &one,
    ] {
        let lower = &q << depth;
        let upper = (&q + &one) << depth;
        let expected = (weight, &q * 3u64.pow(weight as u32) + target);
        let lifted: Vec<_> = members.iter().map(|&n| &lower + n).collect();
        assert_eq!(lifted.iter().collect::<HashSet<_>>().len(), 48);
        for n in lifted {
            assert!(lower <= n && n < upper);
            assert_eq!(shifted_endpoint(n, depth), expected);
            shifted_member_checks += 1;
        }
    }

    let powers_of_three: Vec<_> = (0..=MAX_DEPTH).map(|j| 3u64.pow(j as u32)).collect();
    let mut binomial_row = vec![1u64];
    let mut records = Vec::new();
    let mut residue_inputs = 0;
    for k in 1..=MAX_DEPTH {
        let residue_count = 1u64 << k;
        let mut fibres = HashMap::new();
        for n in 0..residue_count {
            fibres
                .entry(endpoint(n, k))
                .or_insert(Fibre {
                    count: 0,
                    first_residue: n,
                })
                .count += 1;
        }
        residue_inputs += residue_count;

        let mut histogram = vec![0; k + 1];
        for (&(j, y), fibre) in &fibres {
            assert!(y < powers_of_three[j]);
            histogram[j] += fibre.count;
        }
        // Advance Pascal's triangle independently of the enumeration.
        binomial_row.push(0);
        for j in (1..=k).rev() {
            binomial_row[j] += binomial_row[j - 1];
        }
        assert_eq!(histogram, binomial_row);
        let four_to_k = 4u64.pow(k as u32);
        assert_eq!(
            (0..=k)
                .map(|j| histogram[j] * powers_of_three[k - j])
                .sum::<u64>(),
            four_to_k
        );

        // Python's max picks the first inserted key on ties. This is the
        // fibre with the least input residue among the maximizing fibres.
        let (&(j, y), best) = fibres
            .iter()
            .max_by_key(|(_, fibre)| (fibre.count, Reverse(fibre.first_residue)))
            .unwrap();
        let weighted_lower = four_to_k.div_ceil((k as u64 + 1) * powers_of_three[k]);
        let weightwise_lower = (0..=k)
            .map(|j| binomial_row[j].div_ceil(powers_of_three[j]))
            .max()
            .unwrap();
        assert!(weighted_lower <= weightwise_lower && weightwise_lower <= best.count);
        if k == depth {
            assert_eq!(best.count, members.len() as u64);
            assert_eq!(fibres[&(weight, target)].count, members.len() as u64);
        }
        records.push(Record {
            depth: k,
            maximizing_weight: j,
            endpoint: y,
            maximum_multiplicity: best.count,
            weighted_pigeonhole_bound: weighted_lower,
            weightwise_pigeonhole_bound: weightwise_lower,
            weight_histogram: histogram,
        });
    }
    Report {
        all_checks_passed: true,
        certificate_members: members.len(),
        shifted_member_checks,
        enumerated_depths: [1, MAX_DEPTH],
        residue_inputs,
        records,
        scope: "Exact finite enumeration through depth 20. Universal 48-member shifts are kernel proved; the all-depth exponential lower bound is written. Not a Collatz proof.",
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("results/inverse-fibre-growth/certificate.json");
    let certificate = serde_json::from_slice(&fs::read(path)?)?;
    println!("{}", serde_json::to_string_pretty(&verify(certificate))?);
    Ok(())
}
