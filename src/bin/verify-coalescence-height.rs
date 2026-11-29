//! Exact finite coalescence replay; the search gives no universal upper bound.

use num_bigint::BigUint;
use serde::Serialize;
use serde_json::Number;
use std::collections::{HashMap, HashSet};

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) {
        (3u32 * n + 1u32) >> 1u32
    } else {
        n >> 1u32
    }
}

#[derive(Serialize)]
struct Region {
    region: Vec<Number>,
    disjoint_prefix: Vec<Number>,
    first_meeting_forward_time: u32,
    first_meeting_value: Number,
    first_coefficient_drop: u32,
}

fn number(n: BigUint) -> Number {
    n.to_string().parse().expect("exact JSON integer")
}

fn finite_region() -> Region {
    let mut region = HashSet::new();
    for n in 1..27u32 {
        let mut x = BigUint::from(n);
        while region.insert(x.clone()) {
            x = step(&x);
        }
    }
    assert!(region.iter().all(|n| region.contains(&step(n))));
    let mut path = Vec::new();
    let mut n = BigUint::from(27u32);
    while !region.contains(&n) {
        path.push(n.clone());
        n = step(&n);
    }
    assert_eq!(
        (region.len(), path.len(), &n),
        (34, 59, &BigUint::from(23u32))
    );
    let mut x = BigUint::from(27u32);
    let mut odd_count = 0;
    let mut first_drop = None;
    for t in 1..=59u32 {
        odd_count += u32::from(x.bit(0));
        x = step(&x);
        if BigUint::from(3u32).pow(odd_count) < BigUint::from(1u32) << t && first_drop.is_none() {
            first_drop = Some(t);
        }
    }
    assert_eq!(first_drop, Some(59));
    let mut sorted: Vec<_> = region.into_iter().collect();
    sorted.sort_unstable();
    Region {
        region: sorted.into_iter().map(number).collect(),
        disjoint_prefix: path.into_iter().map(number).collect(),
        first_meeting_forward_time: 59,
        first_meeting_value: number(n),
        first_coefficient_drop: first_drop.unwrap(),
    }
}

#[derive(Serialize)]
struct CrtWitness {
    horizon: u32,
    start: Number,
}

fn crt_witnesses() -> Vec<CrtWitness> {
    (1..=256u32)
        .map(|k| {
            let p = BigUint::from(1u32) << k;
            let q = BigUint::from(3u32).pow(k);
            let inverse = q.modinv(&p).expect("3^k is invertible modulo 2^k");
            let n = &q * ((&p - inverse) % &p);
            assert!(q <= n && n < BigUint::from(6u32).pow(k));
            assert_eq!((&n + 1u32) % p, BigUint::ZERO);
            assert_eq!(&n % q, BigUint::ZERO);
            CrtWitness {
                horizon: k,
                start: number(n),
            }
        })
        .collect()
}

#[derive(Serialize)]
struct MeetingRecord {
    start: u32,
    minimum_horizon: u32,
    a: u32,
    b: u32,
    smaller_start: u32,
    common_value: Number,
    ceil_log2_start: u32,
    ratio_numerator: u32,
    ratio_denominator: u32,
}

#[derive(Serialize)]
struct MeetingSearch {
    limit: u32,
    search_horizon: u32,
    exact_meeting_horizon_records: Vec<MeetingRecord>,
    starts_with_earlier_meeting_than_descent: u32,
    unresolved: Vec<u32>,
    diagnostic_node_count: usize,
    scope: &'static str,
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn exact_meeting_search(limit: u32, horizon: u32) -> MeetingSearch {
    // Each entry holds the shortest b from any smaller start. Later repeats
    // cannot shorten a meeting time; ties at b keep the smaller start.
    let mut predecessors = HashMap::<BigUint, (u32, u32)>::new();
    let mut maximum_ratio = (0, 1);
    let mut records = Vec::new();
    let mut unresolved = Vec::new();
    let mut improvement_count = 0;
    for n in 1..=limit {
        let start = BigUint::from(n);
        let mut x = start.clone();
        let mut path = Vec::new();
        let mut seen = HashSet::new();
        for _ in 0..=horizon {
            if !seen.insert(x.clone()) {
                break;
            }
            let next = step(&x);
            path.push(x);
            x = next;
        }
        let best = (0..)
            .zip(&path)
            .filter_map(|(a, x)| predecessors.get(x).map(|&(b, m)| (a.max(b), a, b, m, x)))
            .min();
        if n > 1 {
            if let Some((depth, a, b, m, x)) = best {
                assert!(0 < m && m < n && a <= depth && b <= depth);
                let direct = (0..).zip(&path).find(|&(_, y)| y < &start).map(|(a, _)| a);
                if direct.is_none_or(|direct| depth < direct) {
                    improvement_count += 1;
                }
                let digits = u32::BITS - (n - 1).leading_zeros();
                // Exact fraction comparison via cross multiplication in u64.
                if u64::from(depth) * u64::from(maximum_ratio.1)
                    > u64::from(maximum_ratio.0) * u64::from(digits)
                {
                    let d = gcd(depth, digits);
                    maximum_ratio = (depth / d, digits / d);
                    records.push(MeetingRecord {
                        start: n,
                        minimum_horizon: depth,
                        a,
                        b,
                        smaller_start: m,
                        common_value: number(x.clone()),
                        ceil_log2_start: digits,
                        ratio_numerator: maximum_ratio.0,
                        ratio_denominator: maximum_ratio.1,
                    });
                }
            } else {
                unresolved.push(n);
            }
        }
        for (b, x) in (0..).zip(path) {
            predecessors
                .entry(x)
                .and_modify(|old| {
                    if b < old.0 {
                        *old = (b, n);
                    }
                })
                .or_insert((b, n));
        }
    }
    assert!(unresolved.is_empty());
    assert_eq!(maximum_ratio, (59, 5));
    MeetingSearch {
        limit,
        search_horizon: horizon,
        exact_meeting_horizon_records: records,
        starts_with_earlier_meeting_than_descent: improvement_count,
        unresolved,
        diagnostic_node_count: predecessors.len(),
        scope: "Exact minima of max(a,b) for these finite starts only; no universal upper bound.",
    }
}

#[derive(Serialize)]
struct Report {
    region27: Region,
    crt_witnesses: Vec<CrtWitness>,
    meeting_search: MeetingSearch,
    all_checks_passed: bool,
}

fn main() -> serde_json::Result<()> {
    let report = Report {
        region27: finite_region(),
        crt_witnesses: crt_witnesses(),
        meeting_search: exact_meeting_search(32768, 192),
        all_checks_passed: true,
    };
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}
