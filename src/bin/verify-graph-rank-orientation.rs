//! Exact replay of closed finite bases and growing, feature-matched witnesses.
//! The universal orientation theorem is separately kernel proved. This finite
//! calculation neither constructs a global rank nor proves universal convergence.

use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use serde::Serialize;
use serde_json::Number;
use std::collections::HashSet;
use std::io::{self, Write};

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) {
        (3u32 * n + 1u32) / 2u32
    } else {
        n / 2u32
    }
}

fn val(mut n: BigUint, p: u32) -> usize {
    assert!(!n.is_zero());
    let mut k = 0;
    while (&n % p).is_zero() {
        n /= p;
        k += 1;
    }
    k
}

fn features(n: &BigUint, modulus: usize) -> [usize; 5] {
    let next = n + 1u32;
    [
        val(n.clone(), 2),
        val(next.clone(), 2),
        val(n.clone(), 3),
        val(next, 3),
        (n % modulus).to_usize().expect("remainder below modulus"),
    ]
}

fn closed_base(limit: usize) -> HashSet<BigUint> {
    let mut region = HashSet::from([0u32, 1, 2].map(BigUint::from));
    for start in 1..=limit {
        let mut n = BigUint::from(start);
        let (mut path, mut seen) = (Vec::new(), HashSet::new());
        while !region.contains(&n) {
            assert!(!seen.contains(&n), "Nontrivial cycle encountered");
            assert!(path.len() < 100_000, "Finite replay fuel exhausted");
            seen.insert(n.clone());
            path.push(n.clone());
            n = step(&n);
        }
        region.extend(path);
    }
    assert!(region.iter().all(|n| region.contains(&step(n))));
    assert!((0..=limit).all(|n| region.contains(&BigUint::from(n))));
    region
}

#[derive(Serialize)]
struct Witness {
    modulus: usize,
    parameter: Number,
    path: [Number; 4],
    endpoint_features: [usize; 5],
}

#[derive(Serialize)]
struct Case {
    base_limit: usize,
    region_size: usize,
    region_bound: Number,
    witnesses: Vec<Witness>,
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    cases: Vec<Case>,
    witness_count: usize,
    scope: &'static str,
}

fn json_integer(n: &BigUint) -> Number {
    n.to_string().parse().expect("integer JSON number")
}

fn verify() -> Replay {
    let mut cases = Vec::new();
    for limit in [1, 2, 26, 100, 1000, 32768] {
        let region = closed_base(limit);
        let bound = region.iter().max().expect("nonempty base");
        let mut witnesses = Vec::new();
        for modulus in [1, 2, 3, 5, 16, 27, 97] {
            let s = modulus * (bound + 1u32);
            let path = [
                192u32 * &s - 5u32,
                288u32 * &s - 7u32,
                432u32 * &s - 10u32,
                216u32 * &s - 5u32,
            ];
            assert!(path.windows(2).all(|edge| step(&edge[0]) == edge[1]));
            assert!(path.iter().all(|n| n > bound && !region.contains(n)));
            assert!(path.iter().min() == Some(&path[0]) && path[3] > path[0]);
            let (left, right) = (features(&path[0], modulus), features(&path[3], modulus));
            assert!(left == right && left[..4] == [0, 2, 0, 0]);
            witnesses.push(Witness {
                modulus,
                parameter: json_integer(&s),
                path: path.each_ref().map(json_integer),
                endpoint_features: left,
            });
        }
        cases.push(Case {
            base_limit: limit,
            region_size: region.len(),
            region_bound: json_integer(bound),
            witnesses,
        });
    }
    Replay {
        all_checks_passed: true,
        cases,
        witness_count: 42,
        scope: "Finite closed-base and exact path replay; the general graph orientation theorem is kernel proved separately. No Collatz proof.",
    }
}

fn main() -> io::Result<()> {
    let replay = verify();
    let mut stdout = io::stdout().lock();
    serde_json::to_writer_pretty(&mut stdout, &replay)?;
    writeln!(stdout)
}
