//! Exact finite replay of the tower-deposit obstruction in the odd Collatz map.

use num_bigint::BigUint;
use serde::Serialize;

fn odd_step(n: &BigUint) -> (BigUint, usize) {
    // An odd BigUint is necessarily positive.
    assert!(n.bit(0));
    let value = n * 3u32 + 1u32;
    let deposit = value.trailing_zeros().unwrap() as usize;
    (value >> deposit, deposit)
}

fn contracting_return(mut n: BigUint, fuel: usize) -> (BigUint, Vec<usize>) {
    assert!((&n % 4u32) == BigUint::from(1u32));
    let mut deposits = Vec::new();
    for _ in 0..fuel {
        let (next, deposit) = odd_step(&n);
        n = next;
        deposits.push(deposit);
        if !n.bit(1) {
            // odd_step has already removed all factors of two, so n ≡ 1 mod 4.
            return (n, deposits);
        }
    }
    panic!("First-return replay exhausted its explicit bound");
}

#[derive(Serialize)]
struct Case {
    s: usize,
    k: usize,
    seed_bits: u64,
    first_return_odd_steps: usize,
    second_return_odd_steps: usize,
    next_deposit: usize,
}

#[derive(Serialize)]
struct Report {
    all_checks_passed: bool,
    cases: Vec<Case>,
    scope: &'static str,
}

fn main() {
    let three = BigUint::from(3u32);
    let mut cases = Vec::new();
    for s in 1..=13 {
        let k = (1usize << (s + 1)) + 1;
        let numerator = (BigUint::from(1u32) << k) - 5u32;
        assert_eq!(&numerator % 3u32, BigUint::default());
        let seed = numerator / 3u32;
        let seed_bits = seed.bits();
        let (first, first_deposits) = contracting_return(seed, k);
        assert_eq!(first, three.pow((k - 3) as u32) * 2u32 - 1u32);
        let mut expected_deposits = vec![1; k - 2];
        expected_deposits[0] = 2;
        assert_eq!(first_deposits, expected_deposits);

        let (second, second_deposits) = contracting_return(first, 1);
        assert_eq!(second, (three.pow((k - 2) as u32) - 1u32) / 2u32);
        assert_eq!(second_deposits, [2]);
        let (_, next_deposit) = odd_step(&second);
        assert_eq!(next_deposit, s + 2);
        let value = &second * 3u32 + 1u32;
        let divisor = BigUint::from(1u32) << (s + 2);
        let q = &value / &divisor;
        let remainder = value % divisor;
        assert!(remainder == BigUint::default() && q.bit(0));

        cases.push(Case {
            s,
            k,
            seed_bits,
            first_return_odd_steps: first_deposits.len(),
            second_return_odd_steps: second_deposits.len(),
            next_deposit,
        });
    }
    let report = Report {
        all_checks_passed: true,
        cases,
        scope: "Finite exact orbit replay; not a proof of convergence or divergence.",
    };
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
