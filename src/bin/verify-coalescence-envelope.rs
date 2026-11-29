//! Independent exact replay of the universal, separately kernel-proved envelope.

use num_bigint::BigInt;
use num_traits::Zero;
use serde::Serialize;
use serde_json::Number;
use std::collections::HashSet;
use std::io::{self, Write};

fn step(n: &BigInt) -> BigInt {
    if n.bit(0) { (3 * n + 1) / 2 } else { n / 2 }
}

#[derive(Serialize)]
struct Case {
    horizon: usize,
    start: Number,
    checks: usize,
    positive_offset_checks: usize,
    zero_offset_checks: usize,
    upper_boundary_checks: usize,
}

#[derive(Serialize)]
struct Replay {
    cases: Vec<Case>,
    total_checks: usize,
    all_checks_passed: bool,
    scope: &'static str,
}

fn case(k: usize) -> Case {
    let powers_of_two: Vec<_> = (0..=k).map(|e| BigInt::from(1) << e).collect();
    let powers_of_three: Vec<_> = (0..=k).map(|e| BigInt::from(3).pow(e as u32)).collect();
    let (p, q) = (&powers_of_two[k], &powers_of_three[k]);
    // The modular inverse is in (0, p), so p - inverse is its negation modulo p.
    let n = q * (p - q.modinv(p).expect("3^k is invertible modulo 2^k"));
    let n_plus_one = &n + 1u32;
    assert!((&n_plus_one % p).is_zero() && (&n % q).is_zero());
    let mut x = n.clone();
    let mut row = Case {
        horizon: k,
        start: n.to_string().parse().expect("integer JSON number"),
        checks: 0,
        positive_offset_checks: 0,
        zero_offset_checks: 0,
        upper_boundary_checks: 0,
    };
    for (two_a, three_a) in powers_of_two.iter().zip(&powers_of_three) {
        assert_eq!(two_a * (&x + 1u32), three_a * &n_plus_one);
        let mut current = HashSet::from([(x.clone(), 0)]);
        for (b, two_b) in powers_of_two.iter().enumerate() {
            let slope_num = two_b * three_a;
            let scaled_n = &slope_num * &n;
            let upper = &slope_num * &n_plus_one;
            for (m, j) in &current {
                let slope_den = two_a * &powers_of_three[*j];
                let scaled_m = &slope_den * m;
                assert!(scaled_n <= scaled_m && &scaled_m + &slope_den <= upper);

                // This is the numerator of m - (B/A)*n over the positive denominator A.
                let offset_num = scaled_m - &scaled_n;
                let max_offset_num = &slope_num - &slope_den;
                assert!(
                    slope_num >= slope_den
                        && offset_num >= 0.into()
                        && offset_num <= max_offset_num
                );
                row.positive_offset_checks += usize::from(offset_num > 0.into());
                row.zero_offset_checks += usize::from(offset_num.is_zero());
                row.upper_boundary_checks += usize::from(offset_num == max_offset_num);
                row.checks += 1;
            }
            if b < k {
                let mut following = HashSet::new();
                for (m, j) in current {
                    following.insert((2 * &m, j));
                    if &m % 3u32 == 2.into() {
                        following.insert(((2 * m - 1) / 3, j + 1));
                    }
                }
                current = following;
            }
        }
        x = step(&x);
    }
    row
}

fn main() -> io::Result<()> {
    let cases: Vec<_> = (1..=24).map(case).collect();
    let total_checks = cases.iter().map(|row| row.checks).sum();
    assert_eq!(total_checks, 716_286);
    let replay = Replay {
        cases,
        total_checks,
        all_checks_passed: true,
        scope: "Finite exact arithmetic replay; universal claims are in the Lean module.",
    };
    let mut stdout = io::stdout().lock();
    serde_json::to_writer_pretty(&mut stdout, &replay)?;
    writeln!(stdout)
}
