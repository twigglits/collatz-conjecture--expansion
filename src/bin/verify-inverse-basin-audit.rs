//! Exact finite replay of basin collisions and version-specific congruences.

use num_bigint::BigUint;
use serde::Serialize;
use serde_json::Number;

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) {
        (3u32 * n + 1u32) >> 1u32
    } else {
        n >> 1u32
    }
}

fn orbit(mut n: BigUint, k: u32) -> BigUint {
    for _ in 0..k {
        n = step(&n);
    }
    n
}

#[derive(Serialize)]
struct Collision {
    root: Number,
    first: Number,
    second: Number,
    common_image: Number,
    steps_to_root: u32,
}

fn number(n: BigUint) -> Number {
    n.to_string().parse().expect("exact JSON integer")
}

fn collision(a: BigUint) -> Collision {
    let q = &a / 3u32;
    let r = &a % 3u32;
    assert!(r == BigUint::from(1u32) || r == BigUint::from(2u32));
    let (u, v, t) = if r == BigUint::from(1u32) {
        (12u32 * &q + 4u32, 4u32 * &q + 1u32, 2)
    } else {
        (6u32 * &q + 4u32, 2u32 * &q + 1u32, 1)
    };
    assert!(u > BigUint::ZERO && v > BigUint::ZERO && u != v);
    let image = step(&u);
    assert_eq!(image, step(&v));
    assert_eq!(orbit(u.clone(), t), a);
    assert_eq!(orbit(v.clone(), t), a);
    Collision {
        root: number(a),
        first: number(u),
        second: number(v),
        common_image: number(image),
        steps_to_root: t,
    }
}

#[derive(Serialize)]
struct V1 {
    v1: u32,
    v2: u32,
    lhs_mod9: u32,
    rhs_mod9: u32,
}

#[derive(Serialize)]
struct V2 {
    u1: u32,
    v1: u32,
    resulting_odd_start: u32,
    pow2_mod3: u32,
    pow2_mod9: u32,
}

#[derive(Serialize)]
struct Report {
    all_checks_passed: bool,
    small_root_collisions: usize,
    large_root_collisions: Vec<Collision>,
    dyadic_basin_checks: usize,
    v1_no_solution: Vec<V1>,
    v2_two_solutions: Vec<V2>,
    sources: [&'static str; 3],
    scope: &'static str,
}

fn verify() -> Report {
    let mut checked = 0;
    for a in 1u32..=32768 {
        if a % 3 != 0 {
            collision(a.into());
            checked += 1;
        }
    }
    let mut large = Vec::new();
    for k in [32, 128, 512] {
        let power = BigUint::from(3u32).pow(k);
        large.push(collision(&power - 1u32));
        large.push(collision(&power + 1u32));
    }
    let mut dyadic_checks = 0;
    for a in [
        3u32.into(),
        6u32.into(),
        9u32.into(),
        81u32.into(),
        BigUint::from(3u32) << 128u32,
    ] {
        for k in 0u32..=64 {
            let n = &a << k;
            assert_eq!(orbit(n.clone(), k), a);
            assert_eq!(&n % 3u32, BigUint::ZERO);
            assert_eq!(step(&(2u32 * &n)), n);
            dyadic_checks += 1;
        }
    }
    let mut v1 = Vec::new();
    for a in [5u32, 6] {
        for b in [1u32, 2] {
            assert_eq!((a + 1) / 2, 3);
            assert_eq!((b + 1) / 2, 1);
            let left = 2u32.pow(a + b) % 9;
            let right = (2u32.pow(b) + 3) % 9;
            assert_ne!(left, right);
            v1.push(V1 {
                v1: a,
                v2: b,
                lhs_mod9: left,
                rhs_mod9: right,
            });
        }
    }
    // The first v1 inverse step at exponent six is divisible by three.
    let first = (2u32.pow(6) - 1) / 3;
    assert_eq!(first, 21);
    assert!(
        (1..=128u32).all(|k| ((BigUint::from(first) << k) - 1u32) % 3u32 == BigUint::from(2u32))
    );
    let mut v2 = Vec::new();
    for v in [8u32, 10] {
        assert_eq!((v + 1) / 6, 2 - 1);
        let power = 2u32.pow(v);
        assert_eq!(power % 3, 1);
        assert_ne!(power % 9, 1);
        let n = (power - 1) / 3;
        assert_ne!(n % 3, 0);
        assert_eq!(3 * n + 1, power);
        v2.push(V2 {
            u1: 2,
            v1: v,
            resulting_odd_start: n,
            pow2_mod3: power % 3,
            pow2_mod9: power % 9,
        });
    }
    Report {
        all_checks_passed: true,
        small_root_collisions: checked,
        large_root_collisions: large,
        dyadic_basin_checks: dyadic_checks,
        v1_no_solution: v1,
        v2_two_solutions: v2,
        sources: [
            "https://arxiv.org/html/2512.13760v1#S2",
            "https://arxiv.org/html/2512.13760v2#S3",
            "https://arxiv.org/pdf/math/0205002",
        ],
        scope: "Finite arithmetic replay; universal basin statements are separately kernel checked. Counterexamples address the stated lemmas, not the truth of the final density bounds. No Collatz proof.",
    }
}

fn main() -> serde_json::Result<()> {
    println!("{}", serde_json::to_string_pretty(&verify())?);
    Ok(())
}
