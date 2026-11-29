//! Independent integer replay of the quadratic valuation rank certificates.
//! Properness and real logarithm bridges are written in APERIODIC-ATTEMPT.md.

use collatz_search::valuation_graph_rank::{
    Pattern, Row, check_certificates, features, load, reconstruct,
};
use num_bigint::BigInt;
use serde::Serialize;
use serde_json::{Number, json};

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    exhaustive_certificates: usize,
    universal_progression_patterns: usize,
    lifted_edge_checks: usize,
    finite_properness_family_cases: usize,
    maximum_certificate_weight: Number,
    scope: &'static str,
}

fn properness_diagnostics() -> usize {
    // Finite diagnostics, not proofs of the three universal families.
    let mut cases = 0;
    for k in 2usize..=256 {
        let power = BigInt::from(1) << (k + 1);
        let u = (1u32..55)
            .step_by(2)
            .find(|&u| (&power * u) % 27u32 == BigInt::from(10))
            .unwrap();
        let n = (&power * u - 1u32) / 3u32;
        assert_eq!(features(&n), [0, 1, 1, 0]);
        assert_eq!(features(&((power >> 1usize) * u)), [k as u32, 0, 0, 1]);
        cases += 1;
    }
    for b in 1..=40 {
        for c in 1..=20 {
            let p = BigInt::from(2).pow(b + 1);
            let s = BigInt::from(3).pow(c);
            let q = 3u32 * &s;
            let r = (&p / 2u32) - 1u32;
            let inverse = p.modinv(&q).expect("coprime moduli");
            let offset = (((&s - &r) * inverse) % &q + &q) % &q;
            let n = r + &p * offset;
            assert!(BigInt::ZERO < n && n < &p * &q && features(&n) == [0, b, c, 0]);
            assert_eq!(features(&(2u32 * n)), [1, 0, c, 0]);
            assert_eq!(features(&((&p / 2u32) * &s - 1u32)), [0, b, 0, c]);
            cases += 2;
        }
    }
    assert_eq!(cases, 255 + 800 + 800);
    cases
}

fn verify() -> Replay {
    let data = load("results/quadratic-valuation-rank/certificates.json");
    assert_eq!(
        data["variables"],
        json!([
            "C", "L", "A", "B", "Z", "W", "AC", "AD", "BC", "BD", "CC", "DD"
        ])
    );
    let monomials: [&[usize]; 10] = [
        &[0],
        &[1],
        &[2],
        &[3],
        &[0, 2],
        &[0, 3],
        &[1, 2],
        &[1, 3],
        &[2, 2],
        &[3, 3],
    ];
    assert_eq!(data["monomials"], serde_json::to_value(monomials).unwrap());
    let expand = |f: [u32; 4]| {
        monomials
            .iter()
            .map(|m| m.iter().map(|&i| i128::from(f[i])).product())
            .collect()
    };

    // C>0; 12L>7C; C+A>=0; B<=0; BD>=0; A+AD<=0.
    let entries: [(&[(usize, i128)], bool); 6] = [
        (&[(0, 1)], true),
        (&[(0, -7), (1, 12)], true),
        (&[(0, 1), (2, 1)], false),
        (&[(3, -1)], false),
        (&[(9, 1)], false),
        (&[(2, -1), (7, -1)], false),
    ];
    let base: Vec<Row> = entries
        .into_iter()
        .map(|(entries, strict)| {
            let mut row = vec![0; 12];
            for &(j, x) in entries {
                row[j] = x;
            }
            (row, strict)
        })
        .collect();
    assert_eq!(data["base"], serde_json::to_value(&base).unwrap());
    assert!(2u32.pow(19) < 3u32.pow(12));
    let patterns: Vec<Pattern> = serde_json::from_value(data["patterns"].clone()).unwrap();
    assert!(
        patterns
            .iter()
            .map(|p| &p.seed)
            .eq(&[151, 153, 155, 170, 230, 233].map(Number::from))
    );
    let (rows, lifted_edge_checks) = reconstruct(&patterns, true, expand);
    let (exhaustive_certificates, maximum_certificate_weight) =
        check_certificates(&data, &base, &rows, 162, 12);
    Replay {
        all_checks_passed: true,
        exhaustive_certificates,
        universal_progression_patterns: patterns.len(),
        lifted_edge_checks,
        finite_properness_family_cases: properness_diagnostics(),
        maximum_certificate_weight,
        scope: "Finite exact arithmetic; properness, polynomial restrictions, and real interpretation are written bridges. Not a Collatz proof.",
    }
}

fn main() {
    println!("{}", serde_json::to_string_pretty(&verify()).unwrap());
}
