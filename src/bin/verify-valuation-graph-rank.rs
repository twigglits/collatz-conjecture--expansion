//! Exact certificate replay without an SMT solver or floating-point arithmetic.
//! The all-real deductions in APERIODIC-ATTEMPT.md are outside this finite replay.

use collatz_search::valuation_graph_rank::{Pattern, check_certificates, load, reconstruct};
use serde::Serialize;
use serde_json::{Number, json};

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    exhaustive_certificates: usize,
    universal_progression_patterns: usize,
    lifted_edge_checks: usize,
    maximum_certificate_weight: Number,
    scope: &'static str,
}

fn verify() -> Replay {
    let data = load("results/valuation-graph-rank/certificates.json");
    let patterns: Vec<Pattern> =
        serde_json::from_value(load("results/valuation-graph-rank/patterns.json")).unwrap();
    assert_eq!(data["variables"], json!(["C", "L", "a", "b", "c", "d"]));
    let base = vec![
        (vec![1, 0, 0, 0, 0, 0], true),
        (vec![-7, 12, 0, 0, 0, 0], true),
        (vec![3, -5, 0, 0, 0, 0], true),
        (vec![1, 0, 1, 0, 0, 0], false),
    ];
    assert_eq!(data["base"], serde_json::to_value(&base).unwrap());
    assert!(2u32.pow(19) < 3u32.pow(12) && 3u32.pow(5) < 2u32.pow(8));
    assert!(
        patterns
            .iter()
            .map(|p| &p.seed)
            .eq(&[131, 134, 137, 142, 147].map(Number::from))
    );
    let (rows, lifted_edge_checks) = reconstruct(&patterns, false, |f| f.map(i128::from).to_vec());
    let (exhaustive_certificates, maximum_certificate_weight) =
        check_certificates(&data, &base, &rows, 108, 6);
    Replay {
        all_checks_passed: true,
        exhaustive_certificates,
        universal_progression_patterns: patterns.len(),
        lifted_edge_checks,
        maximum_certificate_weight,
        scope: "Exact arithmetic inputs; full real rank obstruction is a written deduction, not a Collatz proof.",
    }
}

fn main() {
    println!("{}", serde_json::to_string_pretty(&verify()).unwrap());
}
