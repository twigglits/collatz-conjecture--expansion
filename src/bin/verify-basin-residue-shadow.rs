//! Constructs ancestors in mixed 2-adic/3-adic residue classes: a finite replay of the written
//! lifting argument, followed by fresh Lean builds of the conditional transport lemmas. No
//! convergence of the chosen target roots is assumed or tested.
//!
//! Reproduces the output of the Python script `verify_basin_residue_shadow.py`, which it replaces.

// `SHARED_PATH` of the module is for the other binary that includes it.
#[allow(dead_code)]
#[path = "../basin_residue_shadow.rs"]
mod basin_residue_shadow;

use basin_residue_shadow::{
    bit_length, digests, lean_builds, lean_version, mixed_modulus, power_lift, pretty, root, shifted, trace, utc_now,
    Build, Ordered,
};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::Serialize;
use std::collections::BTreeSet;
use std::fs;

const SELF_PATH: &str = "src/bin/verify-basin-residue-shadow.rs";
const OUT_DIR: &str = "results/basin-residue-shadow";
const SOURCES: [&str; 3] = ["CollatzAffine.lean", "lean/InverseFibreGrowth.lean", "lean/BasinResidueShadow.lean"];

#[derive(Serialize)]
struct Record {
    root: String,
    #[serde(rename = "A")]
    a_exponent: u32,
    #[serde(rename = "B")]
    b_exponent: u32,
    residue: u64,
    prefix_steps: u64,
    prefix_weight: u64,
    halving_tail: u64,
    ancestor_bits: u64,
}

/// An ancestor of the root `a` in the class `r` modulo `2^A*3^B`, larger than the class
/// representative, whose first steps repeat the representative's parities.
fn shadow(a: &BigUint, a_exponent: u32, b_exponent: u32, r: u64) -> Record {
    let modulus = mixed_modulus(a_exponent, b_exponent);
    assert!(r < modulus);
    let n = if r == 0 { modulus } else { r };
    let k = u64::from(a_exponent).max(bit_length(n));
    let (bits, y) = trace(&BigUint::from(n), k);
    let j: u64 = bits.iter().map(|&b| u64::from(b)).sum();
    assert!(j > 0 && !(&y % 3u32).is_zero());
    let lifted = j + u64::from(b_exponent);
    let (mut e, period) = power_lift(a, &y, lifted);
    // Adding a period preserves the congruence. Select a strictly larger ancestor even when the
    // first solution already happens to be n.
    while shifted(a, e) <= y {
        e = e.checked_add(period).expect("no overflow");
    }
    let image = shifted(a, e);
    let power = BigUint::from(3u32).pow(u32::try_from(lifted).expect("a small exponent"));
    let difference = &image - &y;
    let (q, remainder) = (&difference / &power, &difference % &power);
    assert!(remainder.is_zero() && !q.is_zero());
    let ancestor = shifted(&q, k) * 3u64.pow(b_exponent) + n;
    let (check_bits, check_y) = trace(&ancestor, k);
    assert!(check_bits == bits && check_y == image);
    assert!(ancestor > BigUint::from(n) && &ancestor % modulus == BigUint::from(r));
    // The remaining e steps are exact halvings, checked separately in Lean.
    assert!(&(check_y >> usize::try_from(e).expect("the exponent fits")) == a);
    Record {
        root: a.to_string(),
        a_exponent,
        b_exponent,
        residue: r,
        prefix_steps: k,
        prefix_weight: j,
        halving_tail: e,
        ancestor_bits: ancestor.bits(),
    }
}

#[derive(Serialize)]
struct Summary {
    all_checks_passed: bool,
    ancestor_checks: usize,
    modular_lift_checks: u64,
    roots: u32,
    #[serde(rename = "A_range")]
    a_range: [u32; 2],
    #[serde(rename = "B_range")]
    b_range: [u32; 2],
    max_ancestor_bits: u64,
    max_halving_tail: u64,
}

#[derive(Serialize)]
struct Replay<'a> {
    all_checks_passed: bool,
    ancestor_checks: usize,
    modular_lift_checks: u64,
    roots: u32,
    #[serde(rename = "A_range")]
    a_range: [u32; 2],
    #[serde(rename = "B_range")]
    b_range: [u32; 2],
    max_ancestor_bits: u64,
    max_halving_tail: u64,
    records: &'a [Record],
}

fn replay() -> (Summary, Vec<Record>) {
    let mut records = Vec::new();
    for a in [BigUint::from(1u32), BigUint::from(5u32), BigUint::from(17u32), (BigUint::one() << 128usize) + 1u32] {
        for a_exponent in 0..6u32 {
            for b_exponent in 0..3u32 {
                for r in 0..mixed_modulus(a_exponent, b_exponent) {
                    records.push(shadow(&a, a_exponent, b_exponent, r));
                }
            }
        }
    }
    // Independent exhaustive modular check of the lifting routine itself.
    let mut lifts = 0u64;
    for j in 1..7u32 {
        let modulus = 3u64.pow(j);
        for a in [1u64, 5, 17] {
            let mut seen = BTreeSet::new();
            let mut power = 1u64;
            for _ in 0..2 * 3u64.pow(j - 1) {
                seen.insert(a * power % modulus);
                power = power * 2 % modulus;
            }
            assert!(seen == (0..modulus).filter(|r| r % 3 != 0).collect::<BTreeSet<u64>>());
            for y in &seen {
                power_lift(&BigUint::from(a), &BigUint::from(*y), u64::from(j));
                lifts += 1;
            }
        }
    }
    let summary = Summary {
        all_checks_passed: true,
        ancestor_checks: records.len(),
        modular_lift_checks: lifts,
        roots: 4,
        a_range: [0, 5],
        b_range: [0, 2],
        max_ancestor_bits: records.iter().map(|r| r.ancestor_bits).max().unwrap(),
        max_halving_tail: records.iter().map(|r| r.halving_tail).max().unwrap(),
    };
    (summary, records)
}

#[derive(Serialize)]
struct Manifest<'a> {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_version: String,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 4],
    not_proved: [&'static str; 4],
    replay_summary: &'a Summary,
    commands: Vec<Build>,
    sha256: Ordered,
}

fn main() {
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let (summary, records) = replay();
    let data = Replay {
        all_checks_passed: summary.all_checks_passed,
        ancestor_checks: summary.ancestor_checks,
        modular_lift_checks: summary.modular_lift_checks,
        roots: summary.roots,
        a_range: summary.a_range,
        b_range: summary.b_range,
        max_ancestor_bits: summary.max_ancestor_bits,
        max_halving_tail: summary.max_halving_tail,
        records: &records,
    };
    let replay_path = format!("{OUT_DIR}/replay.json");
    fs::write(root(&replay_path), pretty(&data) + "\n").unwrap();
    let commands = lean_builds(&SOURCES, OUT_DIR, "collatz-residue-shadow-");
    // The Python script listed itself here; the Rust program lists this file in its place. The
    // shared module is listed by the verifiers that imported from the script, not here.
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([SELF_PATH.to_owned(), replay_path]);
    files.extend(commands.iter().map(|c| c.log.clone()));
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        lean_version: lean_version(),
        kernel_scope: [
            "A prefix containing an odd step ends at a root coprime to three",
            "Exact power equality transports a residue-cylinder member to its prescribed root",
            "The construction preserves residue modulo 2^k*3^b and prefix weight",
            "A forward-closed set containing the cylinder captures each root with such a power equality",
        ],
        written_scope: [
            "Elementary induction proves powers of two run through all units modulo every power of three",
            "Every unit-root inverse basin meets every residue class modulo 2^A*3^B infinitely often",
            "An entire positive residue class converges if and only if all positive integers converge",
            "If a counterexample exists, both convergent and nonconvergent starts meet every such class",
        ],
        not_proved: [
            "Full Collatz conjecture",
            "Kernel formalization of the universal modular lifting/existence theorem",
            "A quantitative small-ancestor bound adequate for descent",
            "A scale-dependent trapping certificate",
        ],
        replay_summary: &summary,
        commands,
        sha256: digests(&files),
    };
    fs::write(root(&format!("{OUT_DIR}/verification.json")), pretty(&manifest) + "\n").unwrap();
    println!("{}", pretty(&summary));
    println!("Three fresh Lean builds passed; universal existence remains a written proof.");
}
