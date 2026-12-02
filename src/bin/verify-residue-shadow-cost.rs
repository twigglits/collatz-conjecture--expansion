//! Checks size bounds, odd-root injections and fixed-prefix worst-case costs of the residue
//! shadows, then builds the Lean lemmas afresh.
//!
//! Reproduces the output of the Python script `verify_residue_shadow_cost.py`, which it replaces.

#[path = "../basin_residue_shadow.rs"]
mod basin_residue_shadow;

use basin_residue_shadow::{
    bit_length, digests, lean_builds, lean_version, mixed_modulus, power_lift, pretty, root, shifted, trace, utc_now,
    Build, Ordered, SHARED_PATH,
};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::Serialize;
use std::collections::HashSet;
use std::fs;

const SELF_PATH: &str = "src/bin/verify-residue-shadow-cost.rs";
const OUT_DIR: &str = "results/residue-shadow-cost";
const SOURCES: [&str; 4] =
    ["CollatzAffine.lean", "lean/InverseFibreGrowth.lean", "lean/BasinResidueShadow.lean", "lean/ResidueShadowCost.lean"];

#[derive(Serialize)]
struct Sharp {
    root: String,
    ancestor_bits: u64,
}

#[derive(Serialize)]
struct Profile {
    #[serde(rename = "A")]
    a_exponent: u32,
    #[serde(rename = "B")]
    b_exponent: u32,
    residue: u64,
    representative: u64,
    prefix_steps: u64,
    prefix_weight: u64,
    endpoint: u64,
    period: u64,
    uniform_exponent_bound: u64,
    sharp_slope_numerator_power_of_two: u64,
    sharp_slope_denominator: u64,
    maximum_sample_exponent: u64,
    sharp_witnesses: Vec<Sharp>,
}

#[derive(Serialize)]
struct Summary {
    all_checks_passed: bool,
    cylinders: usize,
    odd_roots: usize,
    ancestor_checks: u64,
    sharp_witness_checks: usize,
    maximum_period: u64,
}

#[derive(Serialize)]
struct Replay<'a> {
    all_checks_passed: bool,
    cylinders: usize,
    odd_roots: usize,
    ancestor_checks: u64,
    sharp_witness_checks: usize,
    maximum_period: u64,
    profiles: &'a [Profile],
}

/// Python's `pow(x, -1, modulus)`.
fn inverse(x: &BigUint, modulus: &BigUint) -> BigUint {
    let m = BigInt::from(modulus.clone());
    let (mut r0, mut r1) = (m.clone(), BigInt::from(x.clone()));
    let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
    while !r1.is_zero() {
        let q = &r0 / &r1;
        (r0, r1) = (r1.clone(), &r0 - &q * &r1);
        (t0, t1) = (t1.clone(), &t0 - &q * &t1);
    }
    assert!(r0.is_one(), "base is not invertible for the given modulus");
    let result = (((t0 % &m) + &m) % &m).to_biguint().expect("a residue is not negative");
    assert!((x * &result % modulus).is_one());
    result
}

fn pow3(exponent: u64) -> BigUint {
    BigUint::from(3u32).pow(u32::try_from(exponent).expect("a small exponent"))
}

fn replay() -> (Summary, Vec<Profile>) {
    let mut roots: Vec<BigUint> = (1u32..1024).step_by(2).filter(|a| a % 3 != 0).map(BigUint::from).collect();
    roots.extend([(BigUint::one() << 128usize) + 1u32, (BigUint::one() << 256usize) + 1u32]);
    let mut profiles = Vec::new();
    let mut checks = 0u64;
    for a_exponent in 0..5u32 {
        for b_exponent in 0..2u32 {
            let m = mixed_modulus(a_exponent, b_exponent);
            for r in 0..m {
                let n = if r == 0 { m } else { r };
                let k = u64::from(a_exponent).max(bit_length(n));
                let (bits, y) = trace(&BigUint::from(n), k);
                let j: u64 = bits.iter().map(|&b| u64::from(b)).sum();
                assert!(j > 0 && !(&y % 3u32).is_zero());
                let lifted = j + u64::from(b_exponent);
                let t = 2 * 3u64.checked_pow(u32::try_from(lifted - 1).unwrap()).expect("no overflow");
                let length = y.bits();
                let bound = length + t - 1;
                let (prefix_image, weighted) = (shifted(&y, k), pow3(j) * n);
                assert!(prefix_image > weighted);
                let d = &prefix_image - &weighted;
                let scale = 3u64.pow(b_exponent);
                let mut seen: HashSet<BigUint> = HashSet::new();
                let mut maximum_e = 0u64;
                for a in &roots {
                    let (mut e, period) = power_lift(a, &y, lifted);
                    assert!(period == t);
                    while shifted(a, e) <= y {
                        e = e.checked_add(t).expect("no overflow");
                    }
                    assert!(e <= bound);
                    let image = shifted(a, e);
                    let difference = &image - &y;
                    let (q, rem) = (&difference / pow3(lifted), &difference % pow3(lifted));
                    assert!(rem.is_zero() && !q.is_zero());
                    let ancestor = shifted(&q, k) * scale + n;
                    assert!(&ancestor % m == BigUint::from(r) && trace(&ancestor, k) == (bits.clone(), image));
                    assert!(pow3(j) * &ancestor + &d == shifted(a, k + e));
                    assert!(pow3(j) * &ancestor <= shifted(a, k + bound));
                    assert!(seen.insert(ancestor));
                    maximum_e = maximum_e.max(e);
                    checks += 1;
                }
                // Force the largest minimal exponent, then take increasing odd roots in that
                // class. This checks sharpness of the asymptotic slope within the
                // prescribed-prefix scheme.
                let modulus = pow3(lifted);
                let residue = &y * inverse(&BigUint::from(2u32).modpow(&BigUint::from(t - 1), &modulus), &modulus) % &modulus;
                let witness = if residue.bit(0) { residue } else { residue + &modulus };
                let mut sharp = Vec::new();
                for z in [&y + 1u32, (BigUint::one() << 64usize) + &y] {
                    let a = &witness + &modulus * 2u32 * z;
                    let (e, _) = power_lift(&a, &y, lifted);
                    assert!(a > y && e == t - 1 && a.bit(0) && !(&a % 3u32).is_zero());
                    let difference = shifted(&a, e) - &y;
                    let (q, rem) = (&difference / &modulus, &difference % &modulus);
                    assert!(rem.is_zero() && !q.is_zero());
                    let ancestor = shifted(&q, k) * scale + n;
                    assert!(shifted(&a, k + t - 1) == pow3(j) * &ancestor + &d);
                    let mut current = ancestor.clone();
                    for _ in 0..k + e {
                        assert!(current >= a);
                        current = if current.bit(0) { (current * 3u32 + 1u32) >> 1usize } else { current >> 1usize };
                    }
                    assert!(current == a);
                    sharp.push(Sharp { root: a.to_string(), ancestor_bits: ancestor.bits() });
                }
                profiles.push(Profile {
                    a_exponent,
                    b_exponent,
                    residue: r,
                    representative: n,
                    prefix_steps: k,
                    prefix_weight: j,
                    endpoint: u64::try_from(&y).expect("a small endpoint"),
                    period: t,
                    uniform_exponent_bound: bound,
                    sharp_slope_numerator_power_of_two: k + t - 1,
                    sharp_slope_denominator: 3u64.checked_pow(u32::try_from(j).unwrap()).expect("no overflow"),
                    maximum_sample_exponent: maximum_e,
                    sharp_witnesses: sharp,
                });
            }
        }
    }
    let summary = Summary {
        all_checks_passed: true,
        cylinders: profiles.len(),
        odd_roots: roots.len(),
        ancestor_checks: checks,
        sharp_witness_checks: 2 * profiles.len(),
        maximum_period: profiles.iter().map(|p| p.period).max().unwrap(),
    };
    (summary, profiles)
}

#[derive(Serialize)]
struct Manifest<'a> {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_version: String,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 5],
    not_proved: [&'static str; 5],
    replay_summary: &'a Summary,
    commands: Vec<Build>,
    sha256: Ordered,
}

fn main() {
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let (summary, profiles) = replay();
    let result = Replay {
        all_checks_passed: summary.all_checks_passed,
        cylinders: summary.cylinders,
        odd_roots: summary.odd_roots,
        ancestor_checks: summary.ancestor_checks,
        sharp_witness_checks: summary.sharp_witness_checks,
        maximum_period: summary.maximum_period,
        profiles: &profiles,
    };
    let replay_path = format!("{OUT_DIR}/replay.json");
    fs::write(root(&replay_path), pretty(&result) + "\n").unwrap();
    let commands = lean_builds(&SOURCES, OUT_DIR, "collatz-shadow-cost-");
    // The Python script listed itself and the script it imported; in Rust these are this file
    // and the shared module.
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([SELF_PATH.to_owned(), SHARED_PATH.to_owned(), replay_path]);
    files.extend(commands.iter().map(|c| c.log.clone()));
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        lean_version: lean_version(),
        kernel_scope: [
            "Conditional size bound 3^j*N <= 2^(k+e)*a and its uniform bounded-exponent form",
            "Uniqueness of a power-of-two times an odd root",
            "Fixed-prefix shadows of distinct odd roots are distinct",
            "At the end of the prescribed prefix the image is at least the root",
        ],
        written_scope: [
            "Every fixed mixed residue class admits a uniform linear-cost bounded-time inverse embedding",
            "The embedding is injective on positive odd roots coprime to three",
            "Its sharp worst asymptotic slope for the fixed-prefix/halving-tail scheme is 2^(k+T-1)/3^j",
            "Infinitely many odd roots have no value below the root anywhere on this constructed path",
            "The count of odd nonconvergent roots transfers to any cylinder with a fixed rescaling",
        ],
        not_proved: [
            "Full Collatz conjecture",
            "A uniformly smaller ancestor",
            "Optimality among arbitrary inverse paths or root-dependent prefixes",
            "A scale-dependent trapping certificate",
            "Kernel modular lifting existence or asymptotic/counting arguments",
        ],
        replay_summary: &summary,
        commands,
        sha256: digests(&files),
    };
    fs::write(root(&format!("{OUT_DIR}/verification.json")), pretty(&manifest) + "\n").unwrap();
    println!("{}", pretty(&summary));
    println!("Four fresh Lean builds passed; modular existence and sharp asymptotics remain written.");
}
