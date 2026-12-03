//! Helpers of the Python script `verify_integer_horizon_transition.py` (`authenticate`,
//! `parity_code`, `sha`, `shortcut`, `uniform_distance`), which the Python script
//! `verify_conditional_fourier.py` imports from it.
#![allow(dead_code)]

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// The hex SHA-256 digest of the bytes of the file at `path`.
pub fn sha(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

/// The shortcut Collatz step: `(3x+1)/2` for odd `x`, `x/2` for even `x`.
pub fn shortcut(x: &BigInt) -> BigInt {
    if (x % 2u8).is_zero() { x / 2u8 } else { (x * 3u8 + 1u8) / 2u8 }
}

/// The shortcut step on a `u64`; panics on overflow.
pub fn shortcut_u64(x: u64) -> u64 {
    if x & 1 == 1 { x.checked_mul(3).and_then(|y| y.checked_add(1)).expect("no overflow") / 2 } else { x / 2 }
}

/// The integer whose bit `i` (for `i < length`) is the parity of `x` after `i` shortcut steps.
pub fn parity_code(x: &BigInt, length: u64) -> BigInt {
    let (mut x, mut code) = (x.clone(), BigInt::zero());
    for i in 0..length {
        if !(&x % 2u8).is_zero() {
            code += BigInt::one() << i;
        }
        x = shortcut(&x);
    }
    code
}

/// `parity_code` on a `u64`, for a length below 64; panics on overflow.
pub fn parity_code_u64(x: u64, length: u32) -> u64 {
    assert!(length < 64, "no overflow");
    let (mut x, mut code) = (x, 0u64);
    for i in 0..length {
        code |= (x & 1) << i;
        x = shortcut_u64(x);
    }
    code
}

/// The total variation distance, as an exact fraction, between the empirical law with these
/// counts (summing to `total`) and the uniform law on `modulus` atoms; atoms without a count
/// are included.
pub fn uniform_distance(counts: impl IntoIterator<Item = u64>, total: u64, modulus: &BigInt) -> Fraction {
    let counts: Vec<u64> = counts.into_iter().collect();
    assert!(counts.iter().map(|&c| u128::from(c)).sum::<u128>() == u128::from(total) && total > 0);
    let overlap: BigInt = counts.iter().map(|&c| (BigInt::from(c) * modulus).min(BigInt::from(total))).sum();
    let all = BigInt::from(total) * modulus;
    Fraction::new(&all - overlap, all)
}

/// The record of one authenticated parent report.
#[derive(Serialize)]
pub struct ParentRecord {
    pub verified_at_utc: Value,
    pub authenticated_hash_entries: usize,
}

/// The reused Lean kernel record.
#[derive(Serialize)]
pub struct KernelReused {
    pub new_kernel_build: bool,
    pub source: Value,
    pub verified_at_utc: Value,
    pub selected_roots: [&'static str; 3],
    pub version: Value,
    pub other_arithmetic: &'static str,
}

/// What `authenticate` returns, written to JSON in the key order of the Python dict.
#[derive(Serialize)]
pub struct Authenticated {
    pub parent_records: OrderedMap<ParentRecord>,
    pub parent_hash_entries: usize,
    pub kernel_reused: KernelReused,
}

fn field<'a>(value: &'a Value, key: &str) -> &'a Value {
    value.get(key).unwrap_or_else(|| panic!("missing key {key}"))
}

fn read_json(path: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(Path::new(ROOT).join(path)).unwrap()).unwrap()
}

/// Checks the parent records and the hashes they list, and returns what they show.
pub fn authenticate() -> Authenticated {
    let mut reports = OrderedMap::new();
    let mut entries = 0usize;
    for name in ["syracuse-collision", "syracuse-diagonal", "syracuse-energy", "horizon-transfer",
                 "clocked-progression-mixing"] {
        let report = read_json(&format!("results/{name}/verification.json"));
        assert!(field(&report, "status") == "passed", "{name}");
        let hashes = field(&report, "sha256").as_object().expect("an object");
        for (path, expected) in hashes {
            assert!(Value::String(sha(&Path::new(ROOT).join(path))) == *expected, "{path}");
            entries += 1;
        }
        reports.insert(name, ParentRecord {
            verified_at_utc: field(&report, "verified_at_utc").clone(),
            authenticated_hash_entries: hashes.len(),
        });
    }
    let base = read_json("results/profinite-ergodicity/verification.json");
    assert!(field(&base, "status") == "passed");
    assert!(Value::String(sha(&Path::new(ROOT).join("src/bin/verify-profinite-ergodicity.rs")))
        == *field(&base, "script_sha256"));
    let lean = field(&base, "lean");
    let source = field(lean, "source");
    assert!(Value::String(sha(&Path::new(ROOT).join(source.as_str().expect("text"))))
        == *field(lean, "source_sha256"));
    for name in ["iter_class", "iter_horizon", "iter_bound"] {
        let axioms = field(field(lean, "axioms_by_root"), name).as_array().expect("a list");
        assert!(axioms.iter().all(|a| matches!(a.as_str(),
            Some("propext" | "Quot.sound" | "Classical.choice"))));
    }
    Authenticated {
        parent_records: reports,
        parent_hash_entries: entries + 2,
        kernel_reused: KernelReused {
            new_kernel_build: false,
            source: source.clone(),
            verified_at_utc: field(&base, "verified_at_utc").clone(),
            selected_roots: ["iter_class", "iter_horizon", "iter_bound"],
            version: field(lean, "lean_version").clone(),
            other_arithmetic: "Authenticated HorizonTransfer.lean record: odd lifts, \
                binary/ternary progression, rounding error, class counts.",
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helpers_match_python_values() {
        let steps: Vec<u64> = [1u64, 2, 3, 27, 97, 1000001].iter().map(|&x| shortcut_u64(x)).collect();
        assert_eq!(steps, [2, 1, 5, 41, 146, 1500002]);
        for (x, l, want) in [(1u64, 0u64, 0u64), (1, 5, 21), (3, 10, 675), (27, 20, 908027),
                             (97, 25, 29056629), (1000001, 24, 1833237)] {
            assert_eq!(parity_code(&BigInt::from(x), l), BigInt::from(want));
            assert_eq!(parity_code_u64(x, u32::try_from(l).unwrap()), want);
            assert_eq!(shortcut(&BigInt::from(x)), BigInt::from(shortcut_u64(x)));
        }
        let d = |c: &[u64], t: u64, m: i64| uniform_distance(c.iter().copied(), t, &BigInt::from(m)).to_string();
        assert_eq!(d(&[3, 1, 2, 2], 8, 8), "1/2");
        assert_eq!(d(&[5, 3], 8, 16), "7/8");
        assert_eq!(d(&[7], 7, 1), "0");
    }
}
