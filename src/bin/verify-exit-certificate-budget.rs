//! Checks the exact budget for exit-mass certificates. The abstract integer product bound is
//! kernel checked (a fresh Lean build); the stored exit-mass sequence is replayed in exact
//! integers and the cutoff and precision thresholds are found by exact comparisons. Cutoff and
//! precision growth for real infinite masses remain written analysis, and no new successful
//! Collatz horizon or infinite contraction is claimed. It reproduces the output of the Python
//! script `verify_exit_certificate_budget.py`.

use num_bigint::BigInt;
use serde::{Serialize, Serializer, ser::Error as _, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{fs, io::Write};

const SOURCE: &str = "lean/ExitCertificateBudget.lean";
const SELF_PATH: &str = "src/bin/verify-exit-certificate-budget.rs";
const OUT: &str = "results/exit-certificate-budget";

/// An integer written as a JSON number of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).map_err(S::Error::custom)?.serialize(s)
    }
}

/// A map keeping insertion order, like a Python dict.
struct Digests(Vec<(String, String)>);

impl Serialize for Digests {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn digest(relative: &str) -> String {
    Sha256::digest(fs::read(root().join(relative)).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn read_json(relative: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(root().join(relative)).unwrap()).unwrap()
}

fn int(value: &Value) -> BigInt {
    assert!(value.is_number());
    value.to_string().parse().unwrap()
}

fn write_json<T: Serialize>(name: &str, value: &T) {
    fs::write(root().join(OUT).join(name), serde_json::to_string_pretty(value).unwrap() + "\n").unwrap();
}

#[derive(Serialize)]
struct Reused {
    manifest: String,
    matched_hashes: usize,
    first_entry_table_recomputed: bool,
    scope: &'static str,
}

fn reuse_exit_verification() -> Reused {
    let manifest = "results/survivor-exit-mass/verification.json";
    let record = read_json(manifest);
    let hashes = record["sha256"].as_object().unwrap();
    for (relative, expected) in hashes {
        assert!(digest(relative) == expected.as_str().unwrap(), "{relative}");
    }
    Reused {
        manifest: manifest.to_string(),
        matched_hashes: hashes.len(),
        first_entry_table_recomputed: false,
        scope: "unchanged independent Python verification reused",
    }
}

#[derive(Serialize)]
struct LeanBuild {
    source: &'static str,
    command: Vec<String>,
    returncode: i32,
    log: String,
    native_computation_used: bool,
}

/// Python's text mode turns `\r\n` and `\r` into `\n`.
fn universal_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

fn build_lean() -> LeanBuild {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos as u64 ^ (u64::from(std::process::id()) << 32);
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            alphabet[(state >> 33) as usize % alphabet.len()] as char
        })
        .collect();
    let build = std::env::temp_dir().join(format!("collatz-exit-budget-{suffix}"));
    fs::create_dir(&build).unwrap();
    let object = build.join("ExitCertificateBudget.olean");
    let command = ["lean", "-o", object.to_str().unwrap(), SOURCE].map(String::from).to_vec();
    // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
    let result = Command::new("sh")
        .args(["-c", "exec \"$@\" 2>&1", "sh"])
        .args(&command)
        .current_dir(root())
        .output();
    fs::remove_dir_all(&build).unwrap();
    let result = result.expect("could not start lean");
    let text = universal_newlines(&String::from_utf8(result.stdout).unwrap());
    fs::write(root().join(OUT).join("ExitCertificateBudget.log"), &text).unwrap();
    assert!(result.status.code() == Some(0), "{text}");
    assert!(!["sorryAx", "ofReduceBool", "warning:"].iter().any(|s| text.contains(s)));
    assert!(text.matches("depends on axioms:").count() == 7);
    println!("Fresh Lean build passed: seven abstract integer theorems.");
    std::io::stdout().flush().unwrap();
    LeanBuild {
        source: SOURCE,
        command,
        returncode: 0,
        log: format!("{OUT}/ExitCertificateBudget.log"),
        native_computation_used: false,
    }
}

#[derive(Serialize)]
struct Sequence {
    source_cutoff: Big,
    scale: Big,
    initial_upper_numerator: Big,
    tail_upper_numerator: Big,
    checked_recurrences: usize,
    constant_tail_extension_checked: bool,
    successful_horizons: Vec<u64>,
    success_count: usize,
    actual_mass_contractions_beyond_previous_record: u64,
}

fn stored_sequence() -> Sequence {
    let report = read_json("results/survivor-exit-mass/replay.json");
    let masses = &report["mass_certificates"];
    let rows = masses["rows"].as_array().unwrap();
    let tail = int(&masses["whole_tail_upper_numerator"]);
    let upper = |row: &Value| int(&row["mass_scaled_interval"][1]);
    let initial = upper(&rows[0]);
    let mut good: Vec<u64> = Vec::new();
    let (mut p_power, mut q_power) = (BigInt::from(1), BigInt::from(1));
    for (k, row) in rows.iter().enumerate() {
        assert!(int(&row["k"]) == BigInt::from(k));
        let u = upper(row);
        let loss = int(&row["relative_loss_lower_fraction"][0]);
        assert!(int(&row["relative_loss_lower_fraction"][1]) == u);
        assert!(loss == int(&row["exit_mass_scaled_interval"][0]));
        let after = if k + 1 < rows.len() { upper(&rows[k + 1]) } else { tail.clone() };
        // This is the exact hypothesis linking the saved arrays to the kernel lemma.
        assert!(&after + &loss + int(&row["known_exit_count"]) == u);
        assert!(tail <= after && after <= u);
        let passed = BigInt::from(1000) * &loss >= BigInt::from(7) * &u;
        assert!(passed == row["certifies_ratio_at_most_993_over_1000"].as_bool().unwrap());
        if passed {
            good.push(k as u64);
            assert!(loss > BigInt::from(0));
            assert!(BigInt::from(1000) * &after <= BigInt::from(993) * &u);
            p_power *= 1000;
            q_power *= 993;
        }
        assert!(&p_power * &after <= &q_power * &initial);
        assert!(&p_power * &tail <= &q_power * &initial);
        assert!(BigInt::from(good.len()) + &after <= initial);
    }
    let expected: Vec<u64> = (0..127).chain([128]).collect();
    let certified: Vec<Value> = masses["certified_horizons"].as_array().unwrap().clone();
    assert!(certified.len() == expected.len() && certified.iter().zip(&expected).all(|(a, b)| int(a) == BigInt::from(*b)));
    let last = rows.last().unwrap();
    let max_entry = int(&report["first_entry_table"]["maximum_first_entry_time"]);
    assert!(int(&last["k"]) == max_entry && max_entry == BigInt::from(335));
    assert!(upper(last) == tail);
    assert!(int(&last["known_exit_count"]) == BigInt::from(0));
    Sequence {
        source_cutoff: Big(int(&masses["source_cutoff"])),
        scale: Big(int(&masses["scale"])),
        initial_upper_numerator: Big(initial),
        tail_upper_numerator: Big(tail),
        checked_recurrences: rows.len(),
        constant_tail_extension_checked: true,
        success_count: good.len(),
        successful_horizons: good,
        actual_mass_contractions_beyond_previous_record: 0,
    }
}

/// Find a decreasing predicate's last true integer; check both endpoints.
fn maximum_power_index(predicate: impl Fn(u32) -> bool) -> (u32, u32) {
    assert!(predicate(0));
    let (mut lo, mut hi) = (0, 1);
    while predicate(hi) {
        (lo, hi) = (hi, 2 * hi);
    }
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if predicate(mid) { lo = mid } else { hi = mid }
    }
    assert!(predicate(lo) && !predicate(hi));
    (lo, hi)
}

#[derive(Serialize)]
struct Thresholds {
    fixed_cutoff_integer_budget: RangeG,
    arbitrary_schedule_with_cutoffs_at_most_2000000: RangeG,
    arbitrary_cutoffs_with_scales_at_most_2_pow_96: RangeG,
    thresholds_are_necessary_only: bool,
    floating_point_used_for_decisions: bool,
}

/// The two numbers with the keys `last_allowed_G` and `first_excluded_G`.
struct RangeG(u32, u32);

impl Serialize for RangeG {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(2))?;
        map.serialize_entry("last_allowed_G", &self.0)?;
        map.serialize_entry("first_excluded_G", &self.1)?;
        map.end()
    }
}

fn exact_thresholds(sequence: &Sequence) -> Thresholds {
    let (tail, initial) = (&sequence.tail_upper_numerator.0, &sequence.initial_upper_numerator.0);
    let (limit, scale) = (&sequence.source_cutoff.0, &sequence.scale.0);
    let pow = |base: u32, e: u32| BigInt::from(base).pow(e);
    let fixed = maximum_power_index(|g| tail * pow(1000, g) <= initial * pow(993, g));
    let cutoff = maximum_power_index(|g| BigInt::from(64) * pow(1000, 2 * g) <= limit * pow(993, 2 * g));
    let precision = maximum_power_index(|j| BigInt::from(4) * pow(1000, j) < scale * pow(993, j));
    assert!(fixed == cutoff && cutoff == (736, 737));
    assert!(precision == (9275, 9276));
    println!("Exact bounds: cutoff allows at most 736; fixed scale allows at most 9276.");
    std::io::stdout().flush().unwrap();
    Thresholds {
        fixed_cutoff_integer_budget: RangeG(fixed.0, fixed.1),
        arbitrary_schedule_with_cutoffs_at_most_2000000: RangeG(cutoff.0, cutoff.1),
        arbitrary_cutoffs_with_scales_at_most_2_pow_96: RangeG(precision.0 + 1, precision.1 + 1),
        thresholds_are_necessary_only: true,
        floating_point_used_for_decisions: false,
    }
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    stored_sequence: Sequence,
    exact_thresholds: Thresholds,
    collatz_status: &'static str,
}

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_build: LeanBuild,
    reused_verification: Reused,
    kernel_scope: Vec<&'static str>,
    written_scope: Vec<&'static str>,
    python_scope: Vec<&'static str>,
    not_proved: Vec<&'static str>,
    external_proof_inputs: Vec<&'static str>,
    sha256: Digests,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn now_iso() -> String {
    let d = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (d.as_secs() as i64, d.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn main() {
    assert!(Path::new(env!("CARGO_MANIFEST_DIR")).is_dir());
    fs::create_dir_all(root().join(OUT)).unwrap();
    let reused = reuse_exit_verification();
    let lean = build_lean();
    let sequence = stored_sequence();
    let thresholds = exact_thresholds(&sequence);
    write_json(
        "replay.json",
        &Replay { all_checks_passed: true, stored_sequence: sequence, exact_thresholds: thresholds, collatz_status: "unresolved" },
    );
    let files = [
        SOURCE,
        "docs/EXIT-CERTIFICATE-BUDGET.md",
        SELF_PATH,
        "results/exit-certificate-budget/ExitCertificateBudget.log",
        "results/exit-certificate-budget/replay.json",
        "results/survivor-exit-mass/verification.json",
        "results/survivor-exit-mass/replay.json",
    ];
    let manifest = Manifest {
        verified_at_utc: now_iso(),
        conjecture_status: "unresolved",
        lean_build: lean,
        reused_verification: reused,
        kernel_scope: vec![
            "integer exit test implies envelope contraction",
            "product bound counts arbitrarily spaced successful horizons",
            "positive fixed tail bounds the integer success count",
        ],
        written_scope: vec![
            "monotonicity of the exact real test in its source cutoff",
            "exponential lower cutoff bound for arbitrary schedules",
            "variable-loss product and logarithmic budget",
            "fixed arithmetic scale permits only finitely many successes",
            "polynomial cutoffs limit the density of successful horizons",
            "conditional failure of polynomial cutoffs under actual exponential decay",
        ],
        python_scope: vec![
            "all saved envelope decrement identities and successful tests",
            "all stored prefixes satisfy the kernel product inequality",
            "exact cutoff and precision threshold comparisons",
        ],
        not_proved: vec![
            "another successful contraction horizon",
            "infinitely many successful contraction horizons",
            "that larger cutoffs or scales suffice for infinitely many successes",
            "vanishing survivor mass",
            "the full Collatz conjecture",
        ],
        external_proof_inputs: vec![],
        sha256: Digests(files.iter().map(|p| (p.to_string(), digest(p))).collect()),
    };
    write_json("verification.json", &manifest);
    println!("All budget checks passed. No infinite extension has been established.");
}
