//! Replays the half-multiplier crossing certificate with exact integers, then builds the
//! universal Lean proofs and writes the manifest. It replaced `verify_half_slope_descent.py`
//! and produces the same output.
//!
//! Finite searches report fuel exhaustion as unresolved. They do not establish
//! that all positive starts have a crossing within the required size budget.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command as Process;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-half-slope-descent.rs";

/// One `measure` result. Absent fields are skipped, so the key order matches the Python dicts.
#[derive(Serialize, Clone)]
struct Record {
    start: String,
    crossed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    time: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    odd_steps: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    endpoint: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    odd_budget_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    linear_time_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    first_descent: Option<Option<u64>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    start_bits: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    peak_bits: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    fuel: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unresolved: Option<bool>,
    #[serde(rename = "K", skip_serializing_if = "Option::is_none")]
    k_depth: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    three_adic_residue: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lift: Option<u64>,
}

fn measure(n: &BigUint, fuel: u64) -> Record {
    let mut x = n.clone();
    let mut a = BigUint::one();
    let mut d = BigUint::one();
    let mut w = 0u64;
    let mut first_descent = None;
    let mut peak = n.clone();
    for k in 1..=fuel {
        assert!(d <= &a * 2u32);
        if x.bit(0) {
            x = (&x * 3u32 + 1u32) >> 1usize;
            a *= 3u32;
            w += 1;
        } else {
            x >>= 1usize;
        }
        d <<= 1usize;
        if x > peak {
            peak = x.clone();
        }
        assert!(&d * &x * 3u32 <= &a * (n * 3u32 + 2 * w));
        if first_descent.is_none() && &x < n {
            first_descent = Some(k);
        }
        if &a * 2u32 <= d {
            let odd_budget = BigUint::from(2 * w) < n * 3u32;
            if odd_budget {
                assert!(&x < n);
            }
            if BigUint::from(k) <= *n {
                assert!(odd_budget && &x < n);
            }
            return Record {
                start: n.to_string(),
                crossed: true,
                time: Some(k),
                odd_steps: Some(w),
                endpoint: Some(x.to_string()),
                odd_budget_passed: Some(odd_budget),
                linear_time_passed: Some(BigUint::from(k) <= *n),
                first_descent: Some(first_descent),
                start_bits: Some(n.bits()),
                peak_bits: Some(peak.bits()),
                ..blank(n)
            };
        }
    }
    Record {
        fuel: Some(fuel),
        unresolved: Some(true),
        ..blank(n)
    }
}

fn blank(n: &BigUint) -> Record {
    Record {
        start: n.to_string(),
        crossed: false,
        time: None,
        odd_steps: None,
        endpoint: None,
        odd_budget_passed: None,
        linear_time_passed: None,
        first_descent: None,
        start_bits: None,
        peak_bits: None,
        fuel: None,
        unresolved: None,
        k_depth: None,
        three_adic_residue: None,
        lift: None,
    }
}

#[derive(Serialize)]
struct Replay {
    all_arithmetic_checks_passed: bool,
    universal_crossing_proved: bool,
    interval: [u64; 2],
    interval_crossings: usize,
    interval_budget_failures: Vec<Record>,
    interval_linear_time_failures: Vec<Record>,
    closest_positive_budget_examples: Vec<Record>,
    family_depth_range: [u64; 2],
    family_cases: usize,
    family_crossings: usize,
    family_budget_failures: Vec<Record>,
    family_linear_time_failures: Vec<Record>,
    unresolved: Vec<Record>,
    family_records: Vec<Record>,
}

/// Inverse of an odd `q` modulo `p = 2^K`, by Newton iteration.
fn inverse_mod(q: &BigUint, p: &BigUint) -> BigUint {
    let mut inv = BigUint::one();
    for _ in 0..12 {
        let t = (q * &inv) % p;
        inv = (&inv * (p + 2u32 - t)) % p;
    }
    assert!((q * &inv) % p == BigUint::one() % p);
    inv
}

fn replay() -> Replay {
    let interval: Vec<Record> = (1..=32768u64)
        .map(|n| measure(&BigUint::from(n), 10000))
        .collect();
    let passed: Vec<&Record> = interval.iter().filter(|r| r.crossed).collect();
    let budget_failures: Vec<Record> = passed
        .iter()
        .filter(|r| r.odd_budget_passed == Some(false))
        .map(|r| (*r).clone())
        .collect();
    let linear_failures: Vec<Record> = passed
        .iter()
        .filter(|r| r.linear_time_passed == Some(false))
        .map(|r| (*r).clone())
        .collect();
    let start = |r: &Record| r.start.parse::<u64>().unwrap();
    let mut worst: Vec<&Record> = passed.iter().copied().filter(|r| start(r) > 1).collect();
    // Fraction(2*w, 3*n) descending; the sort is stable, like Python's reverse sort.
    worst.sort_by(|a, b| {
        let left = u128::from(2 * a.odd_steps.unwrap()) * u128::from(3 * start(b));
        let right = u128::from(2 * b.odd_steps.unwrap()) * u128::from(3 * start(a));
        right.cmp(&left)
    });
    let worst: Vec<Record> = worst.into_iter().take(12).cloned().collect();

    let mut family = Vec::new();
    for k in 1..=512u64 {
        let p = BigUint::one() << k as usize;
        let q = BigUint::from(3u32).pow(k as u32);
        let inv = inverse_mod(&q, &p);
        for residue in [0u64, 1] {
            let negated = &p - 1u32 - residue;
            let mut r = residue + &q * ((negated * &inv) % &p);
            if r <= BigUint::one() {
                r += &p * &q;
            }
            for t in [0u64, 1, 3] {
                let n = &r + &p * &q * t;
                assert!(&n % &q == BigUint::from(residue) && ((&n + 1u32) % &p).is_zero());
                let mut result = measure(&n, 100 * k + 1000);
                result.k_depth = Some(k);
                result.three_adic_residue = Some(residue);
                result.lift = Some(t);
                family.push(result);
            }
        }
    }
    let mut unresolved: Vec<Record> = interval.iter().filter(|r| !r.crossed).cloned().collect();
    unresolved.extend(family.iter().filter(|r| !r.crossed).cloned());
    Replay {
        all_arithmetic_checks_passed: true,
        universal_crossing_proved: false,
        interval: [1, 32768],
        interval_crossings: passed.len(),
        interval_budget_failures: budget_failures,
        interval_linear_time_failures: linear_failures,
        closest_positive_budget_examples: worst,
        family_depth_range: [1, 512],
        family_cases: family.len(),
        family_crossings: family.iter().filter(|r| r.crossed).count(),
        family_budget_failures: family
            .iter()
            .filter(|r| r.crossed && r.odd_budget_passed == Some(false))
            .cloned()
            .collect(),
        family_linear_time_failures: family
            .iter()
            .filter(|r| r.crossed && r.linear_time_passed == Some(false))
            .cloned()
            .collect(),
        unresolved,
        family_records: family,
    }
}

#[derive(Serialize)]
struct Summary {
    all_arithmetic_checks_passed: bool,
    universal_crossing_proved: bool,
    interval: [u64; 2],
    interval_crossings: usize,
    family_depth_range: [u64; 2],
    family_cases: usize,
    family_crossings: usize,
    unresolved: Vec<Record>,
    interval_budget_failure_starts: Vec<String>,
    interval_linear_time_failure_starts: Vec<String>,
    family_budget_failure_count: usize,
    family_linear_time_failure_count: usize,
}

#[derive(Serialize)]
struct LeanCommand {
    command: Vec<String>,
    returncode: i32,
    log: String,
}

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

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_version: String,
    kernel_scope: [&'static str; 5],
    not_proved: [&'static str; 4],
    replay_summary: Summary,
    commands: Vec<LeanCommand>,
    sha256: Digests,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (now.as_secs() as i64, now.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let fraction = if micros == 0 {
        String::new()
    } else {
        format!(".{micros:06}")
    };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn sha256_file(path: &Path) -> String {
    let digest = Sha256::digest(fs::read(path).unwrap());
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

/// Runs the Lean builds inside `build`, writing one log per source.
fn lean_builds(root: &Path, out: &Path, sources: &[&str], build: &Path) -> Vec<LeanCommand> {
    let mut commands = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let olean = build.join(format!("{stem}.olean"));
        let cmd: Vec<String> = ["lean", "-o", olean.to_str().unwrap(), source]
            .map(String::from)
            .to_vec();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let output = Process::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&cmd)
            .current_dir(root)
            .env("LEAN_PATH", build)
            .output()
            .expect("could not start lean");
        let text = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
        let log = out.join(format!("{stem}.log"));
        fs::write(&log, &text).unwrap();
        let returncode = output.status.code().unwrap_or(-1);
        let log_rel = log.strip_prefix(root).unwrap().to_str().unwrap().to_string();
        commands.push(LeanCommand {
            command: cmd,
            returncode,
            log: log_rel.clone(),
        });
        if returncode != 0 || text.contains("sorryAx") {
            eprintln!("Lean verification failed: {log_rel}");
            std::process::exit(1);
        }
    }
    commands
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/half-slope-descent");
    fs::create_dir_all(&out).unwrap();
    let data = replay();
    fs::write(out.join("replay.json"), json_text(&data) + "\n").unwrap();
    let sources = [
        "CollatzAffine.lean",
        "CollatzContradiction.lean",
        "CollatzGrowth.lean",
        "lean/CoalescenceDescent.lean",
        "lean/CoalescenceEnvelope.lean",
        "lean/HalfSlopeDescent.lean",
    ];
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let build = env::temp_dir().join(format!(
        "collatz-half-slope-{:x}{:x}",
        std::process::id(),
        nanos
    ));
    fs::create_dir(&build).unwrap();
    let commands = lean_builds(&root, &out, &sources, &build);
    fs::remove_dir_all(&build).unwrap();

    let starts = |records: &[Record]| records.iter().map(|r| r.start.clone()).collect::<Vec<_>>();
    let summary = Summary {
        all_arithmetic_checks_passed: data.all_arithmetic_checks_passed,
        universal_crossing_proved: data.universal_crossing_proved,
        interval: data.interval,
        interval_crossings: data.interval_crossings,
        family_depth_range: data.family_depth_range,
        family_cases: data.family_cases,
        family_crossings: data.family_crossings,
        unresolved: data.unresolved.clone(),
        interval_budget_failure_starts: starts(&data.interval_budget_failures),
        interval_linear_time_failure_starts: starts(&data.interval_linear_time_failures),
        family_budget_failure_count: data.family_budget_failures.len(),
        family_linear_time_failure_count: data.family_linear_time_failures.len(),
    };
    let mut files: Vec<String> = sources.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.push("results/half-slope-descent/replay.json".to_string());
    files.extend(commands.iter().map(|c| c.log.clone()));
    let lean_version = Process::new("lean").arg("--version").output().unwrap();
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        lean_version: String::from_utf8_lossy(&lean_version.stdout).trim().to_string(),
        kernel_scope: [
            "Prefix bound 3*2^k*U^k(n) <= 3^w*(3*n+2*w) before the first half crossing",
            "A first half crossing with 2*w<3*n gives actual descent",
            "Any half crossing by time n gives descent no later than the supplied crossing time",
            "A global crossing certificate beyond a convergent finite base would imply Collatz",
            "Exact 27 certificate at time 65 and necessity of a budget illustrated by the cycle of one",
        ],
        not_proved: [
            "Existence of a suitably early crossing for every positive start",
            "A universal logarithmic return-time bound",
            "Terras first-coefficient-stopping-time conjecture",
            "Full Collatz conjecture",
        ],
        replay_summary: summary,
        commands,
        sha256: Digests(
            files
                .iter()
                .map(|f| (f.clone(), sha256_file(&root.join(f))))
                .collect(),
        ),
    };
    fs::write(out.join("verification.json"), json_text(&manifest) + "\n").unwrap();
    println!("{}", json_text(&manifest.replay_summary));
    println!("Six fresh Lean builds passed; no universal crossing bound is claimed.");
}
