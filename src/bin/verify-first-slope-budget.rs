//! Replays the first-drop crossing checks with exact integers (all starts up to 32768 and the
//! near-critical family), then builds the Lean proofs afresh and writes the manifest. It
//! replaced `verify_first_slope_budget.py` and produces the same output.
//!
//! A search that exhausts its fuel is recorded as unresolved. The real logarithm bound is a
//! written/external application, not a Lean dependency.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command as Process;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-first-slope-budget.rs";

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
    descended: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    gap_budget_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    power_gap_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    size_budget_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    multiplier_above_half: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    multiplier_numerator: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    multiplier_denominator: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prescribed_time: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lift: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    fuel: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unresolved: Option<bool>,
}

fn blank(n: &BigUint) -> Record {
    Record {
        start: n.to_string(),
        crossed: false,
        time: None,
        odd_steps: None,
        endpoint: None,
        descended: None,
        gap_budget_passed: None,
        power_gap_passed: None,
        size_budget_passed: None,
        multiplier_above_half: None,
        multiplier_numerator: None,
        multiplier_denominator: None,
        prescribed_time: None,
        lift: None,
        fuel: None,
        unresolved: None,
    }
}

fn measure(n: &BigUint, fuel: u64) -> Record {
    let mut x = n.clone();
    let mut a = BigUint::one();
    let mut d = BigUint::one();
    let mut w = 0u64;
    for k in 1..=fuel {
        assert!(d <= a);
        if x.bit(0) {
            x = (&x * 3u32 + 1u32) >> 1usize;
            a *= 3u32;
            w += 1;
        } else {
            x >>= 1usize;
        }
        d <<= 1usize;
        assert!(&d * &x * 3u32 <= &a * (n * 3u32 + w));
        if a < d {
            let gap = &d - &a;
            let three_n = n * 3u32;
            let gap_budget = &a * w < &three_n * &gap;
            let power_gap = a.pow(5) < BigUint::from(k).pow(21) * gap.pow(5);
            let size_budget = BigUint::from(k).pow(26) <= three_n.pow(5);
            if power_gap && size_budget {
                assert!(gap_budget);
            }
            if gap_budget {
                assert!(&x < n);
            }
            if k >= 5 {
                assert!(11 * w <= 7 * k && k < 2 * w);
            }
            return Record {
                crossed: true,
                time: Some(k),
                odd_steps: Some(w),
                endpoint: Some(x.to_string()),
                descended: Some(&x < n),
                gap_budget_passed: Some(gap_budget),
                power_gap_passed: Some(power_gap),
                size_budget_passed: Some(size_budget),
                multiplier_above_half: Some(&a * 2u32 > d),
                multiplier_numerator: Some(a.to_string()),
                multiplier_denominator: Some(d.to_string()),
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

fn near_critical_roots(limit: usize) -> Vec<Record> {
    // Exact ceil(t*log_3(2)), computed without logarithms.
    let mut upper: Vec<u64> = vec![0];
    let mut power = BigUint::one();
    for t in 1..=limit {
        let mut j = *upper.last().unwrap();
        let two_t = BigUint::one() << t;
        while power < two_t {
            power *= 3u32;
            j += 1;
        }
        upper.push(j);
    }
    let mut out = Vec::new();
    for k in 2..=limit {
        if upper[k - 1] != upper[k] - 1 {
            continue;
        }
        let mut counts: Vec<u64> = upper[..k].to_vec();
        counts.push(upper[k] - 1);
        let mut r = BigUint::zero();
        let mut y = BigUint::zero();
        let mut a = BigUint::one();
        let mut m = BigUint::one();
        for t in 1..=k {
            let bit = counts[t] - counts[t - 1];
            assert!(bit == 0 || bit == 1);
            let lift = (bit == 1) ^ y.bit(0);
            if lift {
                r += &m;
                y += &a;
            }
            assert!(y.bit(0) == (bit == 1));
            y = if bit == 1 { (&y * 3u32 + 1u32) >> 1usize } else { &y >> 1usize };
            if bit == 1 {
                a *= 3u32;
            }
            m <<= 1usize;
        }
        assert!(!r.is_zero() && r < m && a < m);
        for q in [0u64, 1, 3] {
            let n = &r + &m * q;
            let mut record = measure(&n, k as u64);
            assert!(record.crossed && record.time == Some(k as u64));
            assert!(record.odd_steps == Some(counts[k]));
            assert!(record.endpoint.as_ref().unwrap() == &(&y + &a * q).to_string());
            record.prescribed_time = Some(k as u64);
            record.lift = Some(q);
            out.push(record);
        }
    }
    out
}

#[derive(Serialize, Clone)]
struct Summary {
    cases: usize,
    crossings: usize,
    gap_budget_passes: usize,
    power_certificates: usize,
    power_gap_failures: usize,
    first_drop_non_descent_starts: Vec<String>,
    unresolved: Vec<Record>,
}

fn summary(rows: &[Record]) -> Summary {
    let finite: Vec<&Record> = rows.iter().filter(|r| r.crossed).collect();
    let count = |f: &dyn Fn(&Record) -> bool| finite.iter().filter(|r| f(r)).count();
    Summary {
        cases: rows.len(),
        crossings: finite.len(),
        gap_budget_passes: count(&|r| r.gap_budget_passed == Some(true)),
        power_certificates: count(&|r| {
            r.power_gap_passed == Some(true) && r.size_budget_passed == Some(true)
        }),
        power_gap_failures: count(&|r| r.power_gap_passed == Some(false)),
        first_drop_non_descent_starts: finite
            .iter()
            .filter(|r| r.descended == Some(false))
            .map(|r| r.start.clone())
            .collect(),
        unresolved: rows.iter().filter(|r| !r.crossed).cloned().collect(),
    }
}

#[derive(Serialize)]
struct Replay {
    all_arithmetic_checks_passed: bool,
    universal_crossing_existence_proved: bool,
    interval: [u64; 2],
    interval_summary: Summary,
    interval_gap_budget_failures: Vec<Record>,
    family_max_time: u64,
    family_summary: Summary,
    closest_multiplier_examples: Vec<Record>,
    family_records: Vec<Record>,
}

#[derive(Serialize)]
struct ReplaySummary {
    all_arithmetic_checks_passed: bool,
    universal_crossing_existence_proved: bool,
    interval: [u64; 2],
    interval_summary: Summary,
    family_max_time: u64,
    family_summary: Summary,
}

fn replay() -> Replay {
    let interval: Vec<Record> = (1..=32768u64)
        .map(|n| measure(&BigUint::from(n), 10000))
        .collect();
    let family = near_critical_roots(512);
    let gap_failures: Vec<Record> = interval
        .iter()
        .filter(|r| r.crossed && r.gap_budget_passed == Some(false))
        .cloned()
        .collect();
    // Sorted by (D-A)/A ascending; the sort is stable, like Python's.
    let big = |s: &Option<String>| s.as_ref().unwrap().parse::<BigUint>().unwrap();
    let mut closest: Vec<Record> = family.clone();
    closest.sort_by(|x, y| {
        let (ax, dx) = (big(&x.multiplier_numerator), big(&x.multiplier_denominator));
        let (ay, dy) = (big(&y.multiplier_numerator), big(&y.multiplier_denominator));
        ((&dx - &ax) * &ay).cmp(&((&dy - &ay) * &ax))
    });
    closest.truncate(9);
    Replay {
        all_arithmetic_checks_passed: true,
        universal_crossing_existence_proved: false,
        interval: [1, 32768],
        interval_summary: summary(&interval),
        interval_gap_budget_failures: gap_failures,
        family_max_time: 512,
        family_summary: summary(&family),
        closest_multiplier_examples: closest,
        family_records: family,
    }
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
    written_scope: [&'static str; 3],
    not_proved: [&'static str; 4],
    replay_summary: ReplaySummary,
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
        if returncode != 0 || text.contains("sorryAx") || text.contains("ofReduceBool") {
            eprintln!("Fresh Lean build failed: {log_rel}");
            let _ = fs::remove_dir_all(build);
            std::process::exit(1);
        }
    }
    commands
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/first-slope-budget");
    fs::create_dir_all(&out).unwrap();
    let data = replay();
    fs::write(out.join("replay.json"), json_text(&data) + "\n").unwrap();
    let sources = [
        "CollatzAffine.lean",
        "CollatzContradiction.lean",
        "CollatzGrowth.lean",
        "lean/CoalescenceDescent.lean",
        "lean/CoalescenceEnvelope.lean",
        "lean/FirstSlopeBudget.lean",
    ];
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let build = env::temp_dir().join(format!(
        "collatz-first-slope-budget-{:x}{:x}",
        std::process::id(),
        nanos
    ));
    fs::create_dir(&build).unwrap();
    let commands = lean_builds(&root, &out, &sources, &build);
    fs::remove_dir_all(&build).unwrap();

    let mut files: Vec<String> = sources.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.push("results/first-slope-budget/replay.json".to_string());
    files.extend(commands.iter().map(|c| c.log.clone()));
    let lean_version = Process::new("lean").arg("--version").output().unwrap();
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        lean_version: String::from_utf8_lossy(&lean_version.stdout).trim().to_string(),
        kernel_scope: [
            "Prefix bound 3*2^k*U^k(n)<=3^w*(3*n+w) before a first drop below one",
            "Actual descent when 3^w*w<3*n*(2^k-3^w)",
            "A rational power-gap hypothesis and polynomial size budget imply actual descent",
            "The (p,q)=(21,5) specialization uses k^26<=(3*n)^5",
            "Kernel examples at 7, 27, and an explicit 65-step multiplier above one half",
        ],
        written_scope: [
            "Wu-Wang Theorem 1 supplies an effective asymptotic logarithm gap",
            "The prior explicit logarithm argument supplies the 21/5 gap for k>=10^4000 at a first drop",
            "The real logarithm-to-integer-power conversion is a written proof",
        ],
        not_proved: [
            "A first coefficient drop for every positive starting value",
            "A universal upper bound on the first-drop time",
            "The unrestricted coefficient stopping-time claim",
            "Full Collatz conjecture",
        ],
        replay_summary: ReplaySummary {
            all_arithmetic_checks_passed: data.all_arithmetic_checks_passed,
            universal_crossing_existence_proved: data.universal_crossing_existence_proved,
            interval: data.interval,
            interval_summary: data.interval_summary.clone(),
            family_max_time: data.family_max_time,
            family_summary: data.family_summary.clone(),
        },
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
    println!("Six fresh Lean builds passed. The universal existence premise remains unproved.");
}
