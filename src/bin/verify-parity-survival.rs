//! Exact finite replay of survivor parity bounds and linear credit certificates, with the
//! Lean builds of the files behind them. It replaced `verify_parity_survival.py` and produces
//! the same output.
//!
//! The all-index implications are Lean theorems. No universal credit or
//! individual-orbit frequency estimate is inferred from these finite checks.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command as Process;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-parity-survival.rs";
const SOURCES: [&str; 8] = [
    "CollatzPacking.lean",
    "CollatzContradiction.lean",
    "lean/FirstPassagePacking.lean",
    "lean/FinitePathPacking.lean",
    "lean/EqualWeightFibres.lean",
    "lean/CoalescenceGrades.lean",
    "lean/WeightedSurvivors.lean",
    "lean/ParitySurvival.lean",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) {
        (n * 3u32 + 1u32) >> 1usize
    } else {
        n >> 1usize
    }
}

fn growth_checks(n: &BigUint, k: u64, y: &BigUint, j: u64, avoids_one: bool, avoids64: bool) {
    assert!(!n.is_zero() && !y.is_zero());
    let b = (n - 1u32).bits();
    assert!(*n <= BigUint::one() << b);
    let two_k = BigUint::one() << k;
    if avoids_one {
        assert!(big(3).pow(j as u32) * &two_k * y <= big(10).pow(j as u32) * n);
        assert!(4 * k <= 7 * j + 4 * b);
    }
    if avoids64 {
        assert!(big(65).pow(j as u32) * &two_k * y <= big(196).pow(j as u32) * n);
        assert!(5 * k <= 8 * j + 5 * b);
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    command: Vec<String>,
    returncode: i32,
    log: String,
}

/// Runs the Lean builds inside `build`, writing one log per source.
fn build_lean(root: &Path, out: &Path, build: &Path) -> Vec<Build> {
    let mut builds = Vec::new();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let olean = build.join(format!("{stem}.olean"));
        let command: Vec<String> = ["lean", "-o", olean.to_str().unwrap(), source]
            .map(String::from)
            .to_vec();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let output = Process::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", build)
            .output()
            .expect("could not start lean");
        let text = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
        let log = out.join(format!("{stem}.log"));
        fs::write(&log, &text).unwrap();
        let returncode = output.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["sorryAx", "ofReduceBool", "warning:"].iter().any(|s| text.contains(s)));
        builds.push(Build {
            source: source.to_string(),
            command,
            returncode,
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
        });
        println!("Lean passed: {source}");
    }
    builds
}

#[derive(Serialize)]
struct Row {
    depth: u64,
    positive_canonical_sources: u64,
    avoid_one_cases: u64,
    avoid64_cases: u64,
}

#[derive(Serialize)]
struct Totals {
    positive_source_depth_pairs: u64,
    avoid_one_cases: u64,
    avoid64_cases: u64,
}

#[derive(Serialize)]
struct Windows {
    depth_interval: [u64; 2],
    rows: Vec<Row>,
    totals: Totals,
    scope: &'static str,
}

fn complete_prefix_windows() -> Windows {
    let mut rows = Vec::new();
    let mut totals = Totals { positive_source_depth_pairs: 0, avoid_one_cases: 0, avoid64_cases: 0 };
    for k in 0..17u64 {
        let (mut one_cases, mut floor_cases) = (0, 0);
        for n in 1..(1u64 << k) {
            let n = big(n);
            let mut x = n.clone();
            let mut j = 0;
            let (mut one, mut floor) = (true, true);
            for _ in 0..k {
                one &= x > BigUint::one();
                floor &= x > big(64);
                j += u64::from(x.bit(0));
                x = step(&x);
            }
            growth_checks(&n, k, &x, j, one, floor);
            one_cases += u64::from(one);
            floor_cases += u64::from(floor);
        }
        rows.push(Row {
            depth: k,
            positive_canonical_sources: (1 << k) - 1,
            avoid_one_cases: one_cases,
            avoid64_cases: floor_cases,
        });
        totals.positive_source_depth_pairs += (1 << k) - 1;
        totals.avoid_one_cases += one_cases;
        totals.avoid64_cases += floor_cases;
    }
    println!("Complete positive residue-window checks passed through depth 16.");
    Windows {
        depth_interval: [0, 16],
        rows,
        totals,
        scope: "Complete positive canonical sources 1..2^k-1 at each depth; no all-lift claim from enumeration.",
    }
}

#[derive(Serialize, Clone)]
struct Trace {
    first_one_time: u64,
    first_floor64_time: u64,
    odd_count_at_one: u64,
    grade: i64,
    minimum_full_orbit_credit: i64,
    ceiling_log2_source: u64,
    linear_time_bound: i64,
    #[serde(skip)]
    states: Vec<BigUint>,
}

fn trace_to_one(n: &BigUint) -> Trace {
    let guard = 100000;
    let (mut x, mut j, mut k) = (n.clone(), 0u64, 0u64);
    let mut states = Vec::new();
    let (mut one, mut floor) = (true, true);
    let mut prefix_credit = 0i64;
    let mut first_floor = None;
    loop {
        growth_checks(n, k, &x, j, one, floor);
        states.push(x.clone());
        prefix_credit = prefix_credit.max(2 * j as i64 - k as i64);
        if x <= big(64) && first_floor.is_none() {
            first_floor = Some(k);
        }
        if x.is_one() {
            break;
        }
        one &= x > BigUint::one();
        floor &= x > big(64);
        j += u64::from(x.bit(0));
        x = step(&x);
        k += 1;
        assert!(k < guard, "Arrival not established within the replay guard {n}");
    }
    let grade = k as i64 - 2 * j as i64;
    let credit = prefix_credit.max(1 - grade);
    let b = (n - 1u32).bits();
    let first_floor = first_floor.unwrap();
    assert!(first_floor as i64 <= 4 * credit + 5 * b as i64);
    assert!(k as i64 <= 4 * credit + 5 * b as i64 + 71);
    assert!(k - first_floor <= 71);
    Trace {
        first_one_time: k,
        first_floor64_time: first_floor,
        odd_count_at_one: j,
        grade,
        minimum_full_orbit_credit: credit,
        ceiling_log2_source: b,
        linear_time_bound: 4 * credit + 5 * b as i64 + 71,
        states,
    }
}

#[derive(Serialize)]
struct Selected {
    source: u64,
    #[serde(flatten)]
    row: Trace,
}

#[derive(Serialize)]
struct Trajectories {
    complete_source_interval: [u64; 2],
    direct_index_checks: u64,
    smallest_time_bound_margin_in_window: i64,
    selected_cases: Vec<Selected>,
    all_source_extension_inferred: bool,
}

fn complete_trajectories() -> Trajectories {
    let limit = 32768u64;
    let mut index_checks = 0;
    let mut minimum_margin: Option<i64> = None;
    let mut selected = Vec::new();
    for n in 1..=limit {
        let row = trace_to_one(&big(n));
        index_checks += row.states.len() as u64;
        let margin = row.linear_time_bound - row.first_one_time as i64;
        minimum_margin = Some(minimum_margin.map_or(margin, |m| m.min(margin)));
        if [1, 2, 3, 27, 159, 6171, limit].contains(&n) {
            selected.push(Selected { source: n, row });
        }
    }
    println!("Direct trajectories and linear bounds passed for 1..{limit}.");
    Trajectories {
        complete_source_interval: [1, limit],
        direct_index_checks: index_checks,
        smallest_time_bound_margin_in_window: minimum_margin.unwrap(),
        selected_cases: selected,
        all_source_extension_inferred: false,
    }
}

#[derive(Serialize, Clone)]
struct Case {
    source: u64,
    allowance: i64,
    clock: i64,
    odd_count: u64,
    endpoint_condition: bool,
    earlier_credit_violation: bool,
    source_converges: bool,
}

#[derive(Serialize)]
struct Endpoints {
    sources: Vec<u64>,
    cases: Vec<Case>,
    valid_endpoint_certificates: u64,
    failed_conditions_on_convergent_sources: u64,
    valid_despite_earlier_credit_violation: u64,
    explicit_endpoint_only_witness: Case,
}

fn endpoint_certificates() -> Endpoints {
    let sources = [1u64, 2, 3, 27, 31, 159, 6171, 837799, 1723519];
    let mut cases = Vec::new();
    let (mut valid, mut invalid, mut endpoint_only) = (0, 0, 0);
    for n in sources {
        let trace = trace_to_one(&big(n));
        let b = trace.ceiling_log2_source as i64;
        let full_credit = trace.minimum_full_orbit_credit;
        for a in 0..full_credit + 3 {
            let clock = 4 * a + 5 * b + 1;
            let mut x = big(n);
            let mut j = 0u64;
            let mut earlier_max = 0i64;
            for i in 0..clock {
                earlier_max = earlier_max.max(2 * j as i64 - i);
                j += u64::from(x.bit(0));
                x = step(&x);
            }
            let holds = 2 * j as i64 <= clock + a;
            if holds {
                valid += 1;
                assert!(trace.first_floor64_time as i64 <= clock - 1);
                assert!(trace.first_one_time as i64 <= clock + 70);
                endpoint_only += u64::from(earlier_max > a);
            } else {
                invalid += 1;
            }
            cases.push(Case {
                source: n,
                allowance: a,
                clock,
                odd_count: j,
                endpoint_condition: holds,
                earlier_credit_violation: earlier_max > a,
                source_converges: true,
            });
        }
    }
    let witness = cases.iter().find(|r| r.source == 27 && r.allowance == 12).unwrap().clone();
    assert!(witness.clock == 74 && witness.odd_count == 43);
    assert!(witness.endpoint_condition && witness.earlier_credit_violation);
    assert!(valid > 0 && invalid > 0 && endpoint_only > 0);
    Endpoints {
        sources: sources.to_vec(),
        cases,
        valid_endpoint_certificates: valid,
        failed_conditions_on_convergent_sources: invalid,
        valid_despite_earlier_credit_violation: endpoint_only,
        explicit_endpoint_only_witness: witness,
    }
}

#[derive(Serialize)]
struct Arrival {
    odd_prefix_length: u64,
    source_bits: u64,
    source_decimal_sha256: String,
    power_of_two_endpoint_exponent: u64,
    #[serde(flatten)]
    row: Trace,
}

#[derive(Serialize)]
struct Families {
    all_odd_prefix_cases: u64,
    all_odd_length_interval: [u64; 2],
    explicit_large_convergent_family: Vec<Arrival>,
    arbitrary_all_odd_family_convergence_inferred: bool,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn large_families() -> Families {
    let mut prefix_cases = 0;
    for k in 1..257u64 {
        for q in [big(1), big(3), big(17), (BigUint::one() << 128usize) + 3u32] {
            let n = (BigUint::one() << k) * &q - 1u32;
            let (mut x, mut j) = (n.clone(), 0u64);
            for _ in 0..k {
                assert!(x.bit(0));
                j += 1;
                x = step(&x);
            }
            assert!(x == big(3).pow(k as u32) * &q - 1u32 && j == k);
            growth_checks(&n, k, &x, j, n > BigUint::one(), n > big(64));
            prefix_cases += 1;
        }
    }
    let mut arrivals = Vec::new();
    for k in 2..10u64 {
        let a = 3u64.pow(k as u32 - 1);
        let three_k = big(3).pow(k as u32);
        let power = (BigUint::one() << a) + 1u32;
        assert!((&power % &three_k).is_zero());
        let q = &power / &three_k;
        let n = (BigUint::one() << k) * q - 1u32;
        let row = trace_to_one(&n);
        assert!(row.first_one_time == k + a);
        assert!(row.odd_count_at_one == k);
        assert!(row.minimum_full_orbit_credit == k as i64);
        assert!(row.states[k as usize] == BigUint::one() << a);
        arrivals.push(Arrival {
            odd_prefix_length: k,
            source_bits: n.bits(),
            source_decimal_sha256: hex(&Sha256::digest(n.to_string().as_bytes())),
            power_of_two_endpoint_exponent: a,
            row,
        });
    }
    Families {
        all_odd_prefix_cases: prefix_cases,
        all_odd_length_interval: [1, 256],
        explicit_large_convergent_family: arrivals,
        arbitrary_all_odd_family_convergence_inferred: false,
    }
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    prefix_windows: Windows,
    complete_trajectory_window: Trajectories,
    endpoint_tests: Endpoints,
    large_families: Families,
    universal_parity_bound_proved: bool,
    collatz_status: &'static str,
}

/// A map whose entries keep the order they were inserted in, like a Python dict.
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
    kernel_scope: [&'static str; 10],
    written_scope: [&'static str; 2],
    python_scope: [&'static str; 4],
    not_proved: [&'static str; 5],
    lean_version: String,
    builds: Vec<Build>,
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
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn sha256_file(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/parity-survival");
    fs::create_dir_all(&out).unwrap();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let build = env::temp_dir().join(format!(
        "collatz-parity-survival-{:x}{:x}",
        std::process::id(),
        nanos
    ));
    fs::create_dir(&build).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &build));
    fs::remove_dir_all(&build).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    assert!(10u32.pow(4) < 3u32.pow(4) * 2u32.pow(7));
    assert!(196u64.pow(5) < 65u64.pow(5) * 2u64.pow(8));
    let prefixes = complete_prefix_windows();
    let paths = complete_trajectories();
    let endpoints = endpoint_certificates();
    let families = large_families();
    let replay = Replay {
        all_checks_passed: true,
        prefix_windows: prefixes,
        complete_trajectory_window: paths,
        endpoint_tests: endpoints,
        large_families: families,
        universal_parity_bound_proved: false,
        collatz_status: "unresolved",
    };
    fs::write(out.join("replay.json"), json_text(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push("docs/PARITY-SURVIVAL.md".to_string());
    files.push(SELF_PATH.to_string());
    files.push("results/coalescence-grades/verification.json".to_string());
    files.push("results/weighted-survivors/verification.json".to_string());
    files.push("results/parity-survival/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let lean_version = Process::new("lean").arg("--version").output().unwrap();
    assert!(lean_version.status.success());
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel_scope: [
            "general prefix growth bound conditional on an odd-step bound",
            "general exact power comparison converting growth into parity counts",
            "4k<=7w+4b on prefixes avoiding one",
            "5k<=8w+5b on prefixes avoiding 1..64",
            "single endpoint credit at clock 4A+5b+1 forces floor64 entry by the previous clock",
            "arrival at one by 4A+5b+71 under endpoint or full-orbit credit",
            "every hypothetical positive counterexample satisfies 5k<=8w+5b at every clock",
            "each proposed credit is exceeded at a specific linear clock on a counterexample",
            "a sufficiently sparse single parity prefix certifies ordinary convergence",
            "explicit implications between logarithmic credit and logarithmic total-time bounds",
        ],
        written_scope: [
            "liminf odd frequency at least 5/8 on every hypothetical counterexample",
            "O(log n) credit and O(log n) total time are equivalent uniform proposals",
        ],
        python_scope: [
            "complete positive canonical residue windows through depth16",
            "direct trajectories and conditional bounds for every source1..32768",
            "endpoint conditions checked separately from all-prefix credit",
            "large all-odd prefixes and an explicit convergent family through a6556-bit source",
        ],
        not_proved: [
            "a finite credit for every positive source",
            "a universal logarithmic credit or stopping-time bound",
            "a universal individual-orbit lower limiting odd frequency below5/8",
            "exclusion of nontrivial positive cycles or divergent positive trajectories",
            "the full positive-integer Collatz conjecture",
        ],
        lean_version: String::from_utf8_lossy(&lean_version.stdout).trim().to_string(),
        builds,
        sha256: Digests(
            files
                .iter()
                .map(|f| (f.clone(), sha256_file(&root.join(f))))
                .collect(),
        ),
    };
    fs::write(out.join("verification.json"), json_text(&manifest) + "\n").unwrap();
    println!("All checks passed. The universal parity premise and Collatz remain unresolved.");
}
