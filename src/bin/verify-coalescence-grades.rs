//! Exact finite replay of arrival grades and the conditional credit rank: a memoized census
//! of arrival time, odd count and minimum credit through source 2,000,000, a direct replay of
//! trajectories and ranks through 8192, meeting partitions, the sharp meetings of 27, the
//! all-odd family prefixes, and fresh Lean builds of the all-index theorems.
//!
//! The universal existence of a finite credit is not inferred from this census.
//! It replaced `verify_coalescence_grades.py` and produces the same output.

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-coalescence-grades.rs";
const SOURCES: [&str; 6] = [
    "CollatzPacking.lean", "CollatzContradiction.lean",
    "lean/FirstPassagePacking.lean", "lean/FinitePathPacking.lean",
    "lean/EqualWeightFibres.lean", "lean/CoalescenceGrades.lean",
];

/// A map whose entries keep the order they were inserted in, like a Python dict.
struct Ordered<V>(Vec<(String, V)>);

impl<V: Serialize> Serialize for Ordered<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn i(x: u64) -> i64 {
    i64::try_from(x).expect("fits in i64")
}

fn step(x: u64) -> u64 {
    if x % 2 == 1 { x.checked_mul(3).and_then(|t| t.checked_add(1)).expect("no overflow") / 2 } else { x / 2 }
}

fn step_big(x: &BigUint) -> BigUint {
    if x.bit(0) { (x * 3u8 + 1u8) >> 1usize } else { x >> 1usize }
}

fn pow2(e: i64) -> BigUint {
    BigUint::from(1u8) << usize::try_from(e).expect("nonnegative shift")
}

fn rank(x: u64, g: i64) -> BigUint {
    assert!(x > 0 && g >= 0);
    pow2(g + 1) * (x - 1) + u64::try_from(g).unwrap()
}

fn iterate(n: u64, k: u64) -> (u64, u64) {
    let (mut x, mut j) = (n, 0);
    for _ in 0..k {
        j += x % 2;
        x = step(x);
    }
    (x, j)
}

#[derive(Serialize)]
struct Build {
    source: String,
    command: Vec<String>,
    returncode: i32,
    log: String,
}

fn build_lean(root: &Path, out: &Path, directory: &Path) -> Vec<Build> {
    let mut builds = Vec::new();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let command: Vec<String> = [
            "lean", "-o", directory.join(format!("{stem}.olean")).to_str().unwrap(), source,
        ]
        .map(String::from)
        .to_vec();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        let log = out.join(format!("{stem}.log"));
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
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
struct GradeRecord {
    source: u64,
    grade: i64,
    drop_from_previous: i64,
}

#[derive(Serialize)]
struct CreditRecord {
    source: u64,
    minimum_credit: u64,
}

#[derive(Serialize)]
struct Census {
    complete_source_interval: [u64; 2],
    all_sources_reach_one_in_python: bool,
    kernel_checked_source_interval_not_claimed: bool,
    canonical_row_format: &'static str,
    canonical_rows_sha256: String,
    negative_grade_records: Vec<GradeRecord>,
    minimum_credit_records: Vec<CreditRecord>,
    lowest_grade: i64,
    highest_minimum_credit: u64,
    nonnegative_grade_minima: Ordered<u64>,
    all_start_extension_inferred: bool,
}

type Known = HashMap<u64, (u64, u64, u64)>;

fn grade_census(limit: u64) -> (Known, Census) {
    // (first-one time, odd count at first one, minimum credit for the full orbit).
    // The final component includes the continued 1<->2 cycle: its credit at 1 is 1.
    let mut known: Known = HashMap::new();
    known.insert(1, (0, 0, 1));
    let (mut lowest, mut highest_credit) = (0i64, 1u64);
    let (mut grade_records, mut credit_records) = (Vec::new(), Vec::new());
    let mut minima: HashMap<i64, u64> = HashMap::new();
    let mut hasher = Sha256::new();
    for n in 1..=limit {
        let mut path = Vec::new();
        let mut x = n;
        while !known.contains_key(&x) {
            path.push(x);
            assert!(path.len() < 10000, "Convergence not certified within replay guard {n}");
            x = step(x);
        }
        let (mut t, mut j, mut credit) = known[&x];
        for &x in path.iter().rev() {
            t += 1;
            if x % 2 == 1 {
                j += 1;
                credit += 1;
            } else {
                credit = credit.saturating_sub(1);
            }
            known.insert(x, (t, j, credit));
        }
        let (t, j, credit) = known[&n];
        let d = i(t) - 2 * i(j);
        hasher.update(format!("{n},{t},{j},{credit}\n").as_bytes());
        minima.entry(d).or_insert(n);
        assert!(BigUint::from(t) <= rank(n, i(credit)));
        if d >= 0 {
            assert!(pow2(d) <= BigUint::from(n));
        }
        if d < lowest {
            grade_records.push(GradeRecord { source: n, grade: d, drop_from_previous: lowest - d });
            lowest = d;
        }
        if credit > highest_credit {
            credit_records.push(CreditRecord { source: n, minimum_credit: credit });
            highest_credit = credit;
        }
    }
    let bits = i64::from(u64::BITS - limit.leading_zeros());
    for a in 0..bits {
        assert!(minima[&a] == 1u64 << a);
    }
    let report = Census {
        complete_source_interval: [1, limit],
        all_sources_reach_one_in_python: true,
        kernel_checked_source_interval_not_claimed: true,
        canonical_row_format: "source,first_one_time,odd_count,minimum_full_orbit_credit\n",
        canonical_rows_sha256: hex(&hasher.finalize()),
        negative_grade_records: grade_records,
        minimum_credit_records: credit_records,
        lowest_grade: lowest,
        highest_minimum_credit: highest_credit,
        nonnegative_grade_minima: Ordered((0..bits).map(|a| (a.to_string(), minima[&a])).collect()),
        all_start_extension_inferred: false,
    };
    println!("Python certified arrivals, grades, and credits for sources 1..{limit}.");
    (known, report)
}

#[derive(Serialize)]
struct Direct {
    complete_source_interval: [u64; 2],
    direct_step_checks: u64,
    includes_two_post_arrival_indices: bool,
    checks: [&'static str; 4],
}

fn direct_replay(known: &Known, limit: u64) -> Direct {
    let mut steps = 0u64;
    for n in 1..=limit {
        let (expected_t, expected_j, credit) = known[&n];
        let credit = i(credit);
        let (mut x, mut j, mut observed_credit) = (n, 0i64, 0i64);
        let mut first = None;
        for k in 0..expected_t + 3 {
            let k = i(k);
            assert!(pow2(k) * x <= pow2(2 * j) * n);
            observed_credit = observed_credit.max(2 * j - k);
            let g = credit + k - 2 * j;
            assert!(g >= 0);
            if x == 1 && first.is_none() {
                first = Some((k, j));
            }
            let y = step(x);
            let ng = g + 1 - 2 * i(x % 2);
            if x > 1 {
                assert!(rank(y, ng) < rank(x, g));
                let drop = rank(x, g) - rank(y, ng);
                let exact_drop = if x % 2 == 1 {
                    pow2(g - 1) * (x - 3) + 1u8
                } else {
                    pow2(g + 1) - 1u8
                };
                assert!(drop == exact_drop && exact_drop >= BigUint::from(1u8));
            }
            j += i(x % 2);
            x = y;
            steps += 1;
        }
        assert!(first == Some((i(expected_t), i(expected_j))));
        assert!(observed_credit == credit);
    }
    println!("Independent direct replay passed for {limit} sources, {steps} steps.");
    Direct {
        complete_source_interval: [1, limit],
        direct_step_checks: steps,
        includes_two_post_arrival_indices: true,
        checks: [
            "first arrival and odd count against memoized census",
            "exact minimum credit against direct prefix maximum",
            "dyadic envelope at every replay index",
            "strict rank decrease and exact drop before reaching one",
        ],
    }
}

#[derive(Serialize)]
struct Partitions {
    complete_source_interval: [u64; 2],
    common_clock: u64,
    number_of_grade_classes: usize,
    grade_partition_equals_state_and_weight_partition: bool,
    ordered_pairs_classified_by_partition_equality: u64,
}

fn meeting_partitions(known: &Known, limit: u64) -> Partitions {
    let clock = (1..=limit).map(|n| known[&n].0).max().unwrap();
    let mut by_grade: HashMap<i64, (u64, u64)> = HashMap::new();
    let mut by_pair: HashMap<(u64, u64), i64> = HashMap::new();
    for n in 1..=limit {
        let (t, j, _) = known[&n];
        let d = i(t) - 2 * i(j);
        let (y, w) = iterate(n, clock);
        assert!(y == 1 || y == 2);
        assert!(i(clock) - 2 * i(w) + i(y) - 1 == d);
        if let Some(&old) = by_grade.get(&d) {
            assert!(old == (y, w));
        }
        if let Some(&old) = by_pair.get(&(y, w)) {
            assert!(old == d);
        }
        by_grade.insert(d, (y, w));
        by_pair.insert((y, w), d);
    }
    Partitions {
        complete_source_interval: [1, limit],
        common_clock: clock,
        number_of_grade_classes: by_grade.len(),
        grade_partition_equals_state_and_weight_partition: true,
        ordered_pairs_classified_by_partition_equality: limit.checked_mul(limit).expect("no overflow"),
    }
}

#[derive(Serialize)]
struct GradeRow {
    source: u64,
    first_one_time: u64,
    odd_count: u64,
    grade: i64,
}

#[derive(Serialize)]
struct Sharp {
    small_grade_table: Vec<GradeRow>,
    clock_horizon: u64,
    same_clock_meetings_checked: u64,
    equal_weight_meetings_checked: u64,
    minimum_odd_gap_at_common_clock: i64,
    minimum_clock_gap_at_equal_weight: i64,
    all_time_extension: &'static str,
}

fn sharp_meetings(known: &Known, horizon: u64) -> Sharp {
    let paths: Vec<Vec<(u64, i64)>> = (0..28u64)
        .map(|n| {
            if n == 0 {
                return Vec::new();
            }
            (0..=horizon).map(|k| { let (x, j) = iterate(n, k); (x, i(j)) }).collect()
        })
        .collect();
    let (mut same_clock, mut equal_weight) = (0u64, 0u64);
    let (mut min_odd, mut min_clock): (Option<i64>, Option<i64>) = (None, None);
    let mut rows = Vec::new();
    let (t27, j27, _) = known[&27];
    assert!((t27, j27, i(t27) - 2 * i(j27)) == (70, 41, -12));
    for m in 1..27usize {
        let (t, j, _) = known[&(m as u64)];
        let d = i(t) - 2 * i(j);
        assert!(d >= 0);
        rows.push(GradeRow { source: m as u64, first_one_time: t, odd_count: j, grade: d });
        for (a, &(y, wa)) in paths[27].iter().enumerate() {
            let a = i(a as u64);
            let (ym, wm) = paths[m][a as usize];
            if y == ym {
                assert!(wa - wm >= 6);
                assert!(-12 - d == -2 * (wa - wm));
                same_clock += 1;
                min_odd = Some(min_odd.map_or(wa - wm, |v| v.min(wa - wm)));
            }
            for (b, &(z, wb)) in paths[m].iter().enumerate() {
                let b = i(b as u64);
                if y != z {
                    continue;
                }
                assert!(-12 - d == a - b - 2 * (wa - wb));
                if wa == wb {
                    assert!(b - a >= 12);
                    equal_weight += 1;
                    min_clock = Some(min_clock.map_or(b - a, |v| v.min(b - a)));
                }
            }
        }
    }
    assert!((min_odd, min_clock) == (Some(6), Some(12)));
    assert!(paths[27][70] == (1, 41));
    assert!(paths[1][70] == (1, 35));
    assert!(paths[1][82] == (1, 41));
    Sharp {
        small_grade_table: rows,
        clock_horizon: horizon,
        same_clock_meetings_checked: same_clock,
        equal_weight_meetings_checked: equal_weight,
        minimum_odd_gap_at_common_clock: min_odd.unwrap(),
        minimum_clock_gap_at_equal_weight: min_clock.unwrap(),
        all_time_extension: "Kernel meeting_grade_balance with the complete small-grade table.",
    }
}

#[derive(Serialize)]
struct AllOdd {
    length_interval: [u64; 2],
    positive_quotients: Vec<serde_json::Number>,
    cases: u64,
    minimum_credit_through_tested_prefix: &'static str,
    convergence_of_arbitrary_family_members_inferred: bool,
}

fn all_odd_checks() -> AllOdd {
    let big = (BigUint::from(1u8) << 128usize) + 3u8;
    let quotients = [BigUint::from(1u8), BigUint::from(3u8), BigUint::from(17u8), big];
    let mut cases = 0u64;
    for k in 1..=256usize {
        for q in &quotients {
            let n = (BigUint::from(1u8) << k) * q - 1u8;
            let (mut y, mut j) = (n, 0usize);
            for _ in 0..k {
                j += usize::from(y.bit(0));
                y = step_big(&y);
            }
            assert!(y == BigUint::from(3u8).pow(u32::try_from(k).unwrap()) * q - 1u8 && j == k);
            assert!(2 * j - k == k);
            cases += 1;
        }
    }
    AllOdd {
        length_interval: [1, 256],
        positive_quotients: quotients.iter().map(|q| serde_json::Number::from_str(&q.to_string()).unwrap()).collect(),
        cases,
        minimum_credit_through_tested_prefix: "K",
        convergence_of_arbitrary_family_members_inferred: false,
    }
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    grade_and_credit_census: Census,
    independent_direct_replay: Direct,
    meeting_partitions: Partitions,
    sharp_27_meetings: Sharp,
    all_odd_prefixes: AllOdd,
    universal_credit_bound_proved: bool,
    collatz_status: &'static str,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 12],
    python_scope: [&'static str; 5],
    not_proved: [&'static str; 5],
    lean_version: String,
    builds: Vec<Build>,
    sha256: Ordered<String>,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).expect("fits in i64"), now.subsec_micros());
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

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/coalescence-grades");
    fs::create_dir_all(&out).unwrap();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-coalescence-grades-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    let (known, census) = grade_census(2_000_000);
    let direct = direct_replay(&known, 8192);
    let partitions = meeting_partitions(&known, 8192);
    let sharp = sharp_meetings(&known, 128);
    let odd = all_odd_checks();
    let replay = Replay {
        all_checks_passed: true,
        grade_and_credit_census: census,
        independent_direct_replay: direct,
        meeting_partitions: partitions,
        sharp_27_meetings: sharp,
        all_odd_prefixes: odd,
        universal_credit_bound_proved: false,
        collatz_status: "unresolved",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend(
        ["docs/COALESCENCE-GRADES.md", SELF_PATH, "results/equal-weight-fibres/verification.json",
         "results/coalescence-grades/replay.json"]
            .map(String::from),
    );
    files.extend(builds.iter().map(|b| b.log.clone()));
    let version = Command::new("lean").arg("--version").stderr(std::process::Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let record = Record {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel_scope: [
            "dyadic envelope for every positive source and finite time",
            "classification of convergent equal-time equal-weight meetings by arrival grade",
            "grade balance for arbitrary clocks and odd counts at a physical meeting",
            "sharp all-time lower bounds of six odd steps or twelve clock steps for 27",
            "powers of two are exact minimal nonnegative-grade representatives",
            "powers of two have no positive smaller equal-time equal-weight mates at any time",
            "strict conditional credit-rank decrease and explicit hitting-time bound",
            "finite-credit test and bounded-time excess witnesses for hypothetical counterexamples",
            "all-odd prefixes force arbitrarily large credits across starting numbers",
            "full Collatz equivalence to finite per-source odd/even credit",
            "full Collatz equivalence to same-clock descent allowing unequal odd counts",
            "full Collatz equivalence to equal-weight descent allowing different clocks",
        ],
        python_scope: [
            "exact memoized convergence, grade, and minimum-credit census through 2,000,000",
            "independent direct trajectory and rank replay through source 8192",
            "complete finite grade/meeting partition comparison through source 8192",
            "finite arbitrary-clock meeting identities for starts 1..27",
            "large all-odd family prefixes through length 256",
        ],
        not_proved: [
            "a finite credit for every positive start",
            "a computable universal formula for such a credit",
            "universal smaller coalescence under either relaxed criterion",
            "exclusion of nontrivial positive cycles or divergent positive trajectories",
            "the positive-integer Collatz conjecture",
        ],
        lean_version: String::from_utf8(version.stdout).unwrap().trim().to_string(),
        builds,
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("All checks passed. Finite per-source credit and the full conjecture remain unproved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
