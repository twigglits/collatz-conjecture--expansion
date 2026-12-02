//! Exact replay of the integer inputs to the killed-operator norm calculation, with the Lean
//! builds of the files behind it. It replaced `verify_killed_operator_bounds.py` and produces
//! the same output.
//!
//! It checks canonical affine sources and lifts, complete killed inverse fibres (built two
//! independent ways) with directed square-root enclosures of the weighted columns, large-target
//! coefficient comparisons, and all-odd and power-target column witnesses. It also re-hashes
//! four other records. The infinite sums, operator norms and spectral radii stay written
//! analysis; no finite check proves survivor-mass decay.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::Error as _, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command as Process;
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-killed-operator-bounds.rs";
const OUT_DIR: &str = "results/killed-operator-bounds";
const MODULES: [&str; 9] = [
    "CollatzPacking.lean",
    "lean/FirstPassagePacking.lean",
    "lean/FinitePathPacking.lean",
    "lean/EqualWeightFibres.lean",
    "CollatzContradiction.lean",
    "CollatzGrowth.lean",
    "lean/WeightedSurvivors.lean",
    "lean/WeightedBasinBarrier.lean",
    "lean/KilledOperatorBounds.lean",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow(base: u64, exp: u64) -> BigUint {
    big(base).pow(u32::try_from(exp).unwrap())
}

fn two(k: u64) -> BigUint {
    BigUint::one() << k
}

fn scale() -> BigUint {
    two(112)
}

/// An integer written as a JSON number of any size.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).map_err(S::Error::custom)?.serialize(s)
    }
}

/// Counts in the order of their first increment, like a Python `Counter`.
#[derive(Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, key: &'static str) {
        match self.0.iter_mut().find(|(k, _)| *k == key) {
            Some(entry) => entry.1 += 1,
            None => self.0.push((key, 1)),
        }
    }

    fn add_many(&mut self, key: &'static str, n: u64) {
        for _ in 0..n {
            self.add(key);
        }
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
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

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn step(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1usize } else { n >> 1usize }
}

/// The endpoint, the number of odd steps and the minimum visited after `k` steps.
fn trajectory(n: &BigUint, k: u64) -> (BigUint, u64, BigUint) {
    let (mut x, mut j, mut minimum) = (n.clone(), 0, n.clone());
    for _ in 0..k {
        j += u64::from(x.bit(0));
        x = step(&x);
        if x < minimum {
            minimum = x.clone();
        }
    }
    (x, j, minimum)
}

/// Floor of SCALE*(num/den)^(3/2), verified by exact squaring.
fn power_floor(num: &BigUint, den: &BigUint) -> BigUint {
    assert!(!num.is_zero() && !den.is_zero());
    let top = scale() * scale() * num.pow(3);
    let bottom = den.pow(3);
    let a = (&top / &bottom).sqrt();
    assert!(&a * &a * &bottom <= top && top < (&a + 1u32).pow(2) * &bottom);
    a
}

fn reuse_records() -> Vec<ReusedRecord> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut records = Vec::new();
    for name in ["equal-weight-fibres", "weighted-basin-barrier", "fibre-prefix-bound", "exit-certificate-budget"] {
        let relative = format!("results/{name}/verification.json");
        let previous: serde_json::Value = serde_json::from_str(&fs::read_to_string(root.join(&relative)).unwrap()).unwrap();
        let hashes = previous["sha256"].as_object().unwrap();
        for (source, expected) in hashes {
            assert!(digest(&root.join(source)) == expected.as_str().unwrap(), "{source}");
        }
        records.push(ReusedRecord { manifest: relative, matched_hashes: hashes.len() });
    }
    records
}

#[derive(Serialize)]
struct ReusedRecord {
    manifest: String,
    matched_hashes: usize,
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    log: String,
    log_sha256: String,
    olean_sha256: String,
    reused_verified_build: bool,
    native_computation_used: bool,
}

/// Python's text mode turns `\r\n` and `\r` into `\n`.
fn universal_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

fn build_lean(root: &Path, out: &Path, build: &Path, allow_reuse: bool) -> (String, Vec<Build>) {
    fs::create_dir_all(build).unwrap();
    let output = Process::new("lean").arg("--version").output().expect("could not start lean");
    assert!(output.status.success());
    let version = universal_newlines(&String::from_utf8(output.stdout).unwrap()).trim().to_string();
    let mut cached: HashMap<String, serde_json::Value> = HashMap::new();
    if allow_reuse {
        let data: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(build.join("build-manifest.json")).unwrap()).unwrap();
        assert!(data["lean_version"].as_str().unwrap() == version);
        for row in data["builds"].as_array().unwrap() {
            cached.insert(row["source"].as_str().unwrap().to_string(), row.clone());
        }
    }
    let mut records = Vec::new();
    let mut may_reuse = allow_reuse;
    for source in MODULES {
        let name = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = build.join(format!("{name}.olean"));
        let cache_log = build.join(format!("{name}.log"));
        let mut reused = false;
        if let (true, Some(row)) = (may_reuse, cached.get(source)) {
            assert!(row["returncode"].as_i64().unwrap() == 0);
            assert!(row["source_sha256"].as_str().unwrap() == digest(&root.join(source)), "{source}");
            assert!(row["olean_sha256"].as_str().unwrap() == digest(&obj), "{source}");
            assert!(row["log_sha256"].as_str().unwrap() == digest(&cache_log), "{source}");
            reused = true;
        } else {
            // A new dependency invalidates reuse of every later module.
            may_reuse = false;
            let command = ["lean", "-o", obj.to_str().unwrap(), source];
            // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
            let result = Process::new("sh")
                .args(["-c", "exec \"$@\" 2>&1", "sh"])
                .args(command)
                .current_dir(root)
                .env("LEAN_PATH", build)
                .output()
                .expect("could not start lean");
            let text = universal_newlines(&String::from_utf8(result.stdout).unwrap());
            fs::write(&cache_log, &text).unwrap();
            assert!(result.status.code() == Some(0), "{text}");
        }
        let log_text = universal_newlines(&fs::read_to_string(&cache_log).unwrap());
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|x| log_text.contains(x)));
        if name == "KilledOperatorBounds" {
            let splits = |c: char| matches!(c, '\n' | '\x0b' | '\x0c' | '\x1c' | '\x1d' | '\x1e' | '\u{85}' | '\u{2028}' | '\u{2029}');
            assert!(log_text.split(splits).filter(|line| line.starts_with("'KilledOperatorBounds.")).count() == 10);
        }
        let final_log = out.join(format!("{name}.log"));
        fs::write(&final_log, &log_text).unwrap();
        records.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command: ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec(),
            returncode: 0,
            log: format!("{OUT_DIR}/{name}.log"),
            log_sha256: digest(&final_log),
            olean_sha256: digest(&obj),
            reused_verified_build: reused,
            native_computation_used: false,
        });
        println!("Lean passed: {source}{}", if reused { " (verified build reused)" } else { "" });
    }
    (version, records)
}

/// One canonical source: its residue, endpoint constant and odd-step count.
type Entry = (u64, BigUint, u64);

fn canonical_checks() -> (Vec<Vec<Entry>>, Counts) {
    let mut tables = Vec::new();
    let mut counts = Counts::default();
    for k in 0..15u64 {
        let mut table = Vec::new();
        for a in 0..(1u64 << k) {
            let (b, j, _) = trajectory(&big(a), k);
            assert!(b < pow(3, j));
            assert!(two(k) * &b <= pow(3, j) * a + pow(3, k));
            table.push((a, b.clone(), j));
            counts.add("canonical_sources");
            for q in [big(1), big(66), two(80) + 3u32] {
                let n = two(k) * &q + a;
                let (y, jj, minimum) = trajectory(&n, k);
                assert!(y == pow(3, j) * &q + &b && jj == j);
                assert!(two(k) * &y <= pow(3, j) * &n + pow(3, k));
                assert!(two(k) * &y <= pow(3, k) * (&n + 1u32));
                if q >= big(66) {
                    assert!(minimum > big(64));
                }
                if 2u32 * pow(3, k) <= two(k) * &y {
                    assert!(two(k) * &y <= 2u32 * pow(3, j) * &n);
                    counts.add("high_target_lifts");
                }
                for bound in [big(0), big(64), &n - 1u32, n.clone()] {
                    if pow(3, k) * (&bound + 1u32) < two(k) * &y {
                        assert!(bound < n);
                        counts.add("source_escape_checks");
                    }
                }
                counts.add("large_affine_lifts");
            }
        }
        tables.push(table);
    }
    (tables, counts)
}

/// Complete killed fibre, with odd counts, by exact backward branching.
fn inverse_fibre(k: u64, y: &BigUint, floor: &BigUint) -> HashMap<BigUint, u64> {
    assert!(y > floor);
    let mut current = HashMap::from([(y.clone(), 0)]);
    for _ in 0..k {
        let mut next = HashMap::new();
        for (z, j) in &current {
            let double = z << 1usize;
            assert!(!next.contains_key(&double));
            next.insert(double, *j);
            if z % 3u32 == big(2) {
                let n: BigUint = ((z << 1usize) - 1u32) / 3u32;
                if n > *floor {
                    assert!(n.bit(0) && step(&n) == *z && !next.contains_key(&n));
                    next.insert(n, j + 1);
                }
            }
        }
        current = next;
    }
    current
}

/// Independently reconstruct every source from its canonical residue.
fn affine_fibre(k: u64, y: &BigUint, floor: &BigUint, table: &[Entry]) -> HashMap<BigUint, u64> {
    let mut result = HashMap::new();
    for (a, b, j) in table {
        if y < b {
            continue;
        }
        let modulus = pow(3, *j);
        let (q, remainder) = ((y - b) / &modulus, (y - b) % &modulus);
        if !remainder.is_zero() {
            continue;
        }
        let n = two(k) * q + *a;
        if n <= *floor {
            continue;
        }
        let (actual, jj, minimum) = trajectory(&n, k);
        assert!(actual == *y && jj == *j);
        if minimum > *floor {
            assert!(!result.contains_key(&n));
            result.insert(n, *j);
        }
    }
    result
}

#[derive(Serialize)]
struct ColumnRow {
    depth: u64,
    floor: u64,
    targets: usize,
    maximum_column_upper_numerator: Big,
    scale: Big,
    norm_rate_lower_numerator: Big,
}

#[derive(Serialize)]
struct Columns {
    counts: Counts,
    rows: Vec<ColumnRow>,
}

fn column_checks(tables: &[Vec<Entry>]) -> Columns {
    let (mut counts, mut rows) = (Counts::default(), Vec::new());
    for k in 0..13u64 {
        let rate_lower = power_floor(&pow(3, k), &two(k));
        for floor in [1u64, 64, 256] {
            let mut targets: BTreeSet<BigUint> = (floor + 1..=floor + 128).map(big).collect();
            for q in [big(66), two(80) + 3u32] {
                for r in [big(0), big(1), pow(3, k) - 1u32] {
                    let y = pow(3, k) * &q + r;
                    if y > big(floor) {
                        targets.insert(y);
                    }
                }
            }
            let mut maximum_scaled = BigUint::zero();
            for y in &targets {
                let fibre = inverse_fibre(k, y, &big(floor));
                assert!(fibre == affine_fibre(k, y, &big(floor), &tables[k as usize]));
                let mut by_weight: HashMap<u64, u64> = HashMap::new();
                for j in fibre.values() {
                    *by_weight.entry(*j).or_default() += 1;
                }
                assert!(by_weight.iter().all(|(j, c)| *c <= 1 << (k - j)));
                let lower: BigUint = fibre.keys().map(|n| power_floor(y, n)).sum();
                let upper = &lower + fibre.len();
                // Written bound is 5 for H=64; 6 suffices uniformly for H>=1.
                let constant = if floor == 1 { 6u32 } else { 5 };
                assert!(upper <= constant * &rate_lower);
                if 2u32 * pow(3, k) <= two(k) * y {
                    assert!(fibre.iter().all(|(n, j)| two(k) * y <= 2u32 * pow(3, *j) * n));
                    counts.add("high_target_columns");
                } else {
                    counts.add("low_target_columns");
                }
                if upper > maximum_scaled {
                    maximum_scaled = upper;
                }
                counts.add("complete_killed_columns");
                counts.add_many("complete_fibre_members", fibre.len() as u64);
            }
            rows.push(ColumnRow {
                depth: k,
                floor,
                targets: targets.len(),
                maximum_column_upper_numerator: Big(maximum_scaled),
                scale: Big(scale()),
                norm_rate_lower_numerator: Big(rate_lower.clone()),
            });
        }
        println!("Complete killed fibres and source-weight columns passed at depth {k}.");
    }
    Columns { counts, rows }
}

#[derive(Serialize)]
struct LimitRow {
    depth: u64,
    target_residue: u64,
    fibre_count: usize,
    relative_error_certified_below: &'static str,
}

#[derive(Serialize)]
struct Limits {
    counts: Counts,
    large_target_rows: Vec<LimitRow>,
}

fn coefficient_limit_checks(tables: &[Vec<Entry>]) -> Limits {
    let (mut counts, mut rows) = (Counts::default(), Vec::new());
    for k in 0..13u64 {
        let table = &tables[k as usize];
        let modulus = 3u64.pow(k as u32);
        let residues: BTreeSet<u64> = [0, 1 % modulus, modulus / 2, modulus - 1].into();
        for r in residues {
            let eligible: Vec<&Entry> = table
                .iter()
                .filter(|(_, b, j)| (BigUint::from(r) + pow(3, *j) * pow(3, k) - b) % pow(3, *j) == BigUint::zero())
                .collect();
            let coefficient_lower: BigUint = eligible.iter().map(|(_, _, j)| power_floor(&pow(3, *j), &two(k))).sum();
            let coefficient_upper = &coefficient_lower + eligible.len();
            for q in [big(66), two(40) + 3u32, two(80) + 3u32] {
                let y = big(modulus) * &q + r;
                let fibre = inverse_fibre(k, &y, &big(64));
                assert!(fibre.len() == eligible.len());
                assert!(fibre == affine_fibre(k, &y, &big(64), table));
                let lower: BigUint = fibre.keys().map(|n| power_floor(&y, n)).sum();
                let upper = &lower + fibre.len();
                // All canonical affine corrections are nonnegative forward.
                for (a, b, j) in eligible.iter().copied() {
                    let n = two(k) * ((&y - b) / pow(3, *j)) + *a;
                    assert!(two(k) * &y >= pow(3, *j) * &n);
                    assert!(two(k) * &y - pow(3, k) <= pow(3, *j) * &n);
                }
                assert!(lower <= upper && coefficient_lower <= upper);
                // R <= (1-t)^(-3/2)*Z, t=3^k/(2^k*y), in directed intervals.
                let numerator = two(k) * &y;
                let factor_upper = power_floor(&numerator, &(&numerator - pow(3, k))) + 1u32;
                assert!(&lower * scale() <= factor_upper * &coefficient_upper);
                counts.add("residue_limit_columns");
                if q > two(80) {
                    // Certify a small relative discrepancy, without floating point.
                    assert!((&upper - &coefficient_lower) * two(70) <= coefficient_lower);
                    counts.add("relative_error_below_two_pow_minus_70");
                    rows.push(LimitRow {
                        depth: k,
                        target_residue: r,
                        fibre_count: eligible.len(),
                        relative_error_certified_below: "2^-70",
                    });
                }
            }
        }
    }
    Limits { counts, large_target_rows: rows }
}

#[derive(Serialize)]
struct Family {
    #[serde(rename = "K")]
    k: u64,
    target_power_exponent: u64,
    source_bits: u64,
    target_bits: u64,
    source_sha256_hexadecimal: String,
    first_floor_entry_time: u64,
    arrival_at_one: u64,
    full_power_tail_replayed: bool,
    squared_norm_lower_bound: [Big; 2],
}

#[derive(Serialize)]
struct Witnesses {
    counts: Counts,
    convergent_family: Vec<Family>,
    infinite_spike_function_norm: [u64; 2],
    infinite_spike_function_and_pointwise_limit_are_written: bool,
}

fn growing_witnesses() -> Witnesses {
    let (mut counts, mut family) = (Counts::default(), Vec::new());
    for k in 0..257u64 {
        for (floor, bound) in [(1u64, big(0)), (64, big(1000)), (256, two(100))] {
            let q = big(floor) + &bound + 2u32;
            let (x, y) = (two(k) * &q - 1u32, pow(3, k) * &q - 1u32);
            assert!(x > big(floor).max(bound.clone()) && y > bound);
            let mut n = x.clone();
            for i in 0..k {
                assert!(n == two(k - i) * pow(3, i) * &q - 1u32);
                assert!(n > big(floor) && n.bit(0));
                n = step(&n);
                counts.add("all_odd_physical_steps");
            }
            assert!(n == y && y > big(floor));
            assert!(pow(3, k) * &x <= two(k) * &y);
            assert!(pow(27, k) * x.pow(3) <= pow(8, k) * y.pow(3));
            counts.add("all_odd_columns");
        }
    }
    for k in 7..13u64 {
        let a = 3u64.pow(k as u32 - 1);
        let b = two(a);
        let (q, remainder) = ((&b + 1u32) / pow(3, k), (&b + 1u32) % pow(3, k));
        assert!(remainder.is_zero() && q > BigUint::zero());
        let x = two(k) * q - 1u32;
        let (endpoint, odd, minimum) = trajectory(&x, k);
        assert!(endpoint == b && odd == k && minimum > big(64));
        assert!(pow(27, k) * x.pow(3) <= pow(8, k) * b.pow(3));
        // Square the single-source contribution of the specified f.
        assert!(pow(128, k) * pow(9, k) * b.pow(3) >= pow(243, k) * pow(16, k) * x.pow(3));
        let full = k <= 10;
        if full {
            let mut n = b.clone();
            for i in 0..a {
                assert!(n == two(a - i) && n > BigUint::one());
                if i + 6 < a {
                    assert!(n > big(64));
                }
                n = step(&n);
                counts.add("power_tail_physical_steps");
            }
            assert!(n.is_one());
        }
        family.push(Family {
            k,
            target_power_exponent: a,
            source_bits: x.bits(),
            target_bits: b.bits(),
            source_sha256_hexadecimal: hex(&Sha256::digest(format!("0x{x:x}").as_bytes())),
            first_floor_entry_time: k + a - 6,
            arrival_at_one: k + a,
            full_power_tail_replayed: full,
            squared_norm_lower_bound: [Big(pow(243, k)), Big(pow(128, k))],
        });
    }
    // (3/4)^7 / (1 - 3/4) = 2187/4096, cross-multiplied.
    assert!(3u64.pow(7) * 4 * 4096 == 2187 * 4u64.pow(7));
    assert!(243 > 128 && 8 < 9 && 25 < 27);
    Witnesses {
        counts,
        convergent_family: family,
        infinite_spike_function_norm: [2187, 4096],
        infinite_spike_function_and_pointwise_limit_are_written: true,
    }
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    arithmetic: &'static str,
    scale: Big,
    source_checks: Counts,
    columns: Columns,
    coefficient_limits: Limits,
    witnesses: Witnesses,
    new_survivor_contraction_horizons: u64,
    collatz_status: &'static str,
}

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    reused_verification: Vec<ReusedRecord>,
    kernel_scope: [&'static str; 6],
    written_scope: [&'static str; 6],
    python_scope: [&'static str; 5],
    not_proved: [&'static str; 5],
    external_collatz_proof_inputs: [&'static str; 0],
    standard_analysis_used_in_written_proof: [&'static str; 3],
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

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join(OUT_DIR);
    // Usage: verify-killed-operator-bounds [--reuse-build-dir DIR]
    let args: Vec<String> = env::args().skip(1).collect();
    let reuse_dir = match args.as_slice() {
        [] => None,
        [flag, dir] if flag == "--reuse-build-dir" => Some(dir.clone()),
        _ => {
            eprintln!("usage: verify-killed-operator-bounds [--reuse-build-dir DIR]");
            std::process::exit(2);
        }
    };
    fs::create_dir_all(&out).unwrap();
    let reused = reuse_records();
    let (version, builds) = if let Some(dir) = reuse_dir {
        fs::create_dir_all(&dir).unwrap();
        build_lean(&root, &out, &fs::canonicalize(dir).unwrap(), true)
    } else {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let build = env::temp_dir().join(format!("collatz-killed-operator-{:x}{:x}", std::process::id(), nanos));
        fs::create_dir(&build).unwrap();
        let result = std::panic::catch_unwind(|| build_lean(&root, &out, &build, false));
        fs::remove_dir_all(&build).unwrap();
        result.unwrap_or_else(|_| std::process::exit(1))
    };
    let (tables, source_checks) = canonical_checks();
    let columns = column_checks(&tables);
    let limits = coefficient_limit_checks(&tables);
    let witnesses = growing_witnesses();
    let replay = Replay {
        all_checks_passed: true,
        arithmetic: "exact integers and directed square roots",
        scale: Big(scale()),
        source_checks,
        columns,
        coefficient_limits: limits,
        witnesses,
        new_survivor_contraction_horizons: 0,
        collatz_status: "unresolved",
    };
    fs::write(out.join("replay.json"), json_text(&replay) + "\n").unwrap();
    let mut files: Vec<String> = MODULES.iter().map(|s| s.to_string()).collect();
    files.push("docs/KILLED-OPERATOR-BOUNDS.md".to_string());
    files.push(SELF_PATH.to_string());
    files.push(format!("{OUT_DIR}/replay.json"));
    files.extend(builds.iter().map(|b| b.log.clone()));
    files.extend(reused.iter().map(|r| r.manifest.clone()));
    let sha256 = Digests(files.into_iter().map(|name| (name.clone(), digest(&root.join(&name)))).collect());
    let record = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        lean_version: version,
        builds,
        reused_verification: reused,
        kernel_scope: [
            "uniform additive error converting affine coefficients to source sizes",
            "actual source comparison above the high-target threshold",
            "inverse sources escape every fixed bound when the target does",
            "arbitrarily large killed all-odd column witnesses at every depth",
            "convergent power-target column witnesses for every K>=7",
            "cubic ratio and integer constants for the written analysis",
        ],
        written_scope: [
            "exact killed composition operator norm as supremum of weighted columns",
            "two-sided all-depth norm bounds with exponential rate (3/2)^s for s>1",
            "constant 5 at floor64 and exponent3/2",
            "essential norm equals the maximum finite target-residue coefficient moment",
            "spectral radius and essential spectral radius both equal (3/2)^s",
            "positive summable observable with pointwise eventual zero and diverging norms",
        ],
        python_scope: [
            "canonical sources and large affine lifts with source comparisons",
            "complete killed inverse fibres reconstructed independently in two ways",
            "directed square-root enclosures for actual weighted columns",
            "large-target coefficient comparison at specified residues and quotients",
            "all-odd witnesses and explicit convergent power-target witnesses",
        ],
        not_proved: [
            "spectral or infinite-sum theorems in Lean",
            "contraction of the specific scalar survivor masses at new horizons",
            "decay of K^k applied to the constant function",
            "a survivor-conditioned renewal or mixing estimate",
            "the full Collatz conjecture or a positive-integer counterexample",
        ],
        external_collatz_proof_inputs: [],
        standard_analysis_used_in_written_proof: [
            "summability and integral bounds for positive power tails",
            "compactness of images of bounded sequences",
            "spectral radius formula in a Banach algebra and its Calkin quotient",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record) + "\n").unwrap();
    println!("All checks passed. The spectral conclusions are written; Collatz remains unresolved.");
}
