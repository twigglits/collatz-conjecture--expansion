//! Finite ordinary-Collatz transport and exact progression counterbounds: a checked-overflow native
//! census (the Rust source `censored_progression_census.rs` compiled with `rustc`) against an
//! independent census that rounds the exact affine weights, exact comparisons of the recorded
//! interval endpoints, a replay of the transport identities in exact rationals, and fresh Lean
//! builds. It reproduces the output of the Python script `verify_censored_progression_transport.py`.

use collatz_search::python_dict::Counter;
use collatz_search::python_float;
use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-censored-progression-transport.rs";
const OUT_DIR: &str = "results/censored-progression-transport";
const SCALE: u128 = 1 << 64;
const SOURCES: [&str; 2] =
    ["lean/CensoredProgressionTransport.lean", "lean/CensoredProgressionCertificates.lean"];
const TRANSPORT_THEOREMS: [&str; 8] = [
    "scaled_deficit", "even_transport", "odd_transport", "odd_loss_identity",
    "odd_correction_identity", "deficit_bounds", "correction_bounds", "population_transport",
];
const CERTIFICATE_THEOREMS: [&str; 3] =
    ["native_k17_gt_two", "native_k20_gt_nine", "native_k20_gt_eight_corrections"];
const PRIOR: &str = "results/censored-deficit-clock/verification.json";

/// An ordered map, like a Python dict.
struct Ordered<T>(Vec<(String, T)>);

impl<T: Serialize> Serialize for Ordered<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn theorems(stem: &str) -> &'static [&'static str] {
    match stem {
        "CensoredProgressionTransport" => &TRANSPORT_THEOREMS,
        "CensoredProgressionCertificates" => &CERTIFICATE_THEOREMS,
        _ => panic!("unknown source {stem}"),
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn save<T: Serialize>(path: &Path, value: &T) {
    fs::write(path, pretty(value) + "\n").unwrap();
}

/// `round(time.monotonic() - start, 3)`.
fn seconds_since(start: Instant) -> f64 {
    python_float::round(start.elapsed().as_secs_f64(), 3)
}

fn number(v: &BigInt) -> serde_json::Number {
    serde_json::Number::from_str(&v.to_string()).unwrap()
}

/// An exact rational, reduced with a positive denominator, like `Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Fr {
    n: BigInt,
    d: BigInt,
}

fn gcd(a: BigUint, b: BigUint) -> BigUint {
    let (mut a, mut b) = (a, b);
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Fr {
    fn new(n: BigInt, d: BigInt) -> Fr {
        assert!(!d.is_zero());
        let g = BigInt::from(gcd(n.magnitude().clone(), d.magnitude().clone()));
        let (mut n, mut d) = if g.is_zero() { (n, d) } else { (n / &g, d / &g) };
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Fr { n, d }
    }
    fn int(n: i64) -> Fr {
        Fr::new(BigInt::from(n), BigInt::from(1))
    }
    fn ratio(n: i64, d: i64) -> Fr {
        Fr::new(BigInt::from(n), BigInt::from(d))
    }
    fn add(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn div(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d, &self.d * &o.n)
    }
    fn le(&self, o: &Fr) -> bool {
        &self.n * &o.d <= &o.n * &self.d
    }
    fn lt(&self, o: &Fr) -> bool {
        &self.n * &o.d < &o.n * &self.d
    }
    fn ratio_json(&self) -> [serde_json::Number; 2] {
        [number(&self.n), number(&self.d)]
    }
}

fn big(text: &str) -> BigInt {
    BigInt::from_str(text).unwrap()
}

/// One census row; the keys of the native program's output, in its order.
#[derive(Serialize, Deserialize, PartialEq, Eq, Clone)]
#[serde(deny_unknown_fields)]
struct Row {
    binary_exponent: u64,
    #[serde(rename = "X")]
    x: u64,
    #[serde(rename = "Y")]
    y: u64,
    ordinary_clock: u64,
    scale: String,
    prefix_sum_lower: String,
    prefix_sum_upper: String,
    progression_sum_lower: String,
    progression_sum_upper: String,
    correction_sum_lower: String,
    correction_sum_upper: String,
    ordinary_steps: u64,
    odd_steps: u64,
    alive_at_cutoff: u64,
    progression_sources: u64,
}

fn read_row(path: &Path) -> Row {
    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

fn authenticate(record: &Value) -> usize {
    let hashes = record["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(*expected == digest(&root(path)).as_str(), "{path}");
    }
    hashes.len()
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir(prefix: &str) -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("{prefix}{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(t.as_secs()).unwrap(), t.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00",
        rem / 3600, rem / 60 % 60, rem % 60
    )
}

#[derive(Serialize)]
struct Provenance {
    source: &'static str,
    source_sha256: String,
    rustc_version: String,
    compile_command: Vec<String>,
    binary_sha256: String,
    run_command: Vec<String>,
    verified_at_utc: String,
    fresh_native_run: bool,
    returncode: i32,
    elapsed_seconds: f64,
    census_sha256: String,
}

/// Fresh checked-overflow native runs, sequentially, at two cutoffs.
fn native_censuses() -> Vec<(u64, Row)> {
    let out = Command::new("rustc").arg("--version").output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    let mut rows = Vec::new();
    let directory = temp_dir("collatz-censored-progression-rust-");
    let binary = directory.0.join("census");
    let command: Vec<String> = [
        "rustc", "-O", "-C", "overflow-checks=yes", "censored_progression_census.rs", "-o",
        &binary.display().to_string(),
    ]
    .map(str::to_owned)
    .to_vec();
    let status = Command::new(&command[0]).args(&command[1..]).current_dir(ROOT).status().unwrap();
    assert!(status.success(), "rustc failed");
    let binary_hash = digest(&binary);
    for k in [17_u64, 20] {
        let start = Instant::now();
        let run = vec![binary.display().to_string(), k.to_string()];
        let result = Command::new(&run[0]).arg(&run[1]).current_dir(ROOT).output().unwrap();
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        assert!(result.stderr.is_empty(), "{}", String::from_utf8_lossy(&result.stderr));
        let row: Row = serde_json::from_str(&String::from_utf8(result.stdout).unwrap()).unwrap();
        assert!(row.x == 1 << k && row.y == 3 * (1 << k) + 2);
        assert!(row.ordinary_clock == 8 * k && big(&row.scale) == BigInt::from(SCALE));
        assert!(row.progression_sources == row.x);
        let path = root(OUT_DIR).join(format!("native-k{k}.json"));
        if path.exists() {
            assert!(read_row(&path) == row, "Native result changed");
        }
        save(&path, &row);
        save(
            &root(OUT_DIR).join(format!("native-k{k}-provenance.json")),
            &Provenance {
                source: "censored_progression_census.rs",
                source_sha256: digest(&root("censored_progression_census.rs")),
                rustc_version: version.clone(),
                compile_command: command.clone(),
                binary_sha256: binary_hash.clone(),
                run_command: run,
                verified_at_utc: utc_now(),
                fresh_native_run: true,
                returncode: 0,
                elapsed_seconds: seconds_since(start),
                census_sha256: digest(&path),
            },
        );
        println!("Native census k={k}: {} ordinary steps", row.ordinary_steps);
        rows.push((k, row));
    }
    rows
}

/// Round the EXACT weight n*3^odd/(2^even*state) at each clock, with unbounded integers for the
/// affine numerators (the states fit in 128 bits, checked).
fn independent_census(k: u64) -> (Row, f64) {
    let x_cut = 1_u64 << k;
    let horizon = 8 * k;
    let y_cut = 3 * x_cut + 2;
    let (mut all_lo, mut all_hi, mut prog_lo, mut prog_hi, mut corr_lo, mut corr_hi) =
        (0_u128, 0_u128, 0_u128, 0_u128, 0_u128, 0_u128);
    let (mut steps, mut odd_steps, mut alive, mut prog_count) = (0_u64, 0_u64, 0_u64, 0_u64);
    let start = Instant::now();
    for n in 1..=y_cut {
        let mut state = u128::from(n);
        let mut elapsed = 0_u64;
        // numerator * SCALE, and the number of even steps (two_power = 2^even).
        let mut scaled = BigUint::from(n) << 64_u32;
        let mut even = 0_u32;
        let (mut a_lo, mut a_hi) = (0_u128, 0_u128);
        while elapsed < horizon && state != 1 {
            let denominator = BigUint::from(state) << even;
            let quotient = &scaled / &denominator;
            let exact = &quotient * &denominator == scaled;
            let lo = quotient.to_u128().expect("fits");
            let hi = lo + u128::from(!exact);
            assert!(lo <= hi && hi <= SCALE);
            a_lo += SCALE - hi;
            a_hi += SCALE - lo;
            if state & 1 == 1 {
                scaled *= 3_u32;
                state = state.checked_mul(3).and_then(|s| s.checked_add(1)).expect("no overflow");
                odd_steps += 1;
            } else {
                even += 1;
                state /= 2;
            }
            elapsed += 1;
            steps += 1;
        }
        alive += u64::from(state != 1);
        assert!(a_lo <= a_hi && a_hi <= u128::from(horizon) * SCALE);
        all_lo += a_lo;
        all_hi += a_hi;
        if n >= 5 && n % 3 == 2 {
            prog_count += 1;
            prog_lo += a_lo;
            prog_hi += a_hi;
            let cap = u128::from(elapsed + 1) * SCALE;
            let denominator = 2 * u128::from(n);
            corr_lo += (cap - a_hi) / denominator;
            let (high, remainder) = ((cap - a_lo) / denominator, (cap - a_lo) % denominator);
            corr_hi += high + u128::from(remainder != 0);
        }
        if n % 65536 == 0 {
            println!("Independent affine census: {n}/{y_cut} sources");
        }
    }
    assert!(prog_count == x_cut);
    let row = Row {
        binary_exponent: k,
        x: x_cut,
        y: y_cut,
        ordinary_clock: horizon,
        scale: SCALE.to_string(),
        prefix_sum_lower: all_lo.to_string(),
        prefix_sum_upper: all_hi.to_string(),
        progression_sum_lower: prog_lo.to_string(),
        progression_sum_upper: prog_hi.to_string(),
        correction_sum_lower: corr_lo.to_string(),
        correction_sum_upper: corr_hi.to_string(),
        ordinary_steps: steps,
        odd_steps,
        alive_at_cutoff: alive,
        progression_sources: prog_count,
    };
    (row, seconds_since(start))
}

fn compare_censuses(native: &Row, independent: &Row) {
    assert!(native.binary_exponent == independent.binary_exponent, "binary_exponent");
    assert!(native.x == independent.x, "X");
    assert!(native.y == independent.y, "Y");
    assert!(native.ordinary_clock == independent.ordinary_clock, "ordinary_clock");
    assert!(native.scale == independent.scale, "scale");
    assert!(native.ordinary_steps == independent.ordinary_steps, "ordinary_steps");
    assert!(native.odd_steps == independent.odd_steps, "odd_steps");
    assert!(native.alive_at_cutoff == independent.alive_at_cutoff, "alive_at_cutoff");
    assert!(native.progression_sources == independent.progression_sources, "progression_sources");
    for (n_lo, i_lo, i_hi, n_hi) in [
        (&native.prefix_sum_lower, &independent.prefix_sum_lower, &independent.prefix_sum_upper, &native.prefix_sum_upper),
        (&native.progression_sum_lower, &independent.progression_sum_lower, &independent.progression_sum_upper, &native.progression_sum_upper),
        (&native.correction_sum_lower, &independent.correction_sum_lower, &independent.correction_sum_upper, &native.correction_sum_upper),
    ] {
        assert!(big(n_lo) <= big(i_lo));
        assert!(big(i_hi) <= big(n_hi));
    }
}

#[derive(Serialize)]
struct Comparison {
    binary_exponent: u64,
    clock: serde_json::Number,
    delta_lower: [serde_json::Number; 2],
    delta_upper: [serde_json::Number; 2],
    correction_lower: [serde_json::Number; 2],
    correction_upper: [serde_json::Number; 2],
    #[serde(rename = "delta_X_over_T_lower")]
    delta_x_over_t_lower: [serde_json::Number; 2],
    #[serde(rename = "delta_X_over_correction_upper")]
    delta_x_over_correction_upper: [serde_json::Number; 2],
    #[serde(rename = "strictly_rejected_T_over_X_multiplier")]
    strictly_rejected_t_over_x_multiplier: u64,
}

fn comparisons(row: &Row, multiplier: u64) -> Comparison {
    let (x, y, t, s) = (BigInt::from(row.x), BigInt::from(row.y), BigInt::from(row.ordinary_clock), big(&row.scale));
    let (sl, sh, pl, ph) = (
        big(&row.prefix_sum_lower), big(&row.prefix_sum_upper),
        big(&row.progression_sum_lower), big(&row.progression_sum_upper),
    );
    let (el, eh) = (big(&row.correction_sum_lower), big(&row.correction_sum_upper));
    let m = BigInt::from(multiplier);
    let lo = Fr::new(pl.clone(), &x * &s).sub(&Fr::new(sh.clone(), &y * &s));
    let hi = Fr::new(ph, &x * &s).sub(&Fr::new(sl, &y * &s));
    assert!(Fr::int(0).lt(&lo) && lo.le(&hi));
    assert!(Fr::new(&m * &t, x.clone()).lt(&lo));
    assert!(&y * &pl > &x * &sh + &m * &t * &y * &s);
    let correction_upper = Fr::new(eh.clone(), s.clone());
    let x_fr = Fr::new(x.clone(), BigInt::from(1));
    if row.binary_exponent == 20 {
        assert!(Fr::int(8).mul(&correction_upper).lt(&x_fr.mul(&lo)));
        assert!(&y * &pl > &x * &sh + BigInt::from(8) * &y * &eh);
    }
    Comparison {
        binary_exponent: row.binary_exponent,
        clock: number(&t),
        delta_lower: lo.ratio_json(),
        delta_upper: hi.ratio_json(),
        correction_lower: Fr::new(el, s).ratio_json(),
        correction_upper: correction_upper.ratio_json(),
        delta_x_over_t_lower: lo.mul(&x_fr).div(&Fr::new(t, BigInt::from(1))).ratio_json(),
        delta_x_over_correction_upper: lo.mul(&x_fr).div(&correction_upper).ratio_json(),
        strictly_rejected_t_over_x_multiplier: multiplier,
    }
}

#[derive(Serialize)]
struct CensusRecord {
    status: &'static str,
    verified_at_utc: String,
    independent_python_seconds: f64,
    independent_method: &'static str,
    independent_interval_containment: bool,
    comparisons: Vec<Comparison>,
    sha256: Ordered<String>,
}

/// The names of the files of the results directory ending in `.json` that start with `native-k`,
/// as `sorted(OUT.glob("native-k*.json"))`.
fn native_files() -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(root(OUT_DIR))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.starts_with("native-k") && n.ends_with(".json"))
        .collect();
    names.sort();
    names.into_iter().map(|n| format!("{OUT_DIR}/{n}")).collect()
}

fn run_census_stage() -> Value {
    let rows = native_censuses();
    let native17 = &rows[0].1;
    let native20 = &rows[1].1;
    let (independent, seconds) = independent_census(17);
    compare_censuses(native17, &independent);
    let checks = vec![comparisons(native17, 2), comparisons(native20, 9), comparisons(&independent, 2)];
    save(&root(OUT_DIR).join("independent-k17.json"), &independent);
    let mut paths = vec!["censored_progression_census.rs".to_owned(), SELF_PATH.to_owned()];
    paths.extend(native_files());
    paths.push(format!("{OUT_DIR}/independent-k17.json"));
    let record = CensusRecord {
        status: "passed",
        verified_at_utc: utc_now(),
        independent_python_seconds: seconds,
        independent_method: "Direct exact affine weights, directed rounding at every alive ordinary clock.",
        independent_interval_containment: true,
        comparisons: checks,
        sha256: Ordered(paths.iter().map(|p| (p.clone(), digest(&root(p)))).collect()),
    };
    save(&root(OUT_DIR).join("census.json"), &record);
    serde_json::to_value(&record).unwrap()
}

type Prefix = (Vec<Fr>, Vec<u64>, Vec<bool>);

/// Separate Fraction-product implementation, stopped within the clock.
fn rational_prefix(n: u64, horizon: u64, counts: &mut Counter) -> Prefix {
    let mut state = u128::from(n);
    let mut w = Fr::int(1);
    let mut deficit = Fr::int(0);
    let mut elapsed = 0_u64;
    let mut numerator = BigInt::from(n);
    let mut two_power = BigInt::from(1);
    let mut deficits = vec![deficit.clone()];
    let mut times = vec![0];
    let mut arrived = vec![state == 1];
    for _ in 0..horizon {
        if state != 1 {
            deficit = deficit.add(&Fr::int(1).sub(&w));
            if state & 1 == 1 {
                w = w.mul(&Fr::new(BigInt::from(3 * state), BigInt::from(3 * state + 1)));
                numerator *= 3;
                state = 3 * state + 1;
            } else {
                state /= 2;
                two_power *= 2;
            }
            elapsed += 1;
            counts.add("fraction_weight_steps", 1);
            assert!(w == Fr::new(numerator.clone(), &two_power * BigInt::from(state)));
        }
        deficits.push(deficit.clone());
        times.push(elapsed);
        arrived.push(state == 1);
    }
    counts.add("bounded_fraction_prefixes", 1);
    (deficits, times, arrived)
}

fn replay() -> Counter {
    let mut counts = Counter::new();
    let horizon = 128_u64;
    for n in 1..=1024_u64 {
        let q = 3 * n + 2;
        let dn = rational_prefix(n, horizon, &mut counts).0;
        let de = rational_prefix(2 * n, horizon + 1, &mut counts).0;
        let d_odd = rational_prefix(2 * n + 1, horizon + 2, &mut counts).0;
        let (dq, lq, arrived) = rational_prefix(q, horizon, &mut counts);
        let loss = Fr::ratio(1, i64::try_from(2 * q).unwrap());
        for t in 0..=usize::try_from(horizon).unwrap() {
            assert!(de[t + 1] == dn[t]);
            let numerator = Fr::int(1 + i64::try_from(lq[t]).unwrap()).sub(&dq[t]);
            let error = loss.mul(&numerator);
            assert!(d_odd[t + 2] == dq[t].add(&error));
            assert!(loss.le(&error) && error.le(&Fr::int(i64::try_from(t + 1).unwrap()).mul(&loss)));
            counts.add("exact_even_transport_checks", 1);
            counts.add("exact_odd_transport_and_correction_checks", 1);
            counts.add(if arrived[t] { "arrived_child_checks" } else { "alive_child_checks" }, 1);
        }
    }
    let populations: Vec<Prefix> = (1..195_u64).map(|n| rational_prefix(n, 66, &mut counts)).collect();
    let pop = |n: u64| &populations[usize::try_from(n - 1).unwrap()];
    for x in [1_u64, 2, 4, 8, 16, 32, 64] {
        for t in [0_usize, 1, 2, 8, 32, 64] {
            let sum = |range: std::ops::RangeInclusive<u64>, f: &dyn Fn(u64) -> Fr| {
                range.fold(Fr::int(0), |acc, n| acc.add(&f(n)))
            };
            let left = sum(1..=2 * x + 1, &|n| pop(n).0[t + 2].clone());
            let even = sum(1..=x, &|n| pop(n).0[t + 1].clone());
            let odd = sum(1..=x, &|n| pop(3 * n + 2).0[t].clone());
            let correction = sum(1..=x, &|n| {
                let p = pop(3 * n + 2);
                let top = Fr::int(1 + i64::try_from(p.1[t]).unwrap()).sub(&p.0[t]);
                top.div(&Fr::int(i64::try_from(2 * (3 * n + 2)).unwrap()))
            });
            assert!(left == even.add(&odd).add(&correction));
            counts.add("exact_population_transport_checks", 1);
        }
    }
    counts
}

fn write_certificates() {
    let rows: Vec<Row> = [17, 20]
        .iter()
        .map(|k| read_row(&root(OUT_DIR).join(format!("native-k{k}.json"))))
        .collect();
    let mut statements = Vec::new();
    for (r, c, name) in [(&rows[0], 2, "native_k17_gt_two"), (&rows[1], 9, "native_k20_gt_nine")] {
        statements.push(format!(
            "theorem {name} :\n    ({} : Nat) * {} >\n      {} * {} +\n      {c} * {} * {} * {} := by decide\n",
            r.y, r.progression_sum_lower, r.x, r.prefix_sum_upper, r.ordinary_clock, r.y, r.scale
        ));
    }
    let r = &rows[1];
    statements.push(format!(
        "theorem native_k20_gt_eight_corrections :\n    ({} : Nat) * {} >\n      {} * {} +\n      8 * {} * {} := by decide\n",
        r.y, r.progression_sum_lower, r.x, r.prefix_sum_upper, r.y, r.correction_sum_upper
    ));
    let prints: Vec<String> = CERTIFICATE_THEOREMS.iter().map(|n| format!("#print axioms {n}")).collect();
    let text = format!(
        "/- Generated by verify_censored_progression_transport.py.\n   Kernel arithmetic on recorded interval endpoints only.\n   The finite population census is a separate native computation. -/\nimport Std\n\nnamespace CensoredProgressionCertificates\n\n{}\n{}\n\nend CensoredProgressionCertificates\n",
        statements.join("\n"),
        prints.join("\n")
    );
    fs::write(root(SOURCES[1]), text).unwrap();
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if i > 0 && text.as_bytes()[i - 1] != b'\n' {
            match text[i..].find('\n') {
                Some(k) => i += k + 1,
                None => break,
            }
            continue;
        }
        let step = text[i..].chars().next().unwrap().len_utf8();
        if text.as_bytes()[i] == b'\'' {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(r) = rest.strip_prefix(" depends on axioms:") {
                    let r2 = r.trim_start();
                    if let Some(inner) = r2.strip_prefix('[') {
                        if let Some(k) = inner.find(']') {
                            blocks.push((name.to_owned(), inner[..k].to_owned()));
                            i = text.len() - (inner.len() - k - 1);
                            continue;
                        }
                    }
                } else if rest.starts_with(" does not depend on any axioms") {
                    blocks.push((name.to_owned(), String::new()));
                    i = end + 1 + " does not depend on any axioms".len();
                    continue;
                }
            }
        }
        i += step;
    }
    blocks
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir("collatz-censored-progression-lean-");
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> =
            ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()].to_vec();
        let start = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_blocks(&text);
        let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
        let wanted: Vec<String> = theorems(stem).iter().map(|t| format!("{stem}.{t}")).collect();
        assert!(names == wanted.iter().map(String::as_str).collect());
        assert!(roots.len() == theorems(stem).len());
        for (_, axioms) in &roots {
            assert!(axioms
                .split(',')
                .map(str::trim)
                .filter(|a| !a.is_empty())
                .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            if stem.ends_with("Certificates") {
                assert!(axioms.is_empty());
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: seconds_since(start),
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay<'a> {
    status: &'static str,
    counts: &'a Counter,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    map_scope: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    census_stage_reused_after_authentication: bool,
    census_verified_at_utc: String,
    native_scope: &'static str,
    independent_scope: &'static str,
    finite_replay_counts: Counter,
    kernel_scope: &'static str,
    written_scope: &'static str,
    external_scope: &'static str,
    floating_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_replay_counts: &'a Counter,
}

/// argparse's long options accept any unambiguous prefix.
fn parse_flag(arg: &str) -> Option<&'static str> {
    ["--census-only", "--reuse-census"]
        .into_iter()
        .find(|option| arg.len() > 2 && option.starts_with(arg))
}

fn main() {
    let (mut census_only, mut reuse_census) = (false, false);
    for arg in env::args().skip(1) {
        match parse_flag(&arg) {
            Some("--census-only") => census_only = true,
            Some(_) => reuse_census = true,
            None => {
                eprintln!("usage: verify-censored-progression-transport [-h] [--census-only] [--reuse-census]");
                eprintln!("error: unrecognized arguments: {arg}");
                std::process::exit(2);
            }
        }
    }
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: Value = serde_json::from_str(&fs::read_to_string(root(PRIOR)).unwrap()).unwrap();
    let prior = authenticate(&prior);
    let census: Value;
    if reuse_census {
        census = serde_json::from_str(&fs::read_to_string(out.join("census.json")).unwrap()).unwrap();
        assert!(census["status"] == "passed");
        authenticate(&census);
        compare_censuses(&read_row(&out.join("native-k17.json")), &read_row(&out.join("independent-k17.json")));
        for (k, c) in [(17, 2), (20, 9)] {
            comparisons(&read_row(&out.join(format!("native-k{k}.json"))), c);
        }
    } else {
        census = run_census_stage();
    }
    if census_only {
        println!("Census stage passed; no final verification manifest was written.");
        return;
    }
    write_certificates();
    let (version, builds) = build();
    let counts = replay();
    save(&out.join("replay.json"), &Replay { status: "passed", counts: &counts });
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend(
        [
            SELF_PATH, "censored_progression_census.rs", "docs/CENSORED-PROGRESSION-TRANSPORT.md",
            "docs/CENSORED-DEFICIT-CLOCK.md", PRIOR,
        ]
        .map(str::to_owned),
    );
    let mut written: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    written.sort();
    files.extend(written);
    let kernel_roots = TRANSPORT_THEOREMS.len() + CERTIFICATE_THEOREMS.len();
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        map_scope: "Ordinary Collatz and clocks stopped at first arrival at one.",
        lean_version: version,
        builds,
        kernel_theorems_audited: kernel_roots,
        prior_hashes_validated: Ordered(vec![(PRIOR.to_owned(), prior)]),
        census_stage_reused_after_authentication: reuse_census,
        census_verified_at_utc: census["verified_at_utc"].as_str().unwrap().to_owned(),
        native_scope: "Checked-overflow Rust finite censuses through 393218 and 3145730 at ordinary clocks 136 and 160; not kernel certified.",
        independent_scope: "Python unbounded integers reconstruct exact affine weights through 393218 at clock 136; direct intervals lie inside native intervals and all step/alive counts match. No full independent replay at the larger cutoff.",
        finite_replay_counts: counts.clone(),
        kernel_scope: "Finite stopped-weight transport and bounds for actual ordinary-map recursion; finite population parity splitting; three closed integer comparisons of recorded census endpoints. The census endpoints themselves are not kernel derived.",
        written_scope: "The summed correction is at most (t+1) H_X/6. The exact population recurrence separates progression sampling error from the positive affine correction.",
        external_scope: "No external theorem or asymptotic input is needed for this transport or its finite counterbounds. The earlier proposed zero-limit criterion retains its separate written and external assumptions.",
        floating_scope: "No floating-point verification decisions; interval scale 2^64 and all comparisons are exact integers or Fractions.",
        not_proved: [
            "Failure of every constant in an O(t/X) or O(t log X/X) progression estimate.",
            "Failure of every constant multiple of the explicit correction.",
            "Any effective asymptotic bound on the progression sampling error or the all-source censored mean.",
            "The all-source zero limit, escape exclusion, other-cycle exclusion, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    save(&out.join("verification.json"), &record);
    println!("{}", pretty(&Summary { status: "passed", kernel_roots, finite_replay_counts: &counts }));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractions_reduce_and_compare() {
        let a = Fr::ratio(2, 4);
        assert!(a == Fr::ratio(1, 2) && a.lt(&Fr::ratio(2, 3)) && Fr::int(0).lt(&a));
        assert_eq!(a.sub(&Fr::ratio(3, 4)).ratio_json()[0].to_string(), "-1");
    }

    #[test]
    fn axiom_lists_are_found_at_line_starts() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\nx\n'A.c' does not depend on any axioms\n";
        assert_eq!(
            axiom_blocks(text),
            vec![("A.b".to_owned(), "propext, Quot.sound".to_owned()), ("A.c".to_owned(), String::new())]
        );
    }

    #[test]
    fn option_prefixes_are_accepted() {
        assert_eq!(parse_flag("--census"), Some("--census-only"));
        assert_eq!(parse_flag("--reuse-census"), Some("--reuse-census"));
        assert_eq!(parse_flag("--"), None);
    }
}
