//! Audit of reflected coalescence and of full periods versus source prefixes for shortcut
//! Collatz: exact reflection and adjacent-coalescence counts through depth 20, finite
//! initial-interval populations against the ordinary and shortcut hitting times, the checks of
//! two earlier records, and the fresh Lean builds of the all-depth reflection theorems.
//!
//! The density conclusions remain written arguments; finite population counts are exact
//! checks, not estimates of an uncomputed asymptotic density. It reproduces the output of the
//! Python script `verify_prefix_coalescence.py`.

use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-prefix-coalescence.rs";
const SOURCE: &str = "lean/ReflectedCoalescence.lean";
const THEOREMS: [&str; 7] = [
    "reflected_pair", "reflected_residue", "reflected_adjacent_coalescence",
    "minus_cycle_closed", "minus_cycle_trapped", "minus5_no_one", "plus5_hits_one",
];
const PUBLISHED_COUNTS: [u64; 20] = [
    0, 0, 1, 3, 8, 18, 39, 82, 170, 351, 721, 1476, 3012, 6130, 12450, 25241, 51105, 103358,
    208840, 421643,
];

/// A map whose entries keep the order they were inserted in, like a Python dict.
#[derive(Clone)]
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

/// An arbitrary-size integer written as a plain JSON number.
struct N(BigInt);

impl Serialize for N {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = serde_json::from_str(&self.0.to_string()).unwrap();
        number.serialize(serializer)
    }
}

/// A fraction in lowest terms with positive denominator, written `[numerator, denominator]`.
#[derive(Clone, PartialEq)]
struct Q {
    n: BigInt,
    d: BigInt,
}

impl Q {
    fn new(n: BigInt, d: BigInt) -> Q {
        assert!(!d.is_zero());
        let (n, d) = if d < BigInt::zero() { (-n, -d) } else { (n, d) };
        let (mut a, mut b) = (n.clone(), d.clone());
        while !b.is_zero() {
            let r = &a % &b;
            a = b;
            b = r;
        }
        let g = if a.is_zero() { BigInt::one() } else { a.magnitude().clone().into() };
        Q { n: n / &g, d: d / &g }
    }
    fn int(n: u64) -> Q {
        Q::new(BigInt::from(n), BigInt::one())
    }
    fn add(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn lt(&self, o: &Q) -> bool {
        &self.n * &o.d < &o.n * &self.d
    }
}

impl Serialize for Q {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        (N(self.n.clone()), N(self.d.clone())).serialize(serializer)
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn index(x: u64) -> usize {
    usize::try_from(x).expect("fits in usize")
}

fn mul3(n: u64) -> u64 {
    n.checked_mul(3).expect("no overflow")
}

fn plus(n: u64) -> u64 {
    if n & 1 == 1 { mul3(n).checked_add(1).expect("no overflow") / 2 } else { n / 2 }
}

fn ordinary(n: u64) -> u64 {
    if n & 1 == 1 { mul3(n).checked_add(1).expect("no overflow") } else { n / 2 }
}

#[derive(Serialize)]
struct PeriodRow {
    shortcut_depth: u64,
    period: u64,
    coalescing_adjacent_residues: u64,
    coalescing_adjacent_proportion: Q,
    full_positive_period_cycle_sources: u64,
    full_positive_period_cycle_proportion: Q,
}

#[derive(Serialize)]
struct Decay {
    q: u64,
    shortcut_depth: u64,
    written_full_period_upper_bound: Q,
}

#[derive(Serialize)]
struct Periods {
    counts: Ordered<u64>,
    periods: Vec<PeriodRow>,
    decay_bound_arithmetic: Vec<Decay>,
    minus_cycle: [u64; 3],
    plus5_first_one_time: u64,
    published_sequence_comparison: &'static str,
    scope: &'static str,
}

fn period_checks() -> Periods {
    let depth = 20u64;
    let mut endpoint_plus: Vec<u64> = (0..=(1u64 << depth)).collect();
    let mut endpoint_minus = endpoint_plus.clone();
    let mut weight_plus = vec![0u64; endpoint_plus.len()];
    let mut weight_minus = vec![0u64; endpoint_minus.len()];
    let (mut identities, mut comparisons) = (0u64, 0u64);
    let mut rows: Vec<PeriodRow> = Vec::new();
    for k in 1..=depth {
        for (r, value) in endpoint_plus.iter_mut().enumerate() {
            if *value & 1 == 1 {
                *value = mul3(*value).checked_add(1).expect("no overflow") / 2;
                weight_plus[r] += 1;
            } else {
                *value /= 2;
            }
        }
        for (r, value) in endpoint_minus.iter_mut().enumerate() {
            if *value & 1 == 1 {
                *value = (mul3(*value) - 1) / 2;
                weight_minus[r] += 1;
            } else {
                *value /= 2;
            }
        }
        let period = 1u64 << k;
        let power_three: Vec<u64> =
            (0..=k).map(|j| 3u64.checked_pow(u32::try_from(j).expect("fits in u32")).expect("no overflow")).collect();
        for r in 0..=period {
            let reflected = index(period - r);
            let r = index(r);
            assert!(weight_minus[r] == weight_plus[reflected], "{k} {r}");
            assert!(
                endpoint_minus[r].checked_add(endpoint_plus[reflected]).expect("no overflow")
                    == power_three[index(weight_minus[r])],
                "{k} {r}"
            );
            identities += 1;
        }
        let mut adjacent = 0u64;
        for r in 0..period {
            let mirror = index(period - 1 - r);
            let r = index(r);
            let good_plus = endpoint_plus[r] == endpoint_plus[r + 1] && weight_plus[r] == weight_plus[r + 1];
            let good_minus =
                endpoint_minus[mirror] == endpoint_minus[mirror + 1] && weight_minus[mirror] == weight_minus[mirror + 1];
            assert!(good_plus == good_minus, "{k} {r}");
            adjacent += u64::from(good_plus);
            comparisons += 1;
        }
        assert!(adjacent == PUBLISHED_COUNTS[index(k - 1)]);
        if let Some(last) = rows.last() {
            assert!(adjacent >= 2 * last.coalescing_adjacent_residues);
        }
        let terminal = (1..=index(period)).filter(|&r| endpoint_plus[r] == 1 || endpoint_plus[r] == 2).count();
        let terminal = u64::try_from(terminal).expect("fits in u64");
        rows.push(PeriodRow {
            shortcut_depth: k,
            period,
            coalescing_adjacent_residues: adjacent,
            coalescing_adjacent_proportion: Q::new(BigInt::from(adjacent), BigInt::from(period)),
            full_positive_period_cycle_sources: terminal,
            full_positive_period_cycle_proportion: Q::new(BigInt::from(terminal), BigInt::from(period)),
        });
        println!("Exact period passed: {k} adjacent classes: {adjacent}");
    }
    let minus = |n: u64| if n & 1 == 1 { (mul3(n) - 1) / 2 } else { n / 2 };
    assert!([5, 7, 10].map(minus) == [7, 10, 5]);
    let mut x = 5;
    for _ in 0..4 {
        x = plus(x);
    }
    assert!(x == 1);
    let mut decay = Vec::new();
    for q in [0u64, 6, 12, 24, 48, 96] {
        let e = u32::try_from(q).expect("fits in u32");
        let upper = Q::new(BigInt::from(390) * BigInt::from(38).pow(e), BigInt::from(64).pow(e));
        assert!(upper == Q::new(BigInt::from(390) * BigInt::from(19).pow(e), BigInt::from(32).pow(e)));
        if q >= 12 {
            assert!(upper.lt(&Q::int(1)));
        }
        decay.push(Decay { q, shortcut_depth: 6 * q, written_full_period_upper_bound: upper });
    }
    Periods {
        counts: Ordered(vec![
            ("reflected_weight_and_endpoint_identities".to_string(), identities),
            ("reflected_adjacent_mask_comparisons".to_string(), comparisons),
        ]),
        periods: rows,
        decay_bound_arithmetic: decay,
        minus_cycle: [5, 7, 10],
        plus5_first_one_time: 4,
        published_sequence_comparison: "https://oeis.org/A398792",
        scope: "Exhaustive finite arithmetic through depth 20; the all-depth reflection is separately kernel proved, and the decay limit is written.",
    }
}

#[derive(Serialize, Clone)]
struct Scope {
    source_cutoff: u64,
    certified_time_rows: u64,
    direct_sources: u64,
    direct_steps: u64,
    maximum_time_on_initial_interval: u64,
}

fn entry_times(step: fn(u64) -> u64, terminal: &[u64], cutoff: u64) -> (HashMap<u64, u64>, Scope) {
    let mut times: HashMap<u64, u64> = terminal.iter().map(|&n| (n, 0)).collect();
    for n in 1..=cutoff {
        let (mut x, mut path, mut seen) = (n, Vec::new(), HashSet::new());
        while !times.contains_key(&x) {
            assert!(!seen.contains(&x), "unclassified cycle {n} {x}");
            assert!(path.len() < 100000, "unresolved trajectory {n}");
            seen.insert(x);
            path.push(x);
            x = step(x);
        }
        let mut t = times[&x];
        for &x in path.iter().rev() {
            t += 1;
            times.insert(x, t);
        }
    }
    for (&n, &t) in &times {
        if terminal.contains(&n) {
            assert!(t == 0);
        } else {
            assert!(t == 1 + times[&step(n)], "{n} {t}");
        }
    }
    // Direct full replay uses no previously computed hitting-time entry.
    let mut direct_steps = 0u64;
    for n in 1..=4096u64 {
        let (mut x, mut t) = (n, 0u64);
        while !terminal.contains(&x) {
            x = step(x);
            t += 1;
            assert!(t < 100000);
        }
        assert!(t == times[&n]);
        direct_steps += t;
    }
    let scope = Scope {
        source_cutoff: cutoff,
        certified_time_rows: u64::try_from(times.len()).expect("fits in u64"),
        direct_sources: 4096,
        direct_steps,
        maximum_time_on_initial_interval: (1..=cutoff).map(|n| times[&n]).max().unwrap(),
    };
    (times, scope)
}

#[derive(Serialize)]
struct Enclosure {
    positive_series_terms: u64,
    lower: Q,
    upper: Q,
}

#[derive(Serialize)]
#[allow(non_snake_case)]
struct Population {
    source_cutoff: u64,
    ordinary_clock_floor_11_log_X: u64,
    shortcut_clock_ceil_11_log_X: u64,
    ordinary_one_hits_within_clock: u64,
    shortcut_cycle_hits_within_clock: u64,
    source_fraction_of_shortcut_parity_period: Q,
}

#[derive(Serialize)]
struct Prefix {
    ordinary_first_one: Scope,
    shortcut_first_cycle_entry: Scope,
    log_two_enclosure: Enclosure,
    populations: Vec<Population>,
    scope: &'static str,
}

fn prefix_checks() -> Prefix {
    let cutoff = 1u64 << 16;
    let (raw, raw_scope) = entry_times(ordinary, &[1], cutoff);
    let (shortcut, shortcut_scope) = entry_times(plus, &[1, 2], cutoff);
    let terms = 24u64;
    let mut sum = Q::int(0);
    for j in 0..terms {
        let m = 2 * j + 1;
        sum = sum.add(&Q::new(BigInt::one(), BigInt::from(m) * BigInt::from(3).pow(u32::try_from(m).expect("fits in u32"))));
    }
    let low = Q::int(2).mul(&sum);
    let m = 2 * terms + 1;
    let high = low.add(&Q::new(
        BigInt::from(9),
        BigInt::from(4) * BigInt::from(m) * BigInt::from(3).pow(u32::try_from(m).expect("fits in u32")),
    ));
    let (a, b) = (Q::new(BigInt::from(693), BigInt::from(1000)), Q::new(BigInt::from(694), BigInt::from(1000)));
    assert!(a.lt(&low) && low.lt(&high) && high.lt(&b));
    let mut rows = Vec::new();
    for j in 4..17u64 {
        let x = 1u64 << j;
        let scale = Q::int(11 * j);
        let (lower_clock, upper_clock) = (scale.mul(&low), scale.mul(&high));
        let floor = &lower_clock.n / &lower_clock.d;
        let floor_clock = floor.to_u64().expect("fits in u64");
        let (f, f1) = (Q::int(floor_clock), Q::int(floor_clock + 1));
        assert!(f.lt(&lower_clock) && lower_clock.lt(&upper_clock) && upper_clock.lt(&f1));
        let ceil_clock = floor_clock + 1;
        let raw_good = (1..=x).filter(|n| raw[n] <= floor_clock).count();
        let shortcut_good = (1..=x).filter(|n| shortcut[n] <= ceil_clock).count();
        assert!(raw_good <= shortcut_good);
        for n in 1..=x {
            if raw[&n] <= floor_clock {
                assert!(shortcut[&n] <= ceil_clock);
            }
        }
        rows.push(Population {
            source_cutoff: x,
            ordinary_clock_floor_11_log_X: floor_clock,
            shortcut_clock_ceil_11_log_X: ceil_clock,
            ordinary_one_hits_within_clock: u64::try_from(raw_good).expect("fits in u64"),
            shortcut_cycle_hits_within_clock: u64::try_from(shortcut_good).expect("fits in u64"),
            source_fraction_of_shortcut_parity_period: Q::new(
                BigInt::from(x),
                BigInt::one() << usize::try_from(ceil_clock).expect("fits in usize"),
            ),
        });
    }
    Prefix {
        ordinary_first_one: raw_scope,
        shortcut_first_cycle_entry: shortcut_scope,
        log_two_enclosure: Enclosure { positive_series_terms: terms, lower: low, upper: high },
        populations: rows,
        scope: "Finite known-cycle populations only. No asymptotic density or error rate is inferred.",
    }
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

/// The `'name' depends on axioms: [..]` or `'name' does not depend on any axioms` lines
/// of the Lean output, as the regex with the multiline flag found them.
fn axiom_roots(text: &str) -> Vec<(String, String)> {
    let mut roots = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        if !line.starts_with('\'') {
            continue;
        }
        let rest = &text[start + 1..];
        let Some(end) = rest.find('\'') else { continue };
        if end == 0 {
            continue;
        }
        let name = &rest[..end];
        let Some(after) = rest[end + 1..].strip_prefix(' ') else { continue };
        if let Some(tail) = after.strip_prefix("depends on axioms:") {
            let tail = tail.trim_start();
            if let Some(list) = tail.strip_prefix('[')
                && let Some(close) = list.find(']')
            {
                roots.push((name.to_string(), list[..close].to_string()));
            }
        } else if after.starts_with("does not depend on any axioms") {
            roots.push((name.to_string(), String::new()));
        }
    }
    roots
}

fn build_lean(root: &Path, out: &Path) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-reflected-coalescence-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| lean_sources(root, out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    (version, builds)
}

fn lean_sources(root: &Path, out: &Path, directory: &Path) -> Vec<Build> {
    let mut builds = Vec::new();
    for source in ["CollatzAffine.lean", SOURCE] {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        assert!(!roots.is_empty());
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        if source == SOURCE {
            assert!(roots.len() == THEOREMS.len());
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReflectedCoalescence.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: elapsed,
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Lean passed: {source} (fresh)");
    }
    builds
}

#[derive(Serialize)]
struct Replay {
    complete_periods: Periods,
    initial_intervals: Prefix,
}

#[derive(Serialize)]
struct FiniteScope {
    periods: Ordered<u64>,
    ordinary_prefix: Scope,
    shortcut_prefix: Scope,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    new_kernel_theorems: usize,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 3],
    reused_kernel_input: &'static str,
    written_scope: [&'static str; 3],
    finite_scope: FiniteScope,
    primary_comparison: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    new_kernel_theorems: usize,
    finite_scope: FiniteScope,
    collatz_status: &'static str,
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
    let out = root.join("results/prefix-coalescence");
    fs::create_dir_all(&out).unwrap();
    let prior = ["results/clocked-minimum/verification.json", "results/density-time-truncation/verification.json"];
    let mut prior_counts = Vec::new();
    for name in prior {
        let data: serde_json::Value = serde_json::from_slice(&fs::read(root.join(name)).unwrap()).unwrap();
        let hashes = data["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{name} {path}");
        }
        prior_counts.push((name.to_string(), hashes.len()));
    }
    let (version, builds) = build_lean(&root, &out);
    let replay = Replay { complete_periods: period_checks(), initial_intervals: prefix_checks() };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = [SOURCE, "CollatzAffine.lean", SELF_PATH, "docs/PREFIX-COALESCENCE-AUDIT.md",
        "docs/CLOCKED-MINIMUM.md", "docs/DENSITY-TIME-TRUNCATION.md", "lean/DensityTimeTruncation.lean"]
        .map(String::from)
        .to_vec();
    files.extend(prior.map(String::from));
    files.push("results/prefix-coalescence/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let finite_scope = || FiniteScope {
        periods: replay.complete_periods.counts.clone(),
        ordinary_prefix: replay.initial_intervals.ordinary_first_one.clone(),
        shortcut_prefix: replay.initial_intervals.shortcut_first_cycle_entry.clone(),
    };
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        new_kernel_theorems: THEOREMS.len(),
        prior_hashes_validated: Ordered(prior_counts),
        kernel_scope: [
            "All-depth endpoint and odd-count reflection between the plus and minus shortcut maps.",
            "Exact equivalence of reflected adjacent weighted coalescence residues.",
            "The minus map has the cycle 5,7,10 and its start 5 never reaches 1; the plus start 5 reaches 1.",
        ],
        reused_kernel_input: "The separately checked ordinary twelve-step bound of 38 predecessors and its all-depth extension.",
        written_scope: [
            "The full-period shortcut-cycle proportion tends to zero; at depth 6q it is bounded by 390*(19/32)^q.",
            "Under the prior written density and clock inputs, the initial-interval proportion at ceil(11 log X) tends instead to p_1.",
            "Whole-period coalescence counts alone do not select the component of one or control that initial interval.",
        ],
        finite_scope: finite_scope(),
        primary_comparison: "https://oeis.org/A398792",
        not_proved: [
            "That p_1 equals one, absence of divergence, absence of nontrivial plus-map cycles, or full Collatz.",
            "An asymptotic upper bound on the actual logarithmic-clock initial-interval failures.",
            "That adjacent coalescence proportions tend to one.",
            "Positive predecessor density or any component-density theorem for the minus map.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    print!(
        "{}",
        json_text(&Summary {
            status: record.status,
            new_kernel_theorems: THEOREMS.len(),
            finite_scope: finite_scope(),
            collatz_status: "unresolved",
        })
    );
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
