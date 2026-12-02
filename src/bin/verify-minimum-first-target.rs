//! Audit of actual half-source meetings and sharp first-target ancestry: the Lean builds of the
//! 27 files behind it, the exact half-source meeting checks, the first-target family with its
//! complete inverse-word minima, the finite first-hit census and four convergence replays.
//!
//! All finite paths and bounded-word minima are distinguished from global minimum or
//! least-counterexample hypotheses, which are never instantiated. It reproduces the output of
//! the Python script `verify_minimum_first_target.py`.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-first-target.rs";
const PRIOR: &str = "results/minimum-mixed-ancestry/verification.json";
const NEW_SOURCE: &str = "lean/MinimumFirstTarget.lean";
const THEOREMS: &[&str] = &[
    "even_step",
    "half_source_meeting",
    "least_half_source_bound",
    "near_source_exit_constraint",
    "least_initial_exit_constraint",
    "family_congruence",
    "family_path",
    "family_one_even",
    "family_target_residue",
    "family_source_residue",
    "family_pair_endpoint",
    "family_first_pair_residue",
    "family_pair_avoids_target",
    "family_odd_clock_avoids_target",
    "family_bridge",
    "family_first_target",
    "family_odd_depth",
    "inverse_five_source_lower",
    "family_one_even_source_lower",
    "family_all_odd_source_lower",
    "family_height_factor",
    "family_source_growth",
    "finite_first_target_witness",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn pow2(k: u64) -> BigUint {
    BigUint::one() << k
}

fn is_odd(x: &BigUint) -> bool {
    x.bit(0)
}

fn mod_u(x: &BigUint, m: u64) -> u64 {
    u64::try_from(x % m).expect("residue fits")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// An exact integer written as a JSON number.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// A map whose entries keep the order they were inserted in, like a Python dict.
struct Ordered<K, V>(Vec<(K, V)>);

impl<K: Serialize, V: Serialize> Serialize for Ordered<K, V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

/// Python's `Counter` as `dict(counts)` shows it: keys in the order of their first increment.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, name: &'static str, amount: u64) {
        match self.0.iter_mut().find(|(k, _)| *k == name) {
            Some((_, v)) => *v = v.checked_add(amount).expect("no overflow"),
            None => self.0.push((name, amount)),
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

fn direct_path(n: &BigUint, clock: u64) -> Vec<BigUint> {
    let mut values = vec![n.clone()];
    for _ in 0..clock {
        let x = values.last().unwrap();
        let next = if is_odd(x) { x * 3u32 + 1u32 } else { x >> 1usize };
        values.push(next);
    }
    values
}

fn paired_path(n: &BigUint, clock: u64) -> Vec<BigUint> {
    let clock = usize::try_from(clock).expect("clock fits");
    let mut values = vec![n.clone()];
    while values.len() <= clock {
        let x = values.last().unwrap().clone();
        if is_odd(&x) {
            let y = &x * 3u32 + 1u32;
            values.push(y.clone());
            if values.len() <= clock {
                values.push(y >> 1usize);
            }
        } else {
            values.push(x >> 1usize);
        }
    }
    values
}

/// The all-odd (pure) inverse words and every word with at most one doubling.
fn inverse_candidates(b: &BigUint) -> (Vec<BigUint>, Vec<BigUint>) {
    let mut pure = vec![b.clone()];
    while mod_u(pure.last().unwrap(), 3) == 2 {
        let next = (pure.last().unwrap() * 2u32 - 1u32) / 3u32;
        pure.push(next);
    }
    let mut candidates = pure.clone();
    for anchor in &pure {
        let mut x = anchor * 2u32;
        candidates.push(x.clone());
        while mod_u(&x, 3) == 2 {
            x = (&x * 2u32 - 1u32) / 3u32;
            candidates.push(x.clone());
        }
    }
    (pure, candidates)
}

#[derive(Serialize)]
struct Rectangle {
    k: [u64; 2],
    q: [u64; 2],
}

#[derive(Serialize)]
struct MeetingRow {
    k: u64,
    q: u64,
    small_source_bits: u64,
    large_source_bits: u64,
    small_clock: u64,
    large_clock: u64,
    large_prefix_minimum_equals_source: bool,
}

#[derive(Serialize)]
struct Meetings {
    complete_parameter_rectangle: Rectangle,
    filter: &'static str,
    rows: Vec<MeetingRow>,
    scope: &'static str,
}

fn meeting_checks(counts: &mut Counts) -> Meetings {
    let mut rows = Vec::new();
    for k in 0..=64u64 {
        for q in 1..=256u64 {
            let power = pow(3, k) * q;
            if mod_u(&power, 4) != 3 {
                continue;
            }
            let v = (&power - 3u32) / 4u32;
            let p = pow2(k) * q - 1u32;
            let n = pow2(k + 1) * q - 1u32;
            let small = direct_path(&p, 2 * k + 3);
            let large = direct_path(&n, 2 * k + 4);
            assert!(small == paired_path(&p, 2 * k + 3));
            assert!(large == paired_path(&n, 2 * k + 4));
            let end = &v * 3u32 + 2u32;
            assert!(*small.last().unwrap() == end && *large.last().unwrap() == end);
            assert!(!p.is_zero() && p < n && n == &p * 2u32 + 1u32);
            counts.add("half_source_pairs", 1);
            counts.add("meeting_ordinary_steps", 4 * k + 7);
            counts.add("independent_meeting_path_comparisons", 2);
            if k > 0 {
                // Integer compatibility only: the least-component hypothesis
                // would require floor<=p; a near return requires n<=2*floor.
                let floors: BTreeSet<BigUint> = [big(1), p.clone(), &p + 1u32, n.clone()].into();
                for floor in floors {
                    assert!(!(floor <= p && n <= &floor * 2u32));
                    counts.add("near_floor_arithmetic_checks", 1);
                }
            }
            if [(0, 3), (1, 1), (1, 9), (2, 3), (8, 3), (64, 255)].contains(&(k, q)) {
                rows.push(MeetingRow {
                    k,
                    q,
                    small_source_bits: p.bits(),
                    large_source_bits: n.bits(),
                    small_clock: 2 * k + 3,
                    large_clock: 2 * k + 4,
                    large_prefix_minimum_equals_source: large.iter().min().unwrap() == &n,
                });
            }
        }
    }
    Meetings {
        complete_parameter_rectangle: Rectangle { k: [0, 64], q: [1, 256] },
        filter: "3^k*q=3 mod4",
        rows,
        scope: "Exact finite coalescence. Some paths descend; neither prefix nor global self-minimality is presumed. Floor tests are integer compatibility checks, not least-counterexample instantiations.",
    }
}

#[derive(Serialize)]
struct FamilyRow {
    h: u64,
    first_odd_block: u64,
    source_bits: u64,
    target_bits: u64,
    first_ordinary_hit: u64,
    one_even_minimum_equals_original_source: bool,
    height_ratio_at_least: u64,
}

#[derive(Serialize)]
struct Family {
    complete_family_index_interval: [u64; 2],
    rows: Vec<FamilyRow>,
    scope: &'static str,
}

fn first_family_checks(counts: &mut Counts) -> Family {
    let mut rows = Vec::new();
    for h in 0..=256u64 {
        let k = 6 * h + 3;
        let n = big(5) * pow2(k) - 1u32;
        let v = (big(5) * pow(3, k) + 1u32) / 4u32;
        let b = &v * 3u32 - 1u32;
        let clock = 2 * k + 3;
        let values = direct_path(&n, clock);
        assert!(values == paired_path(&n, clock));
        assert!(*values.last().unwrap() == b && mod_u(&b, 27) == 20);
        assert!(values[..values.len() - 1].iter().all(|x| mod_u(x, 27) != 20));
        assert!(values.iter().min().unwrap() == &n);
        let mut quick = n.clone();
        let mut parities = Vec::new();
        for _ in 0..k + 2 {
            parities.push(u8::from(is_odd(&quick)));
            quick = if is_odd(&quick) { (&quick * 3u32 + 1u32) >> 1usize } else { quick >> 1usize };
        }
        let mut expected = vec![1u8; usize::try_from(k).expect("k fits")];
        expected.extend([0, 1]);
        assert!(parities == expected && quick == b);
        let (pure, candidates) = inverse_candidates(&b);
        assert!(pure.len() == 2 && u64::try_from(candidates.len()).unwrap() == k + 4);
        assert!(candidates.iter().min().unwrap() == &n);
        assert!(candidates.iter().filter(|x| **x == n).count() == 1);
        assert!(*pure.iter().min().unwrap() > n);
        assert!(big(h + 1) * (&n + 1u32) <= &b + 1u32 && big(h) < n && mod_u(&n, 3) == 0);
        counts.add("first_target_family_prefixes", 1);
        counts.add("family_ordinary_steps", clock);
        counts.add("family_shortcut_steps", k + 2);
        counts.add("family_inverse_candidates", u64::try_from(candidates.len()).unwrap());
        counts.add("family_prefix_residue_checks", clock + 1);
        if [0, 1, 2, 3, 8, 16, 64, 128, 256].contains(&h) {
            rows.push(FamilyRow {
                h,
                first_odd_block: k,
                source_bits: n.bits(),
                target_bits: b.bits(),
                first_ordinary_hit: clock,
                one_even_minimum_equals_original_source: true,
                height_ratio_at_least: h + 1,
            });
        }
    }
    Family {
        complete_family_index_interval: [0, 256],
        rows,
        scope: "First-hit times and complete inverse-word optimization with at most one even input. No convergence claim for the whole parameter family.",
    }
}

#[derive(Serialize, Clone)]
struct Outcomes {
    below_source: u64,
    equal_source: u64,
    above_source: u64,
    reached_one_before_target: u64,
    unfinished_at_cutoff: u64,
}

#[derive(Serialize)]
struct CensusRow {
    source: u64,
    first_target: Big,
    first_clock: u64,
    all_odd_minimum: Big,
    one_even_minimum: Big,
    comparison: &'static str,
}

#[derive(Serialize)]
struct Census {
    complete_source_interval: [u64; 2],
    ordinary_clock_limit: u64,
    outcomes: Outcomes,
    rows: Vec<CensusRow>,
    explicit_profile: &'static str,
    finite_only_equivalence: &'static str,
    scope: &'static str,
}

fn first_hit_census(counts: &mut Counts) -> Census {
    let (cutoff, limit) = (65536u64, 4096u64);
    let mut cache: HashMap<BigUint, (BigUint, BigUint)> = HashMap::new();
    let mut outcomes = Outcomes {
        below_source: 0,
        equal_source: 0,
        above_source: 0,
        reached_one_before_target: 0,
        unfinished_at_cutoff: 0,
    };
    let mut rows = Vec::new();
    for n in 1..=cutoff {
        let mut q = n + 1;
        let mut k = 0u32;
        while q % 2 == 0 {
            k += 1;
            q /= 2;
        }
        let profile = k >= 2
            && 3u64.checked_pow(k).and_then(|p| p.checked_mul(q)).expect("no overflow") % 4 == 3
            && n % 3 != 2
            && n % 9 != 4;
        counts.add("explicit_profile_source_checks", 1);
        let mut values = vec![big(n)];
        loop {
            let x = values.last().unwrap();
            if mod_u(x, 27) == 20 || x.is_one() || u64::try_from(values.len() - 1).unwrap() >= limit {
                break;
            }
            let next = if is_odd(x) { x * 3u32 + 1u32 } else { x >> 1usize };
            values.push(next);
        }
        let clock = u64::try_from(values.len() - 1).unwrap();
        assert!(values == paired_path(&big(n), clock));
        counts.add("first_hit_census_sources", 1);
        counts.add("first_hit_census_ordinary_steps", clock);
        let b = values.last().unwrap().clone();
        let mut relation: Option<&'static str> = None;
        if mod_u(&b, 27) == 20 {
            assert!(values[..values.len() - 1].iter().all(|x| mod_u(x, 27) != 20));
            if !cache.contains_key(&b) {
                let (pure, candidates) = inverse_candidates(&b);
                cache.insert(
                    b.clone(),
                    (pure.iter().min().unwrap().clone(), candidates.iter().min().unwrap().clone()),
                );
                counts.add("census_distinct_targets", 1);
                counts.add("census_inverse_candidates", u64::try_from(candidates.len()).unwrap());
            }
            let (pure, minimum) = cache[&b].clone();
            assert!(minimum < pure);
            let name = if minimum < big(n) {
                outcomes.below_source += 1;
                "below_source"
            } else if minimum == big(n) {
                outcomes.equal_source += 1;
                "equal_source"
            } else {
                outcomes.above_source += 1;
                "above_source"
            };
            relation = Some(name);
            if profile {
                assert!(clock == 2 * u64::from(k) + 3);
                assert!(&b * 4u32 + 1u32 == pow(3, u64::from(k) + 1) * q);
                assert!(minimum == big(n) && pure > big(n) && values.iter().min().unwrap() == &big(n));
                counts.add("explicit_profile_first_paths", 1);
            }
            if [27, 39, 2559].contains(&n) || (name == "above_source" && rows.len() < 8) {
                rows.push(CensusRow {
                    source: n,
                    first_target: Big(b.clone()),
                    first_clock: clock,
                    all_odd_minimum: Big(pure),
                    one_even_minimum: Big(minimum),
                    comparison: name,
                });
            }
        } else if b.is_one() {
            outcomes.reached_one_before_target += 1;
        } else {
            outcomes.unfinished_at_cutoff += 1;
        }
        // The forward implication is proved in the written argument.
        // Its converse is recorded here ONLY over this finite interval.
        assert!((relation == Some("equal_source")) == profile);
        counts.add("finite_profile_equality_comparisons", 1);
    }
    let total = outcomes.below_source
        + outcomes.equal_source
        + outcomes.above_source
        + outcomes.reached_one_before_target
        + outcomes.unfinished_at_cutoff;
    assert!(total == cutoff);
    Census {
        complete_source_interval: [1, cutoff],
        ordinary_clock_limit: limit,
        outcomes,
        rows,
        explicit_profile: "n+1=2^K*q with q odd; K>=2, 3^K*q=3 mod4, n!=2 mod3, n!=4 mod9",
        finite_only_equivalence: "On this interval, the first-target inverse minimum equals n exactly for the explicit profile. No universal converse is claimed.",
        scope: "Stop at the first target, first one, or cutoff. First-target paths are not assumed to converge, and unfinished paths are retained. These are finite source statistics, not orbit-frequency or density statements.",
    }
}

#[derive(Serialize)]
struct ConvergenceRow {
    source: u64,
    first_arrival_at_one: u64,
}

#[derive(Serialize)]
struct Convergence {
    rows: Vec<ConvergenceRow>,
    scope: &'static str,
}

fn convergence_checks(counts: &mut Counts) -> Convergence {
    let mut rows = Vec::new();
    for (n, t) in [(39u64, 34u64), (101, 25), (2559, 115), (73811, 94)] {
        let values = direct_path(&big(n), t);
        assert!(values == paired_path(&big(n), t) && values.last().unwrap().is_one());
        assert!(!values[..values.len() - 1].iter().any(|x| x.is_one()));
        counts.add("kernel_convergence_witnesses_replayed", 1);
        counts.add("kernel_witness_ordinary_steps", t);
        rows.push(ConvergenceRow { source: n, first_arrival_at_one: t });
    }
    Convergence {
        rows,
        scope: "Kernel arrival witnesses; first-arrival minimality separately checked in Python.",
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

/// The names in `^theorem (\w+)` matches of the source text.
fn theorem_names(text: &str) -> BTreeSet<String> {
    text.split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect()
}

fn build_lean(root: &Path, out: &Path, directory: &Path, sources: &[String]) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source.as_str()].map(String::from).to_vec();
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
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        if source == NEW_SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let written = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&written) == THEOREMS.iter().map(|t| t.to_string()).collect());
            assert!(text.contains("'MinimumFirstTarget.finite_first_target_witness' does not depend on any axioms"));
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.clone(),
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
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    half_source_meetings: Meetings,
    first_target_family: Family,
    finite_first_hit_census: Census,
    kernel_witnesses: Convergence,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<&'static str, usize>,
    finite_replay_counts: Counts,
    first_hit_outcomes: Outcomes,
    kernel_scope: &'static str,
    written_scope: [&'static str; 3],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 2],
    sha256: Ordered<String, String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
    first_hit_outcomes: Outcomes,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = i64::try_from(now.as_secs()).expect("time fits");
    let micros = now.subsec_micros();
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

/// A fresh private directory named like `tempfile.TemporaryDirectory(prefix=...)` makes one.
fn temp_directory() -> PathBuf {
    let alphabet: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789_".chars().collect();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut seed = nanos ^ (u128::from(std::process::id()) << 64);
    let mut suffix = String::new();
    for _ in 0..8 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let index = usize::try_from((seed >> 64) % alphabet.len() as u128).unwrap();
        suffix.push(alphabet[index]);
    }
    let directory = env::temp_dir().join(format!("collatz-first-target-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-first-target");
    fs::create_dir_all(&out).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(record["status"] == "passed");
    let hashes = record["sha256"].as_object().unwrap();
    for (name, expected) in hashes {
        assert!(digest(&root.join(name)) == expected.as_str().unwrap(), "{name}");
    }
    let mut sources: Vec<String> =
        record["builds"].as_array().unwrap().iter().map(|b| b["source"].as_str().unwrap().to_string()).collect();
    sources.push(NEW_SOURCE.to_string());
    assert!(sources.len() == 27);
    println!("Authenticated prior hashes: {}", hashes.len());
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let meetings = meeting_checks(&mut counts);
    println!("Half-source meeting checks passed.");
    let family = first_family_checks(&mut counts);
    println!("First-target family and inverse minima passed.");
    let census = first_hit_census(&mut counts);
    println!("Complete finite first-hit census passed.");
    let convergence = convergence_checks(&mut counts);
    let outcomes = census.outcomes.clone();
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        half_source_meetings: meetings,
        first_target_family: family,
        finite_first_hit_census: census,
        kernel_witnesses: convergence,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, "docs/MINIMUM-FIRST-TARGET.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-first-target/{n}")));
    let verification = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(vec![(PRIOR, hashes.len())]),
        finite_replay_counts: counts.clone(),
        first_hit_outcomes: outcomes.clone(),
        kernel_scope: "Exact half-source coalescence and exclusion of a two-halving exit at qualifying least-component values at most twice the least source. An infinite family has exact first ordinary visits to 20 modulo 27 with unbounded relative height, while every all-odd and one-even affine predecessor is at least the original source and one is equal. Finite examples and four convergence arrivals are axiom-free kernel computations.",
        written_scope: [
            "Assembly of the complete zero/one-even word minima from the parameterized kernel inequalities.",
            "For n+1=2^K*q with q odd, K>=2, 3^K*q=3 mod4, n!=2 mod3 and n!=4 mod9, the first target is (3^(K+1)*q-1)/4 at ordinary clock 2K+3 and its minimum zero/one-even predecessor is n. Existing least-counterexample restrictions imply this profile; the general assembly is written, not a new kernel root.",
            "Comparison with sufficient-set occurrence and near-return research; no universal occurrence-height claim.",
        ],
        external_dependency: "None for the new proofs. Monks et al. and a public near-return note are compared for scope; no external analytic theorem or finite convergence bound is assumed.",
        finite_scope_limit: "First-hit and meeting censuses contain finite paths and bounded-word minima only. No unknown global minimum or least counterexample is numerically instantiated. The four displayed kernel arrivals are separate convergence witnesses.",
        not_proved: [
            "An encountered predecessor below every hypothetical least counterexample; repeated occurrence with a useful relative height or unbounded inverse complexity.",
            "A universal cap/residual bound, exclusion of nontrivial cycles or divergence, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&verification)).unwrap();
    let summary = Summary {
        status: "passed",
        kernel_roots: THEOREMS.len(),
        counts,
        first_hit_outcomes: outcomes,
    };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
