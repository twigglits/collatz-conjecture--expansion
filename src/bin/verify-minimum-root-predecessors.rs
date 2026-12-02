//! Audit of minimum-root ancestry: the Lean builds of the twenty-three files behind it (the
//! prior spine files plus `lean/MinimumRootPredecessors.lean`, whose twenty-one theorem roots
//! must depend on no axiom beyond the three standard ones), and exact finite replays of the
//! all-odd block transport, the finite branch census of suffix-record minima, the power
//! arithmetic behind the kernel proofs, and the three convergence witnesses.
//!
//! No finite prefix is labelled as an unknown global minimum root. It replaced
//! `verify_minimum_root_predecessors.py` and produces the same output.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-root-predecessors.rs";
const PRIOR: &str = "results/minimum-root-spine/verification.json";
const NEW_SOURCE: &str = "lean/MinimumRootPredecessors.lean";
const THEOREMS: [&str; 21] = [
    "minimum_cut",
    "all_odd_prefix_transport",
    "all_odd_global_transport",
    "all_odd_root_predecessor",
    "contracting_parent",
    "contracting_parent_smallest",
    "contracting_parent_divisible_three",
    "root_index_mono",
    "contracting_parent_off_spine",
    "least_coalescing_predecessor",
    "contracting_parent_off_orbit",
    "least_root_predecessor",
    "least_successor_alternative",
    "least_ternary_power_excluded",
    "least_saturated_ternary_block",
    "least_saturated_binary_divisibility",
    "least_successor_strict",
    "least_odd_predecessor_bound",
    "odd_ancestor_height_compare",
    "all_odd_height_barrier",
    "finite_branch_witness",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow2(k: u64) -> BigUint {
    BigUint::one() << k
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).expect("exponent fits"))
}

/// Python's `max(1, p - minus)` for a non-negative `p`.
fn max1(p: &BigUint, minus: u32) -> BigUint {
    if *p > BigUint::from(minus) { p - minus } else { BigUint::one() }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// A counter whose keys keep the order of their first use, like `dict(Counter())`.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, key: &'static str, n: u64) {
        match self.0.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => *v = v.checked_add(n).expect("no overflow"),
            None => self.0.push((key, n)),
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

// Orbits of big numbers (the all-odd blocks) and of small ones (everything else).
fn step_big(x: &BigUint) -> BigUint {
    if x.bit(0) { x * 3u32 + 1u32 } else { x >> 1usize }
}

fn step(x: u64) -> u64 {
    if x % 2 == 1 { x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") } else { x / 2 }
}

fn path_big(n: &BigUint, clock: u64) -> Vec<BigUint> {
    let mut values = vec![n.clone()];
    for _ in 0..clock {
        let next = step_big(values.last().unwrap());
        values.push(next);
    }
    values
}

fn path(n: u64, clock: u64, stop_at_one: bool) -> Vec<u64> {
    let mut values = vec![n];
    for _ in 0..clock {
        if stop_at_one && *values.last().unwrap() == 1 {
            break;
        }
        values.push(step(*values.last().unwrap()));
    }
    values
}

fn paired_path_big(n: &BigUint, clock: u64) -> Vec<BigUint> {
    let clock = usize::try_from(clock).unwrap();
    let mut values = vec![n.clone()];
    while values.len() <= clock {
        let x = values.last().unwrap().clone();
        if x.bit(0) {
            values.push(&x * 3u32 + 1u32);
            if values.len() <= clock {
                values.push((&x * 3u32 + 1u32) >> 1usize);
            }
        } else {
            values.push(x >> 1usize);
        }
    }
    values
}

fn paired_path(n: u64, clock: u64) -> Vec<u64> {
    let clock = usize::try_from(clock).unwrap();
    let mut values = vec![n];
    while values.len() <= clock {
        let x = *values.last().unwrap();
        if x % 2 == 1 {
            let y = x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow");
            values.push(y);
            if values.len() <= clock {
                values.push(y / 2);
            }
        } else {
            values.push(x / 2);
        }
    }
    values
}

#[derive(Serialize)]
struct OddRow {
    odd_steps: u64,
    quotient: u64,
    source_bits: u64,
    target_bits: u64,
    prefix_minimum_through_block_equals_source: bool,
    target_prefix_minimum_64_bits: u64,
}

#[derive(Serialize)]
struct OddRange {
    odd_steps: [u64; 2],
    quotients: [u64; 2],
    positive_sources_only: bool,
}

#[derive(Serialize)]
struct Odd {
    complete_parameter_range: OddRange,
    extra_odd_steps: [u64; 5],
    extra_quotients: [u64; 4],
    suffix_clocks: [u64; 8],
    rows: Vec<OddRow>,
    scope: &'static str,
}

fn odd_block_checks(counts: &mut Counts) -> Odd {
    let mut rows = Vec::new();
    let clocks = [0u64, 1, 2, 4, 8, 16, 32, 64];
    let mut cases: Vec<(u64, u64)> = Vec::new();
    for k in 0..33u64 {
        for q in 1..129u64 {
            if k > 0 || q > 1 {
                cases.push((k, q));
            }
        }
    }
    for k in [64u64, 128, 256, 512, 1024] {
        for q in [1u64, 2, 3, 17] {
            cases.push((k, q));
        }
    }
    for (k, q) in cases {
        let a = pow2(k) * q - 1u32;
        let b = pow(3, k) * q - 1u32;
        let values = path_big(&a, 2 * k + 64);
        let target = path_big(&b, 64);
        let paired = paired_path_big(&a, 2 * k);
        let kk = usize::try_from(k).unwrap();
        assert!(values[..2 * kk + 1] == paired[..]);
        assert!(values[2 * kk] == b);
        assert!(values[2 * kk..] == target[..]);
        assert!(*values[..2 * kk + 1].iter().min().unwrap() == a);
        assert!((0..kk).all(|j| values[2 * j].bit(0)));
        counts.add("all_odd_source_pairs", 1);
        counts.add("source_path_ordinary_steps", u64::try_from(values.len() - 1).unwrap());
        counts.add("target_path_ordinary_steps", 64);
        counts.add("independent_initial_shortcut_pairs", k);
        counts.add("all_odd_affine_endpoint_checks", 1);
        for t in clocks {
            let t = usize::try_from(t).unwrap();
            let left = values[..2 * kk + t + 1].iter().min().unwrap().clone();
            let right_min = target[..t + 1].iter().min().unwrap().clone();
            assert!(left == a.clone().min(right_min.clone()));
            counts.add("finite_all_odd_transport_checks", 1);
            if right_min == b {
                assert!(left == a);
                counts.add("finite_root_ancestor_implications", 1);
            }
        }
        if [(1, 2), (4, 2), (16, 17), (32, 128), (1024, 2)].contains(&(k, q)) {
            rows.push(OddRow {
                odd_steps: k,
                quotient: q,
                source_bits: a.bits(),
                target_bits: b.bits(),
                prefix_minimum_through_block_equals_source: true,
                target_prefix_minimum_64_bits: target.iter().min().unwrap().bits(),
            });
        }
    }
    Odd {
        complete_parameter_range: OddRange { odd_steps: [0, 32], quotients: [1, 128], positive_sources_only: true },
        extra_odd_steps: [64, 128, 256, 512, 1024],
        extra_quotients: [1, 2, 3, 17],
        suffix_clocks: clocks,
        rows,
        scope: "Exact finite-prefix transport and conditional finite no-descent ancestry; not global-root assignments or an interval convergence claim.",
    }
}

fn suffix_records(values: &[u64]) -> Vec<(usize, u64)> {
    let mut records = Vec::new();
    let mut current = values.last().unwrap().checked_add(1).expect("no overflow");
    for i in (0..values.len()).rev() {
        if values[i] < current {
            records.push((i, values[i]));
            current = values[i];
        }
    }
    records.reverse();
    records
}

fn selected_records(values: &[u64]) -> Vec<(usize, u64)> {
    let mut records = Vec::new();
    let mut cursor = 0;
    while cursor < values.len() {
        let mut i = cursor;
        for j in cursor..values.len() {
            if values[j] < values[i] {
                i = j;
            }
        }
        records.push((i, values[i]));
        cursor = i + 1;
    }
    records
}

#[derive(Serialize)]
struct BranchRow {
    source: u64,
    terminal_clock: usize,
    earlier_suffix_minimum: u64,
    next_suffix_minimum: u64,
    new_parent: u64,
    earlier_clock: usize,
    next_clock: usize,
}

#[derive(Serialize)]
struct Branches {
    complete_source_interval: [u64; 2],
    maximum_ordinary_clock: u64,
    clocks: [usize; 6],
    rows: Vec<BranchRow>,
    scope: &'static str,
}

fn branch_checks(counts: &mut Counts) -> Branches {
    let mut rows = Vec::new();
    let mut distinct = BTreeSet::new();
    let clocks = [4usize, 8, 16, 32, 64, 128];
    for n in 1..=8192u64 {
        let values = path(n, 128, true);
        assert!(values.iter().collect::<BTreeSet<_>>().len() == values.len());
        assert!(paired_path(n, u64::try_from(values.len() - 1).unwrap()) == values);
        counts.add("branch_source_paths", 1);
        counts.add("branch_ordinary_steps", u64::try_from(values.len() - 1).unwrap());
        counts.add("independent_branch_path_comparisons", 1);
        for clock in clocks {
            let prefix = &values[..(clock + 1).min(values.len())];
            let records = suffix_records(prefix);
            assert!(records == selected_records(prefix));
            counts.add("independent_suffix_record_comparisons", 1);
            for pair in records.windows(2) {
                let ((i, a), (j, b)) = (pair[0], pair[1]);
                counts.add("finite_successor_edges", 1);
                assert!(a < b && i < j);
                if b % 3 != 2 {
                    continue;
                }
                let q = b / 3;
                let p = 2 * q + 1;
                assert!(2 * b <= 3 * a + 1);
                assert!(p <= a);
                assert!((p % 3 == 0) == (b % 9 == 5));
                assert!(path(p, 2, false) == [p, 2 * b, b]);
                let mut witness = vec![p, 2 * b];
                witness.extend_from_slice(&prefix[j..]);
                assert!(*witness.iter().min().unwrap() == p);
                assert!(*witness[1..].iter().min().unwrap() == b);
                counts.add("finite_contracting_parent_checks", 1);
                if p < a {
                    assert!(!prefix.contains(&p));
                    assert!(j - i > 2);
                    counts.add("finite_off_path_parent_checks", 1);
                    counts.add(
                        if p % 3 == 0 { "off_path_parent_divisible_by_three" } else { "off_path_parent_unit_modulo_three" },
                        1,
                    );
                    distinct.insert((a, b, p));
                    if rows.len() < 12 {
                        rows.push(BranchRow {
                            source: n,
                            terminal_clock: prefix.len() - 1,
                            earlier_suffix_minimum: a,
                            next_suffix_minimum: b,
                            new_parent: p,
                            earlier_clock: i,
                            next_clock: j,
                        });
                    }
                }
            }
        }
    }
    counts.add("distinct_finite_off_path_parent_triples", u64::try_from(distinct.len()).unwrap());
    Branches {
        complete_source_interval: [1, 8192],
        maximum_ordinary_clock: 128,
        clocks,
        rows,
        scope: "Simple finite prefixes stopped at one or the stated horizon. Their increasing suffix-record minima are finite-horizon analogues, not unknown global root sequences.",
    }
}

#[derive(Serialize)]
struct Arithmetic {
    indices: [u64; 2],
    quotients: [u64; 2],
    height_barrier_depths: [u64; 2],
    height_barrier_quotients: &'static str,
    scope: &'static str,
}

fn arithmetic_checks(counts: &mut Counts) -> Arithmetic {
    for k in 0..129u64 {
        for q in 1..129u64 {
            let p = pow2(k) * q - 1u32;
            let b = pow(3, k) * q - 1u32;
            let mut sources = vec![max1(&p, 1), max1(&p, 0), &p + 1u32];
            sources.sort();
            sources.dedup();
            for a in sources {
                let low = &a + 1u32 <= pow2(k) * q;
                let high = pow2(k) * (&b + 1u32) <= pow(3, k) * (&a + 1u32);
                if low && high {
                    assert!(a == p);
                    assert!(((&a + 1u32) % pow2(k)).is_zero());
                    counts.add("saturation_equality_cases", 1);
                }
                counts.add("saturation_arithmetic_comparisons", 1);
            }
            let p_next = pow2(k + 1) * q - 1u32;
            let b_next = pow(3, k + 1) * q - 1u32;
            for a in [max1(&p_next, 1), p_next.clone(), &p_next + 1u32] {
                assert!(!(&a + 1u32 <= pow2(k + 1) * q && pow2(k) * (&b_next + 1u32) <= pow(3, k) * (&a + 1u32)));
                counts.add("excluded_next_power_arithmetic_comparisons", 1);
            }
        }
    }
    for d in 0..129u64 {
        for j in 0..129u64 {
            let threshold = pow(3, d.saturating_sub(j));
            let mut quotients = vec![max1(&threshold, 1), threshold.clone(), &threshold + 1u32];
            quotients.sort();
            quotients.dedup();
            for q in quotients {
                if pow(3, d) <= pow(3, j) * &q {
                    assert!(pow2(d) <= pow2(j) * &q);
                    assert!(pow2(d) - 1u32 <= pow2(j) * &q - 1u32);
                }
                counts.add("ancestor_height_barrier_comparisons", 1);
            }
        }
    }
    Arithmetic {
        indices: [0, 128],
        quotients: [1, 128],
        height_barrier_depths: [0, 128],
        height_barrier_quotients: "The exact threshold and its positive neighbours",
        scope: "Exact integer compatibility checks for the two inequalities used by the kernel proof. No numerical least counterexample is assumed or exhibited.",
    }
}

#[derive(Serialize)]
struct Witness {
    source: u64,
    first_arrival_at_one: u64,
}

#[derive(Serialize)]
struct Example {
    finite_source: u64,
    terminal_clock: u64,
    first_suffix_minimum: u64,
    next_suffix_minimum: u64,
    parent_absent_from_prefix: u64,
    parent_path: [u64; 3],
    convergence_witnesses: Vec<Witness>,
    scope: &'static str,
}

fn witness_checks(counts: &mut Counts) -> Example {
    let values = path(27, 111, false);
    assert!(values[26] == 155 && values[44] == 167);
    assert!(*values[26..65].iter().min().unwrap() == 155);
    assert!(*values[27..65].iter().min().unwrap() == 167);
    assert!(!values[..65].contains(&111));
    assert!(path(111, 2, false) == [111, 334, 167]);
    let records = suffix_records(&values[..65]);
    assert!(records.contains(&(26, 155)));
    assert!(records.contains(&(44, 167)));
    let mut witnesses = Vec::new();
    for (n, clock) in [(155u64, 85u64), (167, 67), (111, 69)] {
        let direct = path(n, clock, false);
        let paired = paired_path(n, clock);
        assert!(direct == paired && *direct.last().unwrap() == 1 && !direct[..direct.len() - 1].contains(&1));
        counts.add("kernel_convergence_witnesses_replayed", 1);
        counts.add("kernel_witness_ordinary_steps", clock);
        witnesses.push(Witness { source: n, first_arrival_at_one: clock });
    }
    Example {
        finite_source: 27,
        terminal_clock: 64,
        first_suffix_minimum: 155,
        next_suffix_minimum: 167,
        parent_absent_from_prefix: 111,
        parent_path: [111, 334, 167],
        convergence_witnesses: witnesses,
        scope: "The kernel proves the finite prefix data, absence of 111 through clock64, and all three arrivals at one. Python additionally checks first-arrival minimality.",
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

/// The names in lines of the form `theorem name`, like `re.findall(r"^theorem (\w+)", .., re.M)`.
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
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        if source == NEW_SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            assert!(names == THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect());
            assert!(roots.len() == THEOREMS.len());
            let source_text = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect());
            assert!(text.contains("'MinimumRootPredecessors.finite_branch_witness' does not depend on any axioms"));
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
    all_odd_transport: Odd,
    finite_branches: Branches,
    power_arithmetic: Arithmetic,
    kernel_example: Example,
}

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

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: &'static str,
    written_scope: [&'static str; 2],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 2],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).unwrap(), now.subsec_micros());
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
        suffix.push(alphabet[usize::try_from(seed >> 64).unwrap() % alphabet.len()]);
    }
    let directory = env::temp_dir().join(format!("collatz-root-predecessors-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-root-predecessors");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    let mut sources: Vec<String> =
        prior["builds"].as_array().unwrap().iter().map(|b| b["source"].as_str().unwrap().to_string()).collect();
    sources.push(NEW_SOURCE.to_string());
    assert!(sources.len() == 23 && sources[sources.len() - 2] == "lean/MinimumRootSpine.lean");
    let authenticated = hashes.len();
    println!("Authenticated prior manifest: {authenticated} hashes");
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let odd = odd_block_checks(&mut counts);
    println!("All-odd finite transport and ancestry checks passed.");
    let branches = branch_checks(&mut counts);
    println!("Complete finite branch census and independent record selection passed.");
    let arithmetic = arithmetic_checks(&mut counts);
    let witness = witness_checks(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        all_odd_transport: odd,
        finite_branches: branches,
        power_arithmetic: arithmetic,
        kernel_example: witness,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files = sources.clone();
    files.push(SELF_PATH.to_string());
    files.extend(["docs/MINIMUM-ROOT-PREDECESSORS.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-root-predecessors/{n}")));
    let mut digests: Vec<(String, String)> = Vec::new();
    for f in &files {
        let d = digest(&root.join(f));
        match digests.iter_mut().find(|(k, _)| k == f) {
            Some(entry) => entry.1 = d,
            None => digests.push((f.clone(), d)),
        }
    }
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), authenticated)]),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Global prefix/suffix minimum splitting; all-odd finite and global transport; inverse preservation of minimum roots; the smallest contracting parent, its divisibility by three, and its exclusion from a nonrepeating orbit when it lies below the preceding root; minimality throughout the least-counterexample component; first-successor alternative; exclusion of ternary power k+1 at root index k; depth-k saturation forces a source all-odd block and binary divisibility; an explicit target-height barrier beyond which all-odd ancestors cannot lie below the original source; an axiom-free finite branch example whose three values reach one.",
        written_scope: [
            "Interpretation of the divisibility restriction as a ternary valuation bound.",
            "Assessment of why the new root counts do not close the previous branch-density or cylinder-energy estimates.",
        ],
        external_dependency: "None for the new kernel proofs. The Wirsching preprint and the existing external energy development are reviewed for research direction only; no missing estimate is imported as a premise.",
        finite_scope_limit: "All parameter sweeps and suffix-record censuses use finite horizons. The least-counterexample statements retain that hypothesis in Lean and have no numerical instantiation. Only the three explicit convergent witnesses are global trajectory claims.",
        not_proved: [
            "A contradiction from the necessary ternary restrictions, a useful relative branch-density lower bound, or sublinear masked cylinder energy.",
            "A universal actual cap budget, absence of nontrivial cycles or divergence, or the full Collatz conjecture.",
        ],
        sha256: Ordered(digests),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
