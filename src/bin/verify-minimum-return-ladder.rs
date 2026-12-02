//! Audit of exact inverse minima at repeated actual Collatz target visits: fresh Lean builds
//! of the twenty-eight files behind it, a complete forward/inverse census of bounded-word
//! minima, actual prefixes of the return family with exact inverse minima, every finite
//! companion branch, and four convergence witnesses.
//!
//! Finite bounded-word minima, prefix minima and explicit convergence witnesses are distinct;
//! no global minimum is assigned to an unfinished orbit. It reproduces the output of the
//! Python script `verify_minimum_return_ladder.py`.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-return-ladder.rs";
const PRIOR: &str = "results/minimum-first-target/verification.json";
const NEW_SOURCE: &str = "lean/MinimumReturnLadder.lean";
const THEOREMS: [&str; 31] = [
    "backtrack_actual", "companion_even", "companion_odd", "odd_power_residue",
    "odd_budget_gap", "offset_buffer", "companion", "product_lower", "hit_lift",
    "scaled_companion", "inverse_ladder_lower", "product_monotone", "block_monotone",
    "bounded_inverse_lower", "backtrack_append", "five_block", "five_block_inverse",
    "block_coordinates", "block_prefix", "ladder_attained", "hit_clock", "hit_residue",
    "block_residues", "block_hit_positions", "all_hit_positions", "exact_inverse_minimum",
    "source_strict", "required_even_budget", "source_growth",
    "arbitrarily_many_unhelpful_visits", "finite_ladder_witness",
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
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

// Counter keys, in the order they are listed here; the output order is that of first use.
const NAMES: [&str; 25] = [
    "forward_minimum_visits", "forward_ordinary_steps", "forward_shortcut_steps", "forward_sources",
    "census_inverse_states", "census_inverse_odd_edges", "census_inverse_even_edges",
    "independent_forward_inverse_comparisons",
    "family_inverse_states", "family_inverse_odd_edges", "family_inverse_even_edges",
    "family_sources", "family_ordinary_steps", "family_shortcut_steps", "family_prefix_residue_checks",
    "block_endpoints", "target_visits", "ternary_coordinate_checks", "family_inverse_minima",
    "attaining_ordinary_steps", "attaining_shortcut_steps", "companion_inverse_nodes",
    "complete_companion_queries", "kernel_arrival_witnesses", "kernel_arrival_ordinary_steps",
];
const FORWARD_MINIMUM_VISITS: usize = 0;
const FORWARD_ORDINARY_STEPS: usize = 1;
const FORWARD_SHORTCUT_STEPS: usize = 2;
const FORWARD_SOURCES: usize = 3;
const CENSUS: usize = 4;
const COMPARISONS: usize = 7;
const FAMILY: usize = 8;
const FAMILY_SOURCES: usize = 11;
const FAMILY_ORDINARY_STEPS: usize = 12;
const FAMILY_SHORTCUT_STEPS: usize = 13;
const FAMILY_RESIDUE_CHECKS: usize = 14;
const BLOCK_ENDPOINTS: usize = 15;
const TARGET_VISITS: usize = 16;
const TERNARY_CHECKS: usize = 17;
const FAMILY_MINIMA: usize = 18;
const ATTAINING_ORDINARY: usize = 19;
const ATTAINING_SHORTCUT: usize = 20;
const COMPANION_NODES: usize = 21;
const COMPANION_QUERIES: usize = 22;
const ARRIVAL_WITNESSES: usize = 23;
const ARRIVAL_STEPS: usize = 24;

/// A `collections.Counter` whose keys appear in the order they were first used.
#[derive(Clone, Default)]
struct Counts {
    value: [u64; 25],
    seen: [bool; 25],
    order: Vec<usize>,
}

impl Counts {
    fn add(&mut self, key: usize, n: u64) {
        if !self.seen[key] {
            self.seen[key] = true;
            self.order.push(key);
        }
        self.value[key] = self.value[key].checked_add(n).expect("no overflow");
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.order.len()))?;
        for &k in &self.order {
            map.serialize_entry(NAMES[k], &self.value[k])?;
        }
        map.end()
    }
}

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn pow2(k: u64) -> BigUint {
    BigUint::one() << k
}

fn odd(x: &BigUint) -> bool {
    x.bit(0)
}

fn collatz(x: &BigUint) -> BigUint {
    if odd(x) { x * 3u32 + 1u32 } else { x >> 1usize }
}

fn ordinary(n: &BigUint, t: u64) -> Vec<BigUint> {
    let mut out = vec![n.clone()];
    for _ in 0..t {
        let next = collatz(out.last().unwrap());
        out.push(next);
    }
    out
}

fn paired(n: &BigUint, t: u64) -> Vec<BigUint> {
    let t = usize::try_from(t).unwrap();
    let mut out = vec![n.clone()];
    while out.len() <= t {
        let x = out.last().unwrap().clone();
        if odd(&x) {
            let y = &x * 3u32 + 1u32;
            out.push(y.clone());
            if out.len() <= t {
                out.push(y >> 1usize);
            }
        } else {
            out.push(x >> 1usize);
        }
    }
    out
}

/// `minimum(b, r)` of the Python, memoized like `lru_cache`.
struct Inverse {
    first: usize,
    cache: HashMap<(BigUint, u64), BigUint>,
}

impl Inverse {
    fn new(first: usize) -> Self {
        Inverse { first, cache: HashMap::new() }
    }

    fn minimum(&mut self, counts: &mut Counts, b: &BigUint, r: u64) -> BigUint {
        let key = (b.clone(), r);
        if let Some(v) = self.cache.get(&key) {
            return v.clone();
        }
        counts.add(self.first, 1);
        let result = if (b % 3u32).is_zero() {
            // Every predecessor of a positive multiple of 3 is a doubling.
            b.clone()
        } else {
            let mut pure = vec![b.clone()];
            while (pure.last().unwrap() % 3u32) == BigUint::from(2u32) {
                let next = (pure.last().unwrap() * 2u32 - 1u32) / 3u32;
                pure.push(next);
                counts.add(self.first + 1, 1);
            }
            let mut best = pure.last().unwrap().clone();
            if r > 0 {
                for x in &pure {
                    counts.add(self.first + 2, 1);
                    let candidate = self.minimum(counts, &(x * 2u32), r - 1);
                    if candidate < best {
                        best = candidate;
                    }
                }
            }
            best
        };
        self.cache.insert(key, result.clone());
        result
    }
}

#[derive(Serialize)]
struct Census {
    complete_source_and_target_interval: [u64; 2],
    complete_even_budget_interval: [u64; 2],
    strict_improvements_over_previous_budget: Ordered<u64>,
    distinct_inverse_states: usize,
    scope: &'static str,
}

fn forward_inverse_census(counts: &mut Counts) -> Census {
    let cutoff: u64 = 65536;
    let budget: u64 = 4;
    let size = usize::try_from(cutoff).unwrap();
    let mut tables: Vec<Vec<u64>> = (0..=budget).map(|_| (0..=cutoff).collect()).collect();
    for n in 1..=cutoff {
        let mut x = n;
        let mut e: u64 = 0;
        loop {
            if x <= cutoff {
                for r in e..=budget {
                    let cell = &mut tables[usize::try_from(r).unwrap()][usize::try_from(x).unwrap()];
                    *cell = (*cell).min(n);
                    counts.add(FORWARD_MINIMUM_VISITS, 1);
                }
            }
            if x % 2 == 1 {
                let y = x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow");
                assert!(y % 2 == 0);
                x = y / 2;
                counts.add(FORWARD_ORDINARY_STEPS, 2);
            } else {
                if e == budget {
                    break;
                }
                e += 1;
                x /= 2;
                counts.add(FORWARD_ORDINARY_STEPS, 1);
            }
            counts.add(FORWARD_SHORTCUT_STEPS, 1);
        }
        counts.add(FORWARD_SOURCES, 1);
    }
    let mut minimum = Inverse::new(CENSUS);
    let mut strict: Vec<(String, u64)> = (1..=budget).map(|r| (r.to_string(), 0)).collect();
    for b in 1..=size {
        for r in 0..=budget {
            let row = usize::try_from(r).unwrap();
            assert!(minimum.minimum(counts, &big(b as u64), r) == big(tables[row][b]));
            counts.add(COMPARISONS, 1);
            if r > 0 && tables[row][b] < tables[row - 1][b] {
                strict[row - 1].1 += 1;
            }
        }
    }
    Census {
        complete_source_and_target_interval: [1, cutoff],
        complete_even_budget_interval: [0, budget],
        strict_improvements_over_previous_budget: Ordered(strict),
        distinct_inverse_states: minimum.cache.len(),
        scope: "Complete bounded-word minima. Each forward source stops before its fifth even input; no convergence interval or global orbit minimum is inferred.",
    }
}

fn block(big_r: u64, i: u64) -> BigUint {
    pow(9, i) * pow(8, big_r - i) - 5u32
}

fn hit(big_r: u64, i: u64) -> BigUint {
    (block(big_r, i) * 3u32 + 1u32) >> 1usize
}

#[derive(Serialize)]
#[serde(untagged)]
enum Indices {
    Text(&'static str),
    List(Vec<u64>),
}

#[derive(Serialize)]
struct Row {
    #[serde(rename = "R")]
    big_r: u64,
    source_bits: u64,
    ordinary_prefix: u64,
    exact_number_of_target_visits: u64,
    inverse_budgets: &'static str,
    inverse_target_indices: Indices,
}

#[derive(Serialize)]
struct Family {
    #[serde(rename = "complete_small_odd_R_interval")]
    complete_small_odd_r_interval: [u64; 2],
    #[serde(rename = "additional_R")]
    additional_r: [u64; 3],
    rows: Vec<Row>,
    scope: &'static str,
}

/// The parities of `steps` shortcut steps from `start`, and the number reached.
fn parities(start: &BigUint, steps: u64) -> (Vec<u8>, BigUint) {
    let mut x = start.clone();
    let mut out = Vec::new();
    for _ in 0..steps {
        out.push(u8::from(odd(&x)));
        x = if odd(&x) { (&x * 3u32 + 1u32) >> 1usize } else { &x >> 1usize };
    }
    (out, x)
}

fn family_replay(counts: &mut Counts) -> Family {
    let mut minimum = Inverse::new(FAMILY);
    let indices: Vec<u64> = (3..66).step_by(2).chain([129, 257, 1025]).collect();
    let mut rows = Vec::new();
    for &r_big in &indices {
        let n = pow(8, r_big) - 5u32;
        let values = ordinary(&n, 5 * r_big);
        assert!(values == paired(&n, 5 * r_big));
        let last = values.last().unwrap().clone();
        assert!(values.iter().min().unwrap() == &n && last == pow(9, r_big) - 5u32);
        let hits: Vec<usize> = values[..values.len() - 1]
            .iter()
            .enumerate()
            .filter(|(_, x)| *x % 27u32 == BigUint::from(20u32))
            .map(|(t, _)| t)
            .collect();
        let expected: Vec<usize> = (1..r_big).map(|i| usize::try_from(5 * i + 2).unwrap()).collect();
        assert!(hits == expected);
        assert!(&last % 27u32 != BigUint::from(20u32));
        let (word, x) = parities(&n, 3 * r_big);
        let expected_word: Vec<u8> = (0..r_big).flat_map(|_| [1, 1, 0]).collect();
        assert!(word == expected_word && x == last);
        counts.add(FAMILY_SOURCES, 1);
        counts.add(FAMILY_ORDINARY_STEPS, 5 * r_big);
        counts.add(FAMILY_SHORTCUT_STEPS, 3 * r_big);
        counts.add(FAMILY_RESIDUE_CHECKS, 5 * r_big + 1);
        for i in 0..=r_big {
            assert!(values[usize::try_from(5 * i).unwrap()] == block(r_big, i));
            counts.add(BLOCK_ENDPOINTS, 1);
        }
        for i in 1..r_big {
            let b = hit(r_big, i);
            assert!(values[usize::try_from(5 * i + 2).unwrap()] == b);
            assert!(&b + 7u32 == pow(3, 2 * i + 1) * pow2(3 * (r_big - i) - 1));
            let want = if i == 1 { 27u32 } else { 54u32 };
            assert!((&b * 4u32 + 1u32) % 81u32 == BigUint::from(want));
            counts.add(TARGET_VISITS, 1);
            counts.add(TERNARY_CHECKS, 2);
            if r_big > 65 && ![1, 2, 8, r_big / 2, r_big - 1].contains(&i) {
                continue;
            }
            let top = if r_big <= 17 { i } else { i.min(8) };
            for r in 0..=top {
                let p = block(r_big, i - r);
                assert!(minimum.minimum(counts, &b, r) == p);
                let witness = ordinary(&p, 5 * r + 2);
                assert!(witness == paired(&p, 5 * r + 2) && witness.last().unwrap() == &b);
                assert!(witness.iter().min().unwrap() == &p);
                let (pars, x) = parities(&p, 3 * r + 1);
                let mut expected_pars: Vec<u8> = (0..r).flat_map(|_| [1, 1, 0]).collect();
                expected_pars.push(1);
                assert!(x == b && pars == expected_pars);
                assert!(p >= n && (p == n) == (r == i));
                counts.add(FAMILY_MINIMA, 1);
                counts.add(ATTAINING_ORDINARY, 5 * r + 2);
                counts.add(ATTAINING_SHORTCUT, 3 * r + 1);
            }
        }
        if [3, 5, 7, 17, 65, 129, 257, 1025].contains(&r_big) {
            rows.push(Row {
                big_r: r_big,
                source_bits: n.bits(),
                ordinary_prefix: 5 * r_big,
                exact_number_of_target_visits: r_big - 1,
                inverse_budgets: if r_big <= 17 { "all 0..i" } else { "0..min(i,8)" },
                inverse_target_indices: if r_big <= 65 {
                    Indices::Text("all 1..R-1")
                } else {
                    let set: BTreeSet<u64> = [1, 2, 8, r_big / 2, r_big - 1].into();
                    Indices::List(set.into_iter().collect())
                },
            });
        }
        minimum.cache.clear();
    }
    Family {
        complete_small_odd_r_interval: [3, 65],
        additional_r: [129, 257, 1025],
        rows,
        scope: "Actual finite prefixes for every listed source. Full target visitation is checked; larger inverse queries are sampled as explicitly listed. No convergence theorem for the family is assumed.",
    }
}

#[derive(Serialize)]
struct Companions {
    #[serde(rename = "complete_R_values")]
    complete_r_values: Vec<u64>,
    #[serde(rename = "for_each_R")]
    for_each_r: &'static str,
    scope: &'static str,
}

fn companion_replay(counts: &mut Counts) -> Companions {
    let mut queries: u64 = 0;
    for big_r in (3..18).step_by(2) {
        for i in 1..big_r {
            for r in 0..=i {
                let b = hit(big_r, i);
                let mut stack = vec![(b.clone(), big(7), 0_u64, 0_u64)];
                let mut best = b.clone();
                while let Some((x, m, e, o)) = stack.pop() {
                    assert!(e <= r && r <= i && o <= 2 * e + 1);
                    let d = 2 * e + 1 - o;
                    assert!(big(5) <= m && m <= pow2(e) * 7u32);
                    assert!(pow2(d) * (&m - 1u32) <= pow(3, d) * 4u32);
                    assert!(pow(3, o) * (&x + &m) == pow2(e + o) * (&b + 7u32));
                    assert!(pow2(d) * (&x + &m) == pow(3, d) * (block(big_r, i - e) + 5u32));
                    assert!(x >= block(big_r, i - e) && block(big_r, i - e) >= block(big_r, i - r));
                    if x < best {
                        best = x.clone();
                    }
                    counts.add(COMPANION_NODES, 1);
                    if e < r {
                        stack.push((&x * 2u32, &m * 2u32, e + 1, o));
                    }
                    if &x % 3u32 == BigUint::from(2u32) {
                        assert!((&m * 2u32 + 1u32) % 3u32 == BigUint::zero());
                        stack.push(((&x * 2u32 - 1u32) / 3u32, (&m * 2u32 + 1u32) / 3u32, e, o + 1));
                    }
                }
                assert!(best == block(big_r, i - r));
                queries += 1;
            }
        }
    }
    counts.add(COMPANION_QUERIES, queries);
    Companions {
        complete_r_values: (3..18).step_by(2).collect(),
        for_each_r: "all i=1..R-1 and all r=0..i",
        scope: "Every inverse word within each finite budget is traversed, including nonminimal branches. The negative magnitude is arithmetic bookkeeping and is never used as a positive Collatz trajectory.",
    }
}

#[derive(Serialize)]
struct Arrival {
    source: u64,
    first_arrival: u64,
}

#[derive(Serialize)]
struct Arrivals {
    rows: Vec<Arrival>,
    scope: &'static str,
}

fn convergence_replay(counts: &mut Counts) -> Arrivals {
    let mut rows = Vec::new();
    for (n, t) in [(507, 35), (857, 28), (965, 23), (32763, 160)] {
        let xs = ordinary(&big(n), t);
        assert!(xs == paired(&big(n), t) && xs.last().unwrap().is_one());
        assert!(!xs[..xs.len() - 1].iter().any(|x| x.is_one()));
        counts.add(ARRIVAL_WITNESSES, 1);
        counts.add(ARRIVAL_STEPS, t);
        rows.push(Arrival { source: n, first_arrival: t });
    }
    Arrivals {
        rows,
        scope: "Arrival existence is kernel checked; first-arrival minimality is independently checked here.",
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

/// The names in `^theorem (\w+)` matches of a source file.
fn theorem_names(text: &str) -> BTreeSet<String> {
    text.split('\n')
        .filter_map(|line| {
            let name: String = line
                .strip_prefix("theorem ")?
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            (!name.is_empty()).then_some(name)
        })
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
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let theorems = theorem_names(&fs::read_to_string(root.join(source)).unwrap());
            assert!(theorems == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
            assert!(text.contains("'MinimumReturnLadder.finite_ladder_witness' does not depend on any axioms"));
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        builds.push(Build {
            source: source.clone(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap(),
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
    bounded_word_census: Census,
    return_family: Family,
    companion_branches: Companions,
    kernel_arrivals: Arrivals,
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
    written_scope: [&'static str; 3],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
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
    let directory = env::temp_dir().join(format!("collatz-return-ladder-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-return-ladder");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    println!("Authenticated prior hashes: {}", hashes.len());
    let mut sources: Vec<String> = prior["builds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["source"].as_str().unwrap().to_string())
        .collect();
    sources.push(NEW_SOURCE.to_string());
    assert!(sources.len() == 28);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let census = forward_inverse_census(&mut counts);
    println!("Complete bounded-word forward/inverse census passed.");
    let family = family_replay(&mut counts);
    println!("Actual return prefixes and exact inverse minima passed.");
    let companions = companion_replay(&mut counts);
    println!("All finite companion branches passed.");
    let arrivals = convergence_replay(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        bounded_word_census: census,
        return_family: family,
        companion_branches: companions,
        kernel_arrivals: arrivals,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, "docs/MINIMUM-RETURN-LADDER.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-return-ladder/{n}")));
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: "For odd R and i<R, exact bounded-even inverse minima at the actual hit (3*(9^i*8^(R-i)-5)+1)/2 equal 9^(i-r)*8^(R-i+r)-5 for 0<=r<=i. All inverse words are covered by the inductive Backtrack relation and an arithmetic companion invariant. Exact prefix minimum, ordinary visit classification, arbitrary consecutive unhelpful windows at fixed inverse budget, and four axiom-free convergence witnesses are included.",
        written_scope: [
            "Identification of ordinary visits 7,12,...,5R-3 as the numbered target visits for odd R>=3.",
            "Exact ternary valuations v3(hit+7)=2i+1 and v3(4*hit+1)=3 from the displayed formulas.",
            "Comparison with the negative five cycle and external residue-class ancestor work; no external theorem is imported.",
        ],
        external_dependency: "None for the new proofs. Two public research notes were reviewed for scope only; no external computation or theorem was adopted.",
        finite_scope_limit: "The complete target/source census covers budgets 0..4. Family prefixes and sampled larger inverse queries have explicit ranges. No unknown global minimum or hypothetical least counterexample is numerically instantiated.",
        not_proved: [
            "The inverse minimum for budgets r>i, or absence of every smaller ancestor with unbounded inverse complexity.",
            "Universal convergence of this parameterized family, or a single orbit with infinitely many unhelpful visits.",
            "A useful later target for every least counterexample, a universal cap/residual bound, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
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
