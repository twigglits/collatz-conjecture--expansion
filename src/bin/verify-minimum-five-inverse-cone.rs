//! Audits parameter-dependent inverse bounds and the pure-source obstruction: fresh Lean builds of the
//! forty-six files behind it (after authenticating the prior predecessor record; dependencies that
//! authenticate against that record may be reused from `--cache`), the complete finite reference
//! graphs, complete inverse trees with their forward replays, complete half-endpoint trees, complete
//! weighted paths and finite coefficient checks. It reproduces the output of the Python script
//! `verify_minimum_five_inverse_cone.py`.

#[path = "../minimum_five_inverse_cone.rs"]
mod minimum_five_inverse_cone;
#[path = "../minimum_five_predecessor.rs"]
mod minimum_five_predecessor;
#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;
#[path = "../minimum_seventeen_fourth.rs"]
mod minimum_seventeen_fourth;
#[path = "../minimum_seventeen_phase.rs"]
mod minimum_seventeen_phase;
#[path = "../minimum_seventeen_separation.rs"]
mod minimum_seventeen_separation;
#[path = "../minimum_seventeen_transition.rs"]
mod minimum_seventeen_transition;

use minimum_five_inverse_cone::forward_check;
use minimum_five_predecessor::{coordinates, weight};
use minimum_inverse_locality::{digest, inverse_tree, ordinary, paired, save};
use minimum_ladder_block_exit::Counts;
use num_bigint::BigInt;
use num_traits::One;
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::{Serialize, Serializer, ser::SerializeMap, ser::SerializeSeq};
use std::collections::{BTreeSet, HashSet};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fmt, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-five-inverse-cone.rs";
/// The shared modules that stand in the record for the Python scripts that the prior record lists, in that order.
const HELPERS: [&str; 9] = [
    "src/minimum_five_predecessor.rs",
    "src/minimum_inverse_locality.rs",
    "src/minimum_ladder_block_exit.rs",
    "src/minimum_seventeen_transition.rs",
    "src/minimum_seventeen_separation.rs",
    "src/minimum_seventeen_fourth.rs",
    "src/minimum_seventeen_phase.rs",
    "src/minimum_five_transition.rs",
    "src/minimum_five_odd_exit.rs",
];
const OUT_DIR: &str = "results/minimum-five-inverse-cone";
const PRIOR: &str = "results/minimum-five-predecessor/verification.json";
const SOURCE: &str = "lean/MinimumFiveInverseCone.lean";
const NOTE: &str = "docs/MINIMUM-FIVE-INVERSE-CONE.md";
const THEOREMS: [&str; 20] = [
    "two_reference", "five_reference", "reference_odd_bound", "reference_lift",
    "potential_lower", "budget_monotone", "two_lower", "five_lower",
    "five_block", "five_blocks", "five_exact_minimum", "precision_boundary_witness", "backtrack_first",
    "third_inverse_minimum", "half_third_lower", "doubled_growth", "source_gap",
    "pure_half_third_obstruction", "weighted_half_third_obstruction", "half_third_profile",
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

/// Any JSON value, with object keys kept in file order (like `json.loads`).
enum Json {
    Null,
    Bool(bool),
    Num(serde_json::Number),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(items) => items.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn at(&self, key: &str) -> &Json {
        self.get(key).unwrap_or_else(|| panic!("missing key {key}"))
    }
    fn str(&self) -> &str {
        match self {
            Json::Str(s) => s,
            _ => panic!("not a string"),
        }
    }
    fn items(&self) -> &[(String, Json)] {
        match self {
            Json::Obj(items) => items,
            _ => panic!("not an object"),
        }
    }
    fn list(&self) -> &[Json] {
        match self {
            Json::Arr(items) => items,
            _ => panic!("not a list"),
        }
    }
}

impl Serialize for Json {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Json::Null => serializer.serialize_unit(),
            Json::Bool(b) => serializer.serialize_bool(*b),
            Json::Num(n) => n.serialize(serializer),
            Json::Str(s) => serializer.serialize_str(s),
            Json::Arr(items) => {
                let mut seq = serializer.serialize_seq(Some(items.len()))?;
                for item in items {
                    seq.serialize_element(item)?;
                }
                seq.end()
            }
            Json::Obj(items) => {
                let mut map = serializer.serialize_map(Some(items.len()))?;
                for (k, v) in items {
                    map.serialize_entry(k, v)?;
                }
                map.end()
            }
        }
    }
}

struct JsonVisitor;

impl<'de> Visitor<'de> for JsonVisitor {
    type Value = Json;
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("any JSON value")
    }
    fn visit_unit<E>(self) -> Result<Json, E> {
        Ok(Json::Null)
    }
    fn visit_bool<E>(self, b: bool) -> Result<Json, E> {
        Ok(Json::Bool(b))
    }
    fn visit_i64<E>(self, n: i64) -> Result<Json, E> {
        Ok(Json::Num(n.into()))
    }
    fn visit_u64<E>(self, n: u64) -> Result<Json, E> {
        Ok(Json::Num(n.into()))
    }
    fn visit_str<E>(self, s: &str) -> Result<Json, E> {
        Ok(Json::Str(s.to_string()))
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Json, A::Error> {
        let mut items = Vec::new();
        while let Some(item) = seq.next_element()? {
            items.push(item);
        }
        Ok(Json::Arr(items))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Json, A::Error> {
        let mut items: Vec<(String, Json)> = Vec::new();
        while let Some(key) = map.next_key::<String>()? {
            // With arbitrary precision a number arrives as a one-entry map holding its text.
            if key == "$serde_json::private::Number" {
                let text: String = map.next_value()?;
                return text.parse::<serde_json::Number>().map(Json::Num).map_err(de::Error::custom);
            }
            let value: Json = map.next_value()?;
            match items.iter_mut().find(|(k, _)| *k == key) {
                Some(slot) => slot.1 = value,
                None => items.push((key, value)),
            }
        }
        Ok(Json::Obj(items))
    }
}

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Json, D::Error> {
        deserializer.deserialize_any(JsonVisitor)
    }
}

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    int(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn shl(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("shift fits")
}

fn bits(x: &BigInt) -> u64 {
    x.magnitude().bits()
}

#[derive(Serialize)]
struct ReferenceRow {
    offset: u64,
    even_budget: u64,
    states: usize,
    max_odd_count: u64,
}

#[derive(Serialize)]
struct ReferenceChecks {
    rows: Vec<ReferenceRow>,
    scope: &'static str,
}

/// Python's `reference(c, budget)`: every `(e, o, m)` state reachable from `(0, 0, c)`.
fn reference(c: u64, budget: u64) -> HashSet<(u64, u64, u64)> {
    let mut seen = HashSet::new();
    let mut stack = vec![(0u64, 0u64, c)];
    while let Some((e, o, m)) = stack.pop() {
        if !seen.insert((e, o, m)) {
            continue;
        }
        if e < budget {
            stack.push((e + 1, o, m.checked_mul(2).expect("no overflow")));
        }
        let t = m.checked_mul(2).expect("no overflow") + 1;
        if t % 3 == 0 {
            stack.push((e, o + 1, t / 3));
        }
    }
    seen
}

fn reference_checks(counts: &mut Counts) -> ReferenceChecks {
    let mut rows = Vec::new();
    for (c, a) in [(2u64, 2u64), (5, 4)] {
        let states = reference(c, 24);
        for &(e, o, m) in &states {
            assert!(o <= 2 * e && m >= c);
            let d = 2 * e - o;
            assert!(pow(2, d) * (m - 1) <= pow(3, d) * a);
            if c == 2 {
                assert!(m >= 5 || [(0, 0, 2), (1, 0, 4), (1, 1, 3)].contains(&(e, o, m)));
            }
            if e < 24 {
                assert!(states.contains(&(e + 1, o, 2 * m)));
            }
            if (2 * m + 1) % 3 == 0 {
                assert!(states.contains(&(e, o + 1, (2 * m + 1) / 3)));
            }
        }
        counts.add("reference_states", u64::try_from(states.len()).unwrap());
        rows.push(ReferenceRow {
            offset: c,
            even_budget: 24,
            states: states.len(),
            max_odd_count: states.iter().map(|s| s.1).max().unwrap(),
        });
    }
    ReferenceChecks { rows, scope: "Complete finite reference graphs, with no odd or depth cap." }
}

#[derive(Serialize)]
struct TreeRow {
    offset: u64,
    #[serde(rename = "B")]
    big_b: u64,
    #[serde(rename = "K")]
    big_k: u64,
    v_bits: u64,
    target_bits: u64,
    states: usize,
    minimum_bits: u64,
}

#[derive(Serialize)]
struct ExactTrees {
    rows: Vec<TreeRow>,
    scope: &'static str,
}

fn exact_trees(counts: &mut Counts) -> ExactTrees {
    let mut rows = Vec::new();
    let budgets: Vec<u64> = (0..9u64).chain([12, 16]).collect();
    for c in [2u64, 5] {
        for &big_b in &budgets {
            let refs = reference(c, big_b);
            let big_v: Vec<BigInt> = [1u64, 2, 3, 17].iter().map(|&x| int(x)).chain([shl(128) + 1]).collect();
            let mut cases: Vec<(u64, BigInt)> = big_v.iter().map(|v| (2 * big_b + 1, v.clone())).collect();
            cases.push((2 * big_b + 2, int(1)));
            cases.push((2 * big_b + 19, int(3)));
            if [0, 8, 16].contains(&big_b) {
                cases.push((4096, shl(128) + 1));
            }
            for (big_k, v) in cases {
                let b: BigInt = pow(3, big_k) * &v - c;
                if b <= BigInt::from(0) {
                    continue;
                }
                let actual = inverse_tree(&b, big_b);
                let expected: HashSet<(BigInt, u64, u64)> = refs
                    .iter()
                    .map(|&(e, o, m)| (shl(e + o) * pow(3, big_k - o) * &v - int(m), e, o))
                    .collect();
                assert!(actual == expected);
                let lower: BigInt = pow(8, big_b) * pow(3, big_k - 2 * big_b) * &v;
                let slack: u32 = if c == 2 { 3 } else { 5 };
                for (p, e, o) in &actual {
                    assert!(*o <= 2 * e && lower <= p + slack);
                    forward_check(p, *e, *o, &b, counts);
                }
                let minimum = actual.iter().map(|s| &s.0).min().unwrap().clone();
                if c == 5 {
                    assert!(minimum == &lower - 5);
                    assert!(actual.contains(&(&lower - 5, big_b, 2 * big_b)));
                    counts.add("exact_five_minima", 1);
                }
                counts.add("complete_inverse_trees", 1);
                rows.push(TreeRow {
                    offset: c,
                    big_b,
                    big_k,
                    v_bits: bits(&v),
                    target_bits: bits(&b),
                    states: actual.len(),
                    minimum_bits: bits(&minimum),
                });
            }
        }
    }
    ExactTrees {
        rows,
        scope: "Every state in each complete positive inverse tree is compared with the reference formula and replayed by two ordinary implementations.",
    }
}

#[derive(Serialize)]
struct EndpointRow {
    k: u64,
    v: u64,
    states: usize,
    minimum: u64,
}

#[derive(Serialize)]
struct EndpointTrees {
    rows: Vec<EndpointRow>,
    scope: &'static str,
}

fn endpoint_trees(counts: &mut Counts) -> EndpointTrees {
    let mut rows = Vec::new();
    for k in (0..9u64).chain([12, 16]) {
        for v in [1u64, 3, 17] {
            let d: BigInt = pow(9, k + 1) * v;
            let h: BigInt = (&d * 3 - 5) >> 1usize;
            let states = inverse_tree(&h, k);
            let mut expected: HashSet<(BigInt, u64, u64)> = HashSet::from([(h.clone(), 0, 0)]);
            expected.extend(inverse_tree(&(&d - 2), k).into_iter().map(|(p, e, o)| (p, e, o + 1)));
            if k > 0 {
                expected.extend(inverse_tree(&(&h * 2), k - 1).into_iter().map(|(p, e, o)| (p, e + 1, o)));
            }
            assert!(states == expected);
            let z: BigInt = pow(8, k) * 9 * v;
            for (p, e, o) in &states {
                assert!(z <= p + 3);
                forward_check(p, *e, *o, &h, counts);
            }
            counts.add("complete_half_endpoint_trees", 1);
            let minimum = states.iter().map(|s| &s.0).min().unwrap();
            rows.push(EndpointRow {
                k,
                v,
                states: states.len(),
                minimum: u64::try_from(minimum).expect("minimum fits"),
            });
        }
    }
    EndpointTrees {
        rows,
        scope: "Complete half-endpoint trees through the full even budget k, including both possible first inverse edges.",
    }
}

#[derive(Serialize)]
struct WeightedRow {
    #[serde(rename = "R")]
    big_r: u64,
    r: u64,
    j: u64,
    k: u64,
    weight_bits: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "H_bits")]
    h_bits: u64,
    v_bits: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    inverse_budget: u64,
    inverse_states: usize,
    full_initial_prefix_replayed: bool,
    full_k_inverse_budget: bool,
}

#[derive(Serialize)]
struct WeightedPaths {
    rows: Vec<WeightedRow>,
    scope: &'static str,
}

fn weighted_paths(counts: &mut Counts) -> WeightedPaths {
    let mut rows = Vec::new();
    let mut cases = Vec::new();
    for big_r in [26u64, 36, 64] {
        for r in [5u64, 8] {
            for j in [0u64, 2] {
                for k in [0u64, 1, 6, 16] {
                    cases.push((big_r, r, j, k));
                }
            }
        }
    }
    cases.push((512, 32, 16, 64));
    cases.push((4096, 128, 128, 4096));
    for (big_r, r, j, k) in cases {
        let w = weight(big_r, r, j, k, 0);
        let c = coordinates(big_r, r, j, k, &w);
        let (n, h) = (&c.starts[0], (&c.d * 3 - 5) >> 1usize);
        let z: BigInt = pow(8, k) * 9 * &c.v;
        let big_w: BigInt = pow(8, k + 1) * 3 * &c.v - 5;
        assert!(n + 3 < z && &big_w * 2 + 13 == &c.b * 3);
        let clock = 5 * big_r + 117 + 18 * r + 18 * j + 5 * k;
        let path = ordinary(n, clock);
        assert!(*path.last().unwrap() == h && path == paired(n, clock));
        forward_check(&big_w, k + 2, 2 * (k + 1), &h, counts);
        forward_check(&(&c.d - 2), 0, 1, &h, counts);
        counts.add("complete_weighted_sources", 1);
        counts.add("weighted_source_ordinary_steps", clock);
        let budget = k.min(8);
        let tree = inverse_tree(&h, budget);
        for (p, e, o) in &tree {
            assert!(n < p && z <= p + 3);
            forward_check(p, *e, *o, &h, counts);
        }
        counts.add("weighted_endpoint_trees", 1);
        counts.add("weighted_trees_at_full_k_budget", u64::from(budget == k));
        rows.push(WeightedRow {
            big_r,
            r,
            j,
            k,
            weight_bits: bits(&w),
            n_bits: bits(n),
            h_bits: bits(&h),
            v_bits: bits(&c.v),
            n_clock: clock,
            inverse_budget: budget,
            inverse_states: tree.len(),
            full_initial_prefix_replayed: true,
            full_k_inverse_budget: budget == k,
        });
    }
    WeightedPaths {
        rows,
        scope: "Complete N, U and W paths. Every weighted inverse tree is complete at its recorded budget, which is min(k,8), not always the full k. No enormous pure trajectory is materialized.",
    }
}

#[derive(Serialize)]
struct PrecisionBoundary {
    #[serde(rename = "B")]
    big_b: u64,
    #[serde(rename = "K")]
    big_k: u64,
    v: u64,
    target: u64,
    predecessor: u64,
    e: u64,
    o: u64,
}

#[derive(Serialize)]
struct BoundaryChecks {
    s: [u64; 2],
    t: [u64; 2],
    precision_boundary: PrecisionBoundary,
    scope: &'static str,
}

fn boundary_checks(counts: &mut Counts) -> BoundaryChecks {
    forward_check(&int(39), 2, 5, &int(76), counts);
    assert!(int(76) + 5 == pow(3, 4) && int(39) < pow(8, 2) - 5);
    counts.add("precision_boundary_witnesses", 1);
    for s in 5..65u64 {
        for t in 26..65u64 {
            assert!(shl(72 + 11 * s + 3 * t + 1) <= pow(3, 43 + 7 * s + 2 * t));
            counts.add("doubled_coefficient_comparisons", 1);
        }
    }
    assert!(pow(9, 35) + 7 < shl(112));
    BoundaryChecks {
        s: [5, 64],
        t: [26, 64],
        precision_boundary: PrecisionBoundary { big_b: 2, big_k: 4, v: 1, target: 76, predecessor: 39, e: 2, o: 5 },
        scope: "Finite coefficient checks supplement the universal kernel growth transport. The actual 39-to-76 path shows that allowing K=2B invalidates the odd-count bound and the proposed exact minimum.",
    }
}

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

/// The regex `\b(sorry|native_decide|axiom)\b`.
fn has_forbidden_word(text: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    ["sorry", "native_decide", "axiom"].iter().any(|w| {
        text.match_indices(w).any(|(i, _)| {
            !text[..i].chars().next_back().is_some_and(word)
                && !text[i + w.len()..].chars().next().is_some_and(word)
        })
    })
}


/// Python's `audit_log(source, output)`.
fn audit_log(root: &Path, source: &str, text: &str) {
    assert!(
        !["warning:", "error:", "sorryAx", "ofReduceBool", "Operation not permitted"]
            .iter()
            .any(|s| text.contains(s))
    );
    let roots = axiom_roots(text);
    if source == SOURCE {
        let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumFiveInverseCone.{t}")).collect();
        assert!(names == expected);
        assert!(roots.len() == THEOREMS.len());
        let source_text = fs::read_to_string(root.join(source)).unwrap();
        assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
        assert!(!has_forbidden_word(&source_text));
    }
    for (name, axioms) in &roots {
        for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
            assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
        }
    }
}

/// Python's `Path.read_text()`: universal newlines.
fn read_text(path: &Path) -> String {
    String::from_utf8(fs::read(path).unwrap()).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

/// `str(Path(cache)/name)`: Python's path normalization (no `.` parts, no doubled slashes).
fn joined(cache: &Path, name: &str) -> String {
    let path: PathBuf = cache.join(name).components().filter(|c| *c != Component::CurDir).collect();
    path.to_str().unwrap().to_string()
}

#[derive(Serialize)]
#[serde(untagged)]
enum Build<'a> {
    Fresh(Fresh),
    Reused(Reused<'a>),
}

impl Build<'_> {
    fn is_fresh(&self) -> bool {
        matches!(self, Build::Fresh(_))
    }
}

#[derive(Serialize)]
struct Fresh {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    threads: u64,
    returncode: i32,
    fresh_build: bool,
    reused_verified_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

#[derive(Serialize)]
struct Reused<'a> {
    source: String,
    source_sha256: String,
    fresh_build: bool,
    reused_verified_build: bool,
    reused_from_manifest: &'static str,
    cache_path: String,
    prior_compile_command: Option<&'a Json>,
    prior_elapsed_seconds: &'a Json,
    prior_build_record: &'a Json,
    threads: &'a Json,
    returncode: i32,
    elapsed_seconds: f64,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build_lean<'a>(
    root: &Path, out: &Path, prior: &'a Json, lean: &str, threads: u64, cache: Option<&Path>,
) -> (String, Vec<String>, Vec<Build<'a>>) {
    let version = Command::new(lean)
        .arg("--version")
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n").trim().to_string();
    assert!(version == prior.at("lean_version").str());
    assert!(
        version.contains("version 4.33.1,") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"),
        "{version}"
    );
    let mut old: Vec<(&str, &Json)> = Vec::new();
    for b in prior.at("builds").list() {
        let key = b.at("source").str();
        match old.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = b,
            None => old.push((key, b)),
        }
    }
    let mut sources: Vec<String> = old.iter().map(|(k, _)| k.to_string()).collect();
    sources.push(SOURCE.to_string());
    assert!(sources.len() == 46 && sources.iter().collect::<BTreeSet<_>>().len() == 46);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        build_sources(root, out, &directory, &old, &sources, &version, lean, threads, cache)
    }));
    fs::remove_dir_all(&directory).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    (version, sources, builds)
}

/// The loop of Python's `build` over the sources, inside the temporary directory.
fn build_sources<'a>(
    root: &Path, out: &Path, directory: &Path, old: &[(&str, &'a Json)], sources: &[String], _version: &str,
    lean: &str, threads: u64, cache: Option<&Path>,
) -> Vec<Build<'a>> {
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let log_relative = log.strip_prefix(root).unwrap().to_str().unwrap().to_string();
        let cached = cache.map(|c| c.join(format!("{stem}.olean")));
        let previous = old.iter().find(|(k, _)| k == source).map(|(_, v)| *v);
        if let (Some(previous), Some(cached)) = (previous, &cached)
            && cached.is_file()
            && digest(cached) == previous.at("olean_sha256").str()
        {
            assert!(digest(root.join(source)) == previous.at("source_sha256").str());
            let prior_log = root.join(previous.at("log").str());
            assert!(digest(&prior_log) == previous.at("log_sha256").str());
            fs::copy(cached, &obj).unwrap();
            assert!(digest(&obj) == previous.at("olean_sha256").str());
            let text = read_text(&prior_log);
            fs::write(&log, &text).unwrap();
            audit_log(root, source, &text);
            let elapsed = previous.get("elapsed_seconds");
            let default = elapsed.unwrap_or_else(|| panic!("missing key elapsed_seconds"));
            builds.push(Build::Reused(Reused {
                source: source.clone(),
                source_sha256: digest(root.join(source)),
                fresh_build: false,
                reused_verified_build: true,
                reused_from_manifest: PRIOR,
                cache_path: joined(cache.unwrap(), &format!("{stem}.olean")),
                prior_compile_command: previous.get("command").or_else(|| previous.get("prior_compile_command")),
                prior_elapsed_seconds: previous.get("prior_elapsed_seconds").unwrap_or(default),
                prior_build_record: previous,
                threads: previous.at("threads"),
                returncode: 0,
                elapsed_seconds: 0.0,
                native_computation_used: false,
                log: log_relative,
                log_sha256: digest(&log),
                olean_sha256: digest(&obj),
            }));
            println!("Authenticated cached Lean object: {source}");
            continue;
        }
        let command: Vec<String> =
            [lean, "-j", &threads.to_string(), "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", threads.to_string())
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        audit_log(root, source, &text);
        builds.push(Build::Fresh(Fresh {
            source: source.clone(),
            source_sha256: digest(root.join(source)),
            command,
            threads,
            returncode,
            fresh_build: true,
            reused_verified_build: false,
            native_computation_used: false,
            elapsed_seconds: format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap(),
            log: log_relative,
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        }));
        println!("Fresh Lean build passed: {source}");
    }
    builds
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
    let directory = env::temp_dir().join(format!("collatz-five-inverse-cone-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`), `--threads N` (default `min(16, cpu count)`) and
/// `--cache DIR` (default none), as argparse reads them.
fn options() -> (String, u64, Option<PathBuf>) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let mut cache = None;
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-five-inverse-cone [--lean LEAN] [--threads THREADS] [--cache CACHE]");
        std::process::exit(2)
    };
    let mut args = env::args().skip(1);
    while let Some(a) = args.next() {
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) => (f.to_string(), Some(v.to_string())),
            None => (a.clone(), None),
        };
        let matches = |full: &str| flag.len() > 2 && full.starts_with(flag.as_str());
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| usage());
        if matches("--lean") {
            lean = value();
        } else if matches("--threads") {
            threads = value().trim().parse().unwrap_or_else(|_| usage());
        } else if matches("--cache") {
            cache = Some(PathBuf::from(value()));
        } else {
            usage();
        }
    }
    (lean, threads, cache)
}


#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    reference_checks: ReferenceChecks,
    exact_trees: ExactTrees,
    endpoint_trees: EndpointTrees,
    weighted_paths: WeightedPaths,
    boundary_checks: BoundaryChecks,
}

#[derive(Serialize)]
struct Record<'a> {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    lean_threads: u64,
    builds: Vec<Build<'a>>,
    fresh_build_count: usize,
    reused_verified_build_count: usize,
    kernel_theorems_audited: usize,
    axiom_free_roots: [&'static str; 0],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 9],
    cache_policy: &'static str,
    external_dependency: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    fresh_builds: usize,
    reused_builds: usize,
    counts: Counts,
}

fn run() {
    let (lean, threads, cache) = options();
    assert!(threads > 0);
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: Json = serde_json::from_str(&read_text(&root.join(PRIOR))).unwrap();
    assert!(prior.at("status").str() == "passed");
    let hashes = prior.at("sha256").items();
    for (path, expected) in hashes {
        assert!(digest(root.join(path)) == expected.str(), "{path}");
    }
    println!("Authenticated prior hashes: {}", hashes.len());
    let (version, sources, builds) = build_lean(&root, &out, &prior, &lean, threads, cache.as_deref());
    let mut counts = Counts::default();
    let reference = reference_checks(&mut counts);
    println!("Independent replay passed: reference_checks");
    let exact = exact_trees(&mut counts);
    println!("Independent replay passed: exact_trees");
    let endpoint = endpoint_trees(&mut counts);
    println!("Independent replay passed: endpoint_trees");
    let weighted = weighted_paths(&mut counts);
    println!("Independent replay passed: weighted_paths");
    let boundary = boundary_checks(&mut counts);
    println!("Independent replay passed: boundary_checks");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            reference_checks: reference,
            exact_trees: exact,
            endpoint_trees: endpoint,
            weighted_paths: weighted,
            boundary_checks: boundary,
        },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, NOTE, PRIOR].map(String::from));
    files.extend(HELPERS.map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("{OUT_DIR}/{n}")));
    // `dict.fromkeys`: each name once, at its first position.
    let mut listed: Vec<String> = Vec::new();
    for f in files {
        if !listed.contains(&f) {
            listed.push(f);
        }
    }
    let fresh = builds.iter().filter(|b| b.is_fresh()).count();
    let reused = builds.len() - fresh;
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        lean_threads: threads,
        builds,
        fresh_build_count: fresh,
        reused_verified_build_count: reused,
        kernel_theorems_audited: THEOREMS.len(),
        axiom_free_roots: [],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For negative reference offsets 2 and 5, induction bounds every reference path by o<=2e and a power potential. No finite state certificate is used.",
            "If 2B<K, all actual inverse paths into 3^K*v-c with e<=B lift to the reference graph. No odd-count or total-depth assumption is imposed.",
            "At offset 2 the bound is p+3>=8^B*3^(K-2B)*v. At offset 5 the exact minimum is 8^B*3^(K-2B)*v-5, attained by B inverse EOO blocks.",
            "The precision hypothesis is essential in general: at B=2,K=4,v=1, a path from39 to76 has e=2,o=5 and39<8^2-5.",
            "The exact minimum at 3d-5, d=9^(k+1)*v, with e<=k+1 is W=3*8^(k+1)*v-5.",
            "At H=(3d-5)/2, both first inverse branches are covered. Every path with e<=k obeys p+3>=9*8^k*v.",
            "All weighted sources with R>=26,r>=5 and the three coordinates satisfy N+3<9*8^k*v. Hence all such inverse predecessors of H are strictly larger than N.",
            "Every pure source in the coordinate family has R>=36, so the same obstruction holds throughout the pure family.",
            "H is an actual N iterate at ordinary clock 5R+117+18r+18j+5k.",
        ],
        cache_policy: "Compiler, source, prior log and object hashes are checked before reuse; dependencies are copied into isolated imports and the new module is built freshly.",
        external_dependency: "Lean 4.33.1 and standard libraries. The public compiler release was restored this session. No external mathematical premise or credential access.",
        not_proved: [
            "Exact inverse minimum at the half endpoint H or at offset 2 for arbitrary budgets.",
            "An obstruction for paths with e>k at H, all later targets, or all coalescing sources.",
            "Convergence of the full coordinate family, exclusion of all least counterexamples, cycles, divergence, or the Collatz conjecture.",
        ],
        sha256: Ordered(listed.iter().map(|f| (f.clone(), digest(root.join(f)))).collect()),
    };
    save(out.join("verification.json"), &record);
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), fresh_builds: fresh, reused_builds: reused, counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
