//! Audits the immediate predecessor `U = d-2` of the third endpoint, its exact size boundary and its
//! inverse certificate: fresh Lean builds of the forty-five files behind it (after authenticating the
//! prior odd-exit record; dependencies that authenticate against that record may be reused from
//! `--cache`), finite size comparisons, complete inverse trees, complete weighted paths, modular pure
//! lifts and larger tail-only cases. It reproduces the output of the Python script
//! `verify_minimum_five_predecessor.py`.

#[path = "../minimum_five_predecessor.rs"]
mod minimum_five_predecessor;
#[path = "../minimum_five_transition.rs"]
mod minimum_five_transition;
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

use minimum_five_predecessor::{coordinates, small_region, weight};
use minimum_five_transition::{FIVE_CYCLE, N_BRIDGE};
use minimum_inverse_locality::{digest, inverse_tree, ordinary, paired, save};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use minimum_seventeen_fourth::{endpoint, second_bridge};
use minimum_seventeen_separation::affine_seed;
use minimum_seventeen_transition::CYCLE;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::{Serialize, Serializer, ser::SerializeMap, ser::SerializeSeq};
use std::collections::{BTreeSet, HashSet};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fmt, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-five-predecessor.rs";
const HELPERS: [&str; 8] = [
    "src/minimum_inverse_locality.rs",
    "src/minimum_ladder_block_exit.rs",
    "src/minimum_seventeen_transition.rs",
    "src/minimum_seventeen_separation.rs",
    "src/minimum_seventeen_fourth.rs",
    "src/minimum_seventeen_phase.rs",
    "src/minimum_five_transition.rs",
    "src/minimum_five_odd_exit.rs",
];
const OUT_DIR: &str = "results/minimum-five-predecessor";
const PRIOR: &str = "results/minimum-five-odd-exit/verification.json";
const SOURCE: &str = "lean/MinimumFivePredecessor.lean";
const NOTE: &str = "docs/MINIMUM-FIVE-PREDECESSOR.md";
const THEOREMS: [&str; 21] = [
    "immediate_predecessor", "main_third_profile", "scaled_coordinates", "finite_size_boundary",
    "growth_transport", "slope_boundary", "denominator_bound", "padding_bound", "normalized_scales",
    "candidate_size", "candidate_size_iff", "candidate_meeting", "candidate_not_least",
    "pure_exponent_bound", "pure_candidate_above", "weighted_candidate_escape",
    "finite_inverse_certificate", "certificate_lift", "certificate_lower", "fourteen_even_minimum",
    "fourteen_even_above_source",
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

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: &BigInt, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(modulo(base, m).magnitude().modpow(exp.magnitude(), m.magnitude()))
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

fn repeat(word: &str, n: u64) -> String {
    word.repeat(usize::try_from(n).expect("fits"))
}

fn word_clock(word: &str) -> u64 {
    u64::try_from(word.len() + word.matches('O').count()).expect("fits")
}

/// Python's `divmod(x, m)` for positive `m` (floor division).
fn floor_divmod(x: &BigInt, m: &BigInt) -> (BigInt, BigInt) {
    let r = modulo(x, m);
    ((x - &r) / m, r)
}

#[derive(Serialize)]
struct Generic {
    size_s_interval: [u64; 2],
    size_t_interval: [u64; 2],
    inside_pairs: Vec<(u64, u64)>,
    generic_k_interval: [u64; 2],
    additional_k: [u64; 3],
    odd_v_interval: [u64; 2],
    additional_odd_v: [&'static str; 2],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let mut inside = Vec::new();
    for s in 5..65u64 {
        for t in 14..65u64 {
            let a = pow(3, 43 + 7 * s + 2 * t);
            let b = shl(72 + 11 * s + 3 * t);
            if small_region(s, t) {
                assert!(&a * 1000 <= &b * 993 && a < b);
                inside.push((s, t));
            } else {
                assert!(b <= a);
            }
            counts.add("size_comparison_pairs", 1);
        }
    }
    assert!(inside.len() == 39);
    assert!(pow(9, 35) + 7 < shl(112));
    for k in (0..33u64).chain([128, 1024, 4096]) {
        let odd_units = (1..64u64).step_by(2).map(int).chain([shl(128) + 1, pow(3, 128) + 2]);
        for v in odd_units {
            let d: BigInt = pow(9, k + 1) * &v;
            let u: BigInt = &d - 2;
            let image: BigInt = &d * 3 - 5;
            let expected = vec![u.clone(), image.clone()];
            assert!(ordinary(&u, 1) == paired(&u, 1) && paired(&u, 1) == expected);
            assert!(shortcut(&u, "O", counts) == (&image >> 1usize));
            assert!(inverse(&(&image >> 1usize), "O", counts) == u);
            counts.add("generic_immediate_predecessors", 1);
        }
        for v in [2u64, 4] {
            let d: BigInt = pow(9, k + 1) * v;
            assert!(*ordinary(&(&d - 2), 1).last().unwrap() != &d * 3 - 5);
            counts.add("even_units_outside_merger_hypothesis", 1);
        }
    }
    Generic {
        size_s_interval: [5, 64],
        size_t_interval: [14, 64],
        inside_pairs: inside,
        generic_k_interval: [0, 32],
        additional_k: [128, 1024, 4096],
        odd_v_interval: [1, 63],
        additional_odd_v: ["2**128+1", "3**128+2"],
        scope: "Finite arithmetic supplements the universal size boundary. Odd units have the immediate merger; even units are deliberately outside its hypothesis.",
    }
}

/// Python's `inverse_states()`: the reachable `(e, o, m)` states of the reference certificate.
fn inverse_states() -> BTreeSet<(u64, u64, u64)> {
    let mut seen = BTreeSet::from([(0u64, 0u64, 2u64)]);
    let mut stack = vec![(0u64, 0u64, 2u64)];
    while let Some((e, o, m)) = stack.pop() {
        let mut children = Vec::new();
        if e < 14 {
            children.push((e + 1, o, 2 * m));
        }
        if (2 * m + 1) % 3 == 0 {
            children.push((e, o + 1, (2 * m + 1) / 3));
        }
        for child in children {
            if seen.insert(child) {
                stack.push(child);
            }
        }
    }
    seen
}

#[derive(Serialize)]
struct Row {
    #[serde(rename = "K")]
    big_k: u64,
    unit_bits: u64,
    target_bits: u64,
    states: usize,
    #[serde(rename = "R", skip_serializing_if = "Option::is_none")]
    big_r: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    r: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    j: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    k: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    source_comparison: Option<&'static str>,
}

fn actual_inverse_check(big_k: u64, v: &BigInt, reference: &BTreeSet<(u64, u64, u64)>, counts: &mut Counts) -> Row {
    let b: BigInt = pow(3, big_k) * v - 2;
    let states = inverse_tree(&b, 14);
    let expected: HashSet<(BigInt, u64, u64)> = reference
        .iter()
        .map(|&(e, o, m)| (shl(e + o) * pow(3, big_k - o) * v - int(m), e, o))
        .collect();
    assert!(states == expected && states.len() == 683);
    assert!(states.iter().map(|s| &s.0).min().unwrap() == &b && states.iter().map(|s| s.2).max().unwrap() == 13);
    for (p, e, o) in &states {
        assert!(endpoint(p, e + 2 * o, counts, "inverse_forward_steps", None) == b);
    }
    counts.add("inverse_complete_trees", 1);
    counts.add("inverse_tree_states", u64::try_from(states.len()).unwrap());
    Row {
        big_k,
        unit_bits: bits(v),
        target_bits: bits(&b),
        states: states.len(),
        big_r: None,
        r: None,
        j: None,
        k: None,
        source_comparison: None,
    }
}

/// The triples `(a, b, c)` that Python's `re.findall(r'\((\d+), (\d+), (\d+)\)', text)` finds.
fn findall_triples(text: &str) -> Vec<(u64, u64, u64)> {
    let bytes = text.as_bytes();
    let digits = |i: usize| -> Option<(u64, usize)> {
        let mut j = i;
        while j < bytes.len() && bytes[j].is_ascii_digit() {
            j += 1;
        }
        (j > i).then(|| (text[i..j].parse().expect("fits"), j))
    };
    let literal = |i: usize, s: &str| -> Option<usize> { bytes[i..].starts_with(s.as_bytes()).then_some(i + s.len()) };
    let mut rows = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let found = (|| {
            let i1 = literal(i, "(")?;
            let (a, i2) = digits(i1)?;
            let i3 = literal(i2, ", ")?;
            let (b, i4) = digits(i3)?;
            let i5 = literal(i4, ", ")?;
            let (c, i6) = digits(i5)?;
            let i7 = literal(i6, ")")?;
            Some(((a, b, c), i7))
        })();
        match found {
            Some((row, end)) => {
                rows.push(row);
                i = end;
            }
            None => i += 1,
        }
    }
    rows
}

#[derive(Serialize)]
struct Certificate {
    reference_states: u64,
    even_budget: u64,
    reference_precision: u64,
    max_odd_edges: u64,
    max_reference_offset: u64,
    rows: Vec<Row>,
    scope: &'static str,
}

fn certificate_checks(root: &Path, counts: &mut Counts) -> Certificate {
    let states = inverse_states();
    let source_text = read_text(&root.join(SOURCE));
    let table = source_text.split_once("def inverseStates :").expect("table present").1;
    let table = table.split_once("]\n").map_or(table, |p| p.0);
    let source_rows = findall_triples(table);
    let source_set: BTreeSet<(u64, u64, u64)> = source_rows.iter().copied().collect();
    assert!(source_rows.len() == source_set.len() && source_set.len() == states.len() && states.len() == 683);
    assert!(source_set == states);
    for &(e, o, m) in &states {
        assert!(e <= 14 && o < 14 && m >= 2);
        let lhs = u128::from(m) + 3u128.pow(14);
        let rhs = 2 + 2u128.pow(u32::try_from(e + o).unwrap()) * 3u128.pow(u32::try_from(14 - o).unwrap());
        assert!(lhs <= rhs);
        if e < 14 {
            assert!(states.contains(&(e + 1, o, 2 * m)));
        }
        if (2 * m + 1) % 3 == 0 {
            assert!(states.contains(&(e, o + 1, (2 * m + 1) / 3)));
        }
    }
    counts.set("reference_certificate_states", u64::try_from(states.len()).unwrap());
    let mut rows = Vec::new();
    for big_k in [14u64, 16, 32, 128, 4096] {
        for v in [int(1), int(2), int(3), int(17), shl(128) + 1] {
            rows.push(actual_inverse_check(big_k, &v, &states, counts));
        }
    }
    for big_r in [14u64, 36, 128] {
        for j in [0u64, 1] {
            for k in [6u64, 14, 64] {
                let w = weight(big_r, 5, j, k, 0);
                let c = coordinates(big_r, 5, j, k, &w);
                assert!(&c.d - 2 > c.starts[0]);
                let mut row = actual_inverse_check(2 * k + 2, &c.v, &states, counts);
                row.big_r = Some(big_r);
                row.r = Some(5);
                row.j = Some(j);
                row.k = Some(k);
                row.source_comparison = Some("N<U<=every_predecessor");
                rows.push(row);
            }
        }
    }
    Certificate {
        reference_states: 683,
        even_budget: 14,
        reference_precision: 14,
        max_odd_edges: 13,
        max_reference_offset: states.iter().map(|s| s.2).max().unwrap(),
        rows,
        scope: "Complete inverse trees have no imposed odd-edge or total-depth cap. Every state is compared with the reference formula and replayed forward. These concern predecessors of U=d-2, not every predecessor of the later N endpoint or every coalescing source.",
    }
}

#[derive(Serialize)]
struct Case {
    #[serde(rename = "R")]
    big_r: u64,
    r: u64,
    j: u64,
    k: u64,
    weight_bits: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "U_bits")]
    u_bits: u64,
    v_bits: u64,
    #[serde(rename = "N_clock_with_shared_halving")]
    n_clock: u64,
    candidate_smaller: bool,
}

impl Case {
    /// The integer fields, in order, as Python's row iteration gives them (all but `candidate_smaller`).
    fn numbers(&self) -> [(&'static str, u64); 9] {
        [
            ("R", self.big_r),
            ("r", self.r),
            ("j", self.j),
            ("k", self.k),
            ("weight_bits", self.weight_bits),
            ("N_bits", self.n_bits),
            ("U_bits", self.u_bits),
            ("v_bits", self.v_bits),
            ("N_clock_with_shared_halving", self.n_clock),
        ]
    }
}

fn complete_case(big_r: u64, r: u64, j: u64, k: u64, w: &BigInt, counts: &mut Counts) -> Case {
    let c = coordinates(big_r, r, j, k, w);
    let (starts, ends, clocks, words, b, v, d) = (&c.starts, &c.ends, c.clocks, &c.words, &c.b, &c.v, &c.d);
    let (n, u) = (&starts[0], d - 2);
    let target: BigInt = (d * 3 - 5) >> 1usize;
    let nw = format!("{}{}{}{N_BRIDGE}{}E", words[0], second_bridge(), repeat(CYCLE, j), repeat(FIVE_CYCLE, k));
    let nc = 5 * big_r + 117 + 18 * r + 18 * j + 5 * k;
    assert!(word_clock(&nw) == nc);
    let image: BigInt = d * 3 - 5;
    let checkpoints = [
        (clocks[0], ends[0].clone()),
        (clocks[0] + 16 + 18 * j, b * 4 - 17),
        (nc - 1, image.clone()),
    ];
    assert!(endpoint(n, nc, counts, "complete_N_steps", Some(&checkpoints)) == target);
    assert!(endpoint(&u, 2, counts, "complete_U_steps", Some(&[(1, image.clone())])) == target);
    let (sn, su) = (shortcut(n, &nw, counts), shortcut(&u, "O", counts));
    assert!(sn == su && su == target);
    assert!(inverse(&target, &reversed(&nw), counts) == *n);
    assert!(inverse(&target, "O", counts) == u);
    if u < *n {
        counts.add("complete_smaller_candidates", 1);
    } else {
        counts.add("complete_larger_candidates", 1);
    }
    if modulo(d, &int(4)) == int(3) {
        counts.add("complete_d_three_mod_four", 1);
    } else {
        let dm1: BigInt = d - 1;
        let exponent = dm1.trailing_zeros().expect("nonzero");
        assert!(exponent >= 2);
        let z: BigInt = &dm1 >> usize::try_from(exponent).unwrap();
        let low = if exponent % 2 == 1 { 3u64 } else { 1 };
        let z_low = (z.magnitude() & num_bigint::BigUint::from(3u8)).to_u64_digits().first().copied().unwrap_or(0);
        let g = low * z_low % 4;
        counts.add(&format!("complete_odd_exit_residue_{g}"), 1);
    }
    counts.add("complete_candidate_pairs", 1);
    Case {
        big_r,
        r,
        j,
        k,
        weight_bits: bits(w),
        n_bits: bits(n),
        u_bits: bits(&u),
        v_bits: bits(v),
        n_clock: nc,
        candidate_smaller: u < *n,
    }
}

#[derive(Serialize)]
struct Complete {
    distinct_cases: usize,
    inside_parameter_quadruples: u64,
    inside_weight_offsets: [u64; 2],
    maxima: Ordered<u64>,
    large_rows: Vec<Case>,
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut params: BTreeSet<(u64, u64, u64, u64, u64)> = BTreeSet::new();
    for s in 5..16u64 {
        for t in 14..20u64 {
            if small_region(s, t) {
                for r in 5..=s {
                    for big_r in 14..=t {
                        for offset in [0u64, 1] {
                            params.insert((big_r, r, s - r, t - big_r, offset));
                        }
                    }
                }
            }
        }
    }
    assert!(params.len() == 784);
    for s in 5..18u64 {
        for t in 14..22u64 {
            if !small_region(s, t) {
                params.insert((14, 5, s - 5, t - 14, 0));
                params.insert((t, s, 0, 0, 0));
            }
        }
    }
    params.insert((36, 5, 0, 0, 0));
    for big_r in [128u64, 1024, 16384] {
        params.insert((big_r, 5, 1, 6, 0));
    }
    for r in [128u64, 512, 4096] {
        params.insert((14, r, 1, 6, 0));
    }
    for j in [128u64, 512, 4096] {
        params.insert((14, 5, j, 6, 0));
    }
    for k in [128u64, 512, 4096] {
        params.insert((14, 5, 1, k, 0));
    }
    let (mut rows, mut maxima): (Vec<Case>, Vec<(String, u64)>) = (Vec::new(), Vec::new());
    for &(big_r, r, j, k, offset) in &params {
        let row = complete_case(big_r, r, j, k, &weight(big_r, r, j, k, offset), counts);
        for (key, value) in row.numbers() {
            match maxima.iter_mut().find(|(m, _)| m == key) {
                Some(slot) => slot.1 = slot.1.max(value),
                None => maxima.push((key.to_string(), value)),
            }
        }
        if big_r.max(r).max(j).max(k) >= 128 {
            rows.push(row);
        }
    }
    Complete {
        distinct_cases: params.len(),
        inside_parameter_quadruples: 392,
        inside_weight_offsets: [0, 1],
        maxima: Ordered(maxima),
        large_rows: rows,
        scope: "Full N paths and immediate U predecessors are replayed to a common value after one shared halving. All 392 parameter quadruples in the smaller-candidate region have two weights, while boundary and large cases check strict reverse inequalities. No earliest-meeting claim.",
    }
}

#[derive(Serialize)]
struct ModularRow {
    r: u64,
    j: u64,
    k: u64,
    #[serde(rename = "R_bits")]
    r_bits: u64,
    #[serde(rename = "B_bits")]
    b_bits: u64,
}

#[derive(Serialize)]
struct ModularMaxima {
    exponent_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    regular_r: [u64; 2],
    regular_j_interval: [u64; 2],
    regular_k_interval: [u64; 2],
    large_rows: Vec<ModularRow>,
    maxima: ModularMaxima,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    let mut params: Vec<(u64, u64, u64)> = Vec::new();
    for r in [5u64, 6] {
        for j in 0..4u64 {
            for k in 0..9u64 {
                params.push((r, j, k));
            }
        }
    }
    params.extend([(128, 128, 128), (512, 1, 6), (5, 128, 1024)]);
    let mut rows = Vec::new();
    let mut exponent_bits = 0u64;
    for (r, j, k) in params {
        let (m, kk) = (57 + 11 * r, 9 + 11 * j);
        let (d, e, t) = (shl(m), shl(kk), shl(3 * k + 4));
        let modulus: BigInt = &d * &e * &t * 2;
        let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
        let c = pow(3, 6 + 7 * j);
        let ca = modulo(&(&c * &a), &modulus);
        let f: BigInt = &ca * 7 + &d * (&c - &e) + &d * &e * &t;
        let precision = m + kk + 3 * k + 2;
        let seed = affine_seed(precision, &ca, &f);
        for bb in [BigInt::zero(), shl(r + j + k + 32)] {
            let big_r: BigInt = &seed + shl(precision) * (&bb + 14);
            assert!(big_r > bb && big_r >= int(36));
            let x = modpow(&int(9), &big_r, &modulus);
            assert!(modulo(&(&ca * (&x + 7) + &c * &d), &modulus) == &d * &e * (&t + 1));
            let (u_mod, rem) = floor_divmod(&(&x + 7), &d);
            assert!(rem.is_zero() && is_odd(&u_mod));
            let et2: BigInt = &e * &t * 2;
            let aq = modulo(&(modpow(&int(3), &int(35 + 7 * r), &et2) * &u_mod), &et2);
            let (q_mod, rem) = floor_divmod(&(&aq + 1), &e);
            assert!(rem.is_zero() && is_odd(&q_mod));
            let b_mod = modulo(&(&c * &q_mod), &(&t * 2));
            let (v_mod, rem) = floor_divmod(&(&b_mod - 1), &t);
            assert!(rem.is_zero() && v_mod == BigInt::one());
            // `R + k >= 36` exceeds every corner of the small region, so any larger stand-in gives the same answer.
            assert!(!small_region(r + j, u64::try_from(&big_r + k).unwrap_or(u64::MAX)));
            counts.add("modular_pure_lifts", 1);
            exponent_bits = exponent_bits.max(bits(&big_r));
            if r.max(j).max(k) >= 128 {
                rows.push(ModularRow { r, j, k, r_bits: bits(&big_r), b_bits: bits(&bb) });
            }
        }
    }
    Modular {
        regular_r: [5, 6],
        regular_j_interval: [0, 3],
        regular_k_interval: [0, 8],
        large_rows: rows,
        maxima: ModularMaxima { exponent_bits },
        scope: "Pure coordinates and odd units are checked modulo powers of two. All exponents exceed the proved lower bound36. Pure starting values, trajectories and candidate sizes are not materialized; their universal size comparison is a kernel theorem.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    big_r: u64,
    r: u64,
    j: u64,
    k: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "U_bits")]
    u_bits: u64,
    full_initial_prefix_replayed: bool,
    large_inverse_tree_enumerated: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<Large>,
    scope: &'static str,
}

fn larger_tails(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for big_r in [65536u64, 1048576] {
        let r = 5u64;
        for (j, k) in [(1u64, 6u64), (16, 128)] {
            let w = weight(big_r, r, j, k, 0);
            let c = coordinates(big_r, r, j, k, &w);
            let (b, d) = (&c.b, &c.d);
            let (b4, image): (BigInt, BigInt) = (b * 4 - 17, d * 3 - 5);
            assert!(endpoint(&(&c.x * 4 - 5), 91 + 18 * r, counts, "larger_primary_tail_steps", None) == c.ends[0]);
            assert!(endpoint(&c.ends[0], 16 + 18 * j, counts, "larger_secondary_tail_steps", None) == b4);
            assert!(endpoint(&b4, 9 + 5 * k, counts, "larger_third_tail_steps", None) == image);
            assert!(endpoint(&(d - 2), 1, counts, "larger_U_steps", None) == image);
            assert!(c.starts[0] < d - 2);
            rows.push(Large {
                big_r,
                r,
                j,
                k,
                n_bits: bits(&c.starts[0]),
                u_bits: bits(&(d - 2)),
                full_initial_prefix_replayed: false,
                large_inverse_tree_enumerated: false,
            });
        }
    }
    Larger {
        rows,
        scope: "Only the three N transition tails and the one-step U merger are replayed. Exact large source comparisons are checked, but full initial prefixes and large inverse trees are not enumerated.",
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
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumFivePredecessor.{t}")).collect();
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
    assert!(sources.len() == 45 && sources.iter().collect::<BTreeSet<_>>().len() == 45);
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

#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    generic_checks: Generic,
    certificate_checks: Certificate,
    complete_paths: Complete,
    modular_checks: Modular,
    larger_tails: Larger,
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
    axiom_free_roots: [&'static str; 1],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 7],
    cache_policy: &'static str,
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    fresh_builds: usize,
    reused_builds: usize,
    threads: u64,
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
    let directory = env::temp_dir().join(format!("collatz-five-predecessor-{suffix}"));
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
        eprintln!("usage: verify-minimum-five-predecessor [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
    let generic = generic_checks(&mut counts);
    println!("Independent replay passed: generic_checks");
    let certificate = certificate_checks(&root, &mut counts);
    println!("Independent replay passed: certificate_checks");
    let complete = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let modular = modular_checks(&mut counts);
    println!("Independent replay passed: modular_checks");
    let larger = larger_tails(&mut counts);
    println!("Independent replay passed: larger_tails");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            generic_checks: generic,
            certificate_checks: certificate,
            complete_paths: complete,
            modular_checks: modular,
            larger_tails: larger,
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
        axiom_free_roots: ["MinimumFivePredecessor.finite_size_boundary"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For every positive odd v, U=9^(k+1)*v-2 is a positive immediate ordinary predecessor of3d-5, and coalesces with N at its third endpoint. No final odd-block residue is required.",
            "For R>=14,r>=5,w>0 and the three coordinate equations, U<N holds exactly when SmallRegion(r+j,R+k) holds. Outside that region N<U strictly. The boundary is independent of w and of the final residue.",
            "For each fixed parameter quadruple inside the region, unbounded weights have positive odd third units, the immediate merger and least-source exclusion.",
            "A pure source with r>=5 and positive first quotient has R>=36. Thus U is strictly larger than every pure N in this coordinate family.",
            "A finite kernel certificate with683 states proves closure of all admissible inverse paths with at most14 even-input shortcut edges at reference precision14. No odd-count or total-depth hypothesis is imposed on paths.",
            "A generic certificate lift transports the exact reference offset to every target3^K*v-2 with K>=14 and positive v, proving that no such inverse predecessor is smaller than the target.",
            "For k>=6 the inverse minimum at U=d-2 is exactly U at even budget14. Since R+k>=20, all those predecessors are strictly larger than N under the source hypotheses.",
        ],
        cache_policy: "Exact compiler, source, prior log and object authentication precedes reuse. Copied dependency objects are isolated, provenance is retained, and the new module is always freshly built.",
        external_dependency: "Lean4.33.1 and standard libraries; no external mathematical premise, new installation or credential access.",
        finite_scope_limit: "Finite size comparisons, generic one-step mergers, complete inverse trees, complete weighted N/U paths, modular-only pure coordinates and larger tail-only cases have separate scopes. Full shortcut comparisons add one shared halving to the kernel merger. The inverse obstruction concerns U, not all other coalescing sources or later targets.",
        not_proved: [
            "A smaller source outside the exact SmallRegion via this immediate predecessor.",
            "An obstruction for all inverse budgets, all predecessors of3d-5, or all coalescing branches.",
            "Convergence of the entire coordinate family or a least-source exclusion for every final exit.",
            "Exclusion of arbitrary least counterexamples, nontrivial positive cycles, divergence or the full Collatz conjecture.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(root.join(f)))).collect()),
    };
    save(out.join("verification.json"), &record);
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), fresh_builds: fresh, reused_builds: reused, threads, counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
