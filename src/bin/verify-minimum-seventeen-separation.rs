//! Audits the separation of the three transition sources on every fixed exit window: fresh Lean builds
//! of the forty files behind it (after authenticating the prior transition record; dependencies that
//! authenticate against that record may be reused from `--cache`), exact replays of separated windows,
//! complete weighted prefixes, modular-only pure lifts, the explicit convergent witness and larger
//! tail-only coordinates. This verifies bounded-window nonmeetings, not eventual noncoalescence. It
//! reproduces the output of the Python script `verify_minimum_seventeen_separation.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;
#[path = "../minimum_seventeen_separation.rs"]
mod minimum_seventeen_separation;
#[path = "../minimum_seventeen_transition.rs"]
mod minimum_seventeen_transition;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use minimum_seventeen_separation::{MODULUS, STARTS, affine_seed, separated_windows, shadow_set, shadows, weight};
use minimum_seventeen_transition::{CYCLE, bridges};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::{Serialize, Serializer, ser::SerializeMap, ser::SerializeSeq};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fmt, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-seventeen-separation.rs";
const HELPERS: [&str; 3] =
    ["src/minimum_inverse_locality.rs", "src/minimum_ladder_block_exit.rs", "src/minimum_seventeen_transition.rs"];
const OUT_DIR: &str = "results/minimum-seventeen-separation";
const PRIOR: &str = "results/minimum-seventeen-transition/verification.json";
const SOURCE: &str = "lean/MinimumSeventeenSeparation.lean";
const NOTE: &str = "docs/MINIMUM-SEVENTEEN-SEPARATION.md";
const THEOREMS: [&str; 14] = [
    "finite_shadow_sets", "shadow_step", "shadow_track", "shadow_separation", "scalar_separation",
    "odd_power_cancel", "unbounded_affine_lift", "pure_shadow_lift", "unbounded_pure_separation",
    "shadow_exit_residue", "weighted_shadow_lift", "weighted_window_separation", "no_uniform_scalar_clock",
    "finite_convergent_witness",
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

fn small(x: &BigInt) -> u64 {
    u64::try_from(x.clone()).expect("fits in 64 bits")
}

/// Python's `x % m` for positive `m`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: &BigInt, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(modulo(base, m).magnitude().modpow(exp.magnitude(), m.magnitude()))
}

/// Python's `divmod(x, 1 << e)` for nonnegative `x`.
fn divmod_pow2(x: &BigInt, e: u64) -> (BigInt, BigInt) {
    let q = x >> usize::try_from(e).expect("shift fits");
    let r = x - (&q << usize::try_from(e).expect("shift fits"));
    (q, r)
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

fn repeat(word: &str, n: u64) -> String {
    word.repeat(usize::try_from(n).expect("fits"))
}

fn endpoint(n: &BigInt, steps: u64, counts: &mut Counts, key: &str) -> BigInt {
    let mut n = n.clone();
    for _ in 0..steps {
        n = step(&n);
        assert!(n > BigInt::zero());
    }
    counts.add(key, steps);
    n
}

#[derive(Serialize)]
struct Generic {
    shadows: Vec<Vec<u64>>,
    cycle_start_indices: [u64; 3],
    #[serde(rename = "H_interval")]
    h_interval: [u64; 2],
    lift_offsets: [u64; 4],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let sets = shadows();
    assert!(sets.iter().map(Vec::len).collect::<Vec<_>>() == [18, 11, 21]);
    assert!(STARTS.iter().map(|c| shadow_set(*c).1).collect::<Vec<_>>() == [0, 6, 19]);
    for s in sets {
        assert!(s.iter().all(|c| (9..MODULUS).contains(c) && s.contains(&minimum_seventeen_separation::shadow_step(*c))));
    }
    assert!(sets[0].iter().all(|c| !sets[1].contains(c)));
    assert!(sets[0].iter().all(|c| !sets[2].contains(c)));
    counts.set("finite_shadow_states", sets.iter().map(|s| u64::try_from(s.len()).unwrap()).sum());
    for h in 0..65u64 {
        let d = shl(h + 12);
        let a0 = modulo(&(-inverse_nine(&d)), &d);
        for offset in [0u64, 1, 2, 17] {
            separated_windows(&(&a0 + &d * offset), h, counts);
            counts.add("generic_scalar_triples", 1);
        }
    }
    Generic {
        shadows: sets.clone(),
        cycle_start_indices: [0, 6, 19],
        h_interval: [0, 64],
        lift_offsets: [0, 1, 2, 17],
        scope: "Finite closure and disjointness tables, plus positive scalar windows. All cross-time nonmeetings in a window follow from disjoint residue sets; small windows also compare sets of the exact integer states.",
    }
}

/// Python's `pow(9, -1, d)` for `d` a power of two.
fn inverse_nine(d: &BigInt) -> BigInt {
    let mut inv = BigInt::one();
    while modulo(&(&inv * 9), d) != BigInt::one() {
        inv = modulo(&(&inv * (int(2) - &inv * 9)), d);
    }
    inv
}

/// `(starts, ends, clocks, words, a, u, X)` of Python's `coordinates`.
type Coordinates = ([BigInt; 3], [BigInt; 3], [u64; 3], [String; 3], BigInt, BigInt, BigInt);

fn coordinates(big_r: u64, r: u64, h: u64, w: &BigInt) -> Coordinates {
    let x: BigInt = pow(9, big_r) * w;
    let (u, rem) = divmod_pow2(&(&x + 7), 57 + 11 * r);
    assert!(rem.is_zero() && u > BigInt::zero());
    let a: BigInt = pow(3, 33 + 7 * r) * &u;
    assert!(modulo(&(&a * 9 + 1), &shl(h + 12)).is_zero() && small(&modulo(&a, &int(64))) == 7 && small(&modulo(&u, &int(2))) == 1);
    let starts = [(shl(3 * big_r) * 4) * w - 5, shl(2 * big_r + 5) * w - 1, shl(2 * big_r + 15) * w - 1];
    assert!(starts[1] > BigInt::zero() && starts[1] < starts[0] && starts[2] > BigInt::zero() && starts[2] < starts[0]);
    let ends = [&a * 72 - 17, &a * 81 - 17, &a * 64 - 17];
    let clocks = [5 * big_r + 91 + 18 * r, 4 * big_r + 99 + 18 * r, 4 * big_r + 99 + 18 * r];
    let b = bridges();
    let words = [
        repeat("OOE", big_r) + &b[0] + &repeat(CYCLE, r + 4),
        repeat("O", 2 * big_r + 5) + &b[1] + &repeat(CYCLE, r + 3),
        repeat("O", 2 * big_r + 15) + &b[2] + &repeat(CYCLE, r),
    ];
    (starts, ends, clocks, words, a, u, x)
}

#[derive(Serialize, Default)]
struct Row {
    #[serde(rename = "R")]
    r_big: u64,
    r: u64,
    #[serde(rename = "H")]
    h: u64,
    weight_bits: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    #[serde(rename = "Q_bits")]
    q_bits: u64,
    scalar_bits: u64,
}

fn complete_case(big_r: u64, r: u64, h: u64, w: &BigInt, counts: &mut Counts) -> Row {
    let (starts, ends, clocks, words, a, _, _) = coordinates(big_r, r, h, w);
    for (((n, end), t), word) in starts.iter().zip(&ends).zip(clocks).zip(&words) {
        assert!(u64::try_from(word.len() + word.matches('O').count()).unwrap() == t);
        assert!(endpoint(n, t, counts, "complete_prefix_ordinary_steps") == *end);
        assert!(shortcut(n, word, counts) == *end);
        assert!(inverse(end, &reversed(word), counts) == *n);
        counts.add("complete_source_prefixes", 1);
    }
    separated_windows(&a, h, counts);
    counts.add("complete_weighted_triples", 1);
    Row {
        r_big: big_r,
        r,
        h,
        weight_bits: bits(w),
        n_bits: bits(&starts[0]),
        p_bits: bits(&starts[1]),
        q_bits: bits(&starts[2]),
        scalar_bits: bits(&a),
    }
}

#[derive(Serialize)]
struct Complete {
    distinct_triples: usize,
    maxima: Row,
    large_rows: Vec<Row>,
    #[serde(rename = "regular_R_interval")]
    regular_r_big_interval: [u64; 2],
    regular_r_interval: [u64; 2],
    #[serde(rename = "regular_H")]
    regular_h: [u64; 9],
    #[serde(rename = "additional_R")]
    additional_r_big: [u64; 3],
    additional_r: [u64; 3],
    #[serde(rename = "additional_H")]
    additional_h: [u64; 5],
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut cases: BTreeSet<(u64, u64, u64, BigInt)> = BTreeSet::new();
    for big_r in 14..21u64 {
        for r in 0..9u64 {
            for h in [0u64, 1, 2, 3, 4, 8, 16, 32, 64] {
                cases.insert((big_r, r, h, weight(big_r, r, h, 0)));
            }
        }
    }
    for big_r in [128u64, 1024, 16384] {
        for r in [0u64, 7] {
            for h in [16u64, 64] {
                cases.insert((big_r, r, h, weight(big_r, r, h, 1)));
            }
        }
    }
    for r in [0u64, 16, 64] {
        for h in [128u64, 512, 1024, 4096, 16384] {
            cases.insert((14, r, h, weight(14, r, h, 0)));
        }
    }
    for r in [512u64, 1024, 4096] {
        for h in [32u64, 128] {
            cases.insert((14, r, h, weight(14, r, h, 0)));
        }
    }
    let mut maxima = Row::default();
    let mut rows = Vec::new();
    for (big_r, r, h, w) in &cases {
        let row = complete_case(*big_r, *r, *h, w, counts);
        maxima.r_big = maxima.r_big.max(row.r_big);
        maxima.r = maxima.r.max(row.r);
        maxima.h = maxima.h.max(row.h);
        maxima.weight_bits = maxima.weight_bits.max(row.weight_bits);
        maxima.n_bits = maxima.n_bits.max(row.n_bits);
        maxima.p_bits = maxima.p_bits.max(row.p_bits);
        maxima.q_bits = maxima.q_bits.max(row.q_bits);
        maxima.scalar_bits = maxima.scalar_bits.max(row.scalar_bits);
        if *big_r >= 16384 || *r >= 512 || *h >= 4096 {
            rows.push(row);
        }
    }
    Complete {
        distinct_triples: cases.len(),
        maxima,
        large_rows: rows,
        regular_r_big_interval: [14, 20],
        regular_r_interval: [0, 8],
        regular_h: [0, 1, 2, 3, 4, 8, 16, 32, 64],
        additional_r_big: [128, 1024, 16384],
        additional_r: [512, 1024, 4096],
        additional_h: [128, 512, 1024, 4096, 16384],
        scope: "All three complete original-source prefixes are replayed by ordinary, shortcut, and inverse operations. Every following window is replayed by two independent ordinary-step implementations, with exact shadow congruences. This establishes no meeting in either pair of exit windows, not absence of earlier or later coalescence.",
    }
}

#[derive(Serialize)]
struct ModularRow {
    r: u64,
    #[serde(rename = "H")]
    h: u64,
    #[serde(rename = "R_bits")]
    r_bits: u64,
    #[serde(rename = "B_bits")]
    b_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    r_interval: [u64; 2],
    #[serde(rename = "H_interval")]
    h_interval: [u64; 2],
    additional_pairs: [[u64; 2]; 3],
    bounds: [&'static str; 2],
    large_rows: Vec<ModularRow>,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    let mut params: Vec<(u64, u64)> = (0..9u64).flat_map(|r| (0..17u64).map(move |h| (r, h))).collect();
    params.extend([(128, 128), (512, 0), (0, 4096)]);
    let mut rows = Vec::new();
    for (r, h) in params {
        let (m, k) = (57 + 11 * r, h + 12);
        let modulus = shl(m + k);
        let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
        let c: BigInt = &a * 7 + shl(m);
        let j = m + h + 9;
        let b = affine_seed(j, &a, &c);
        for bound in [BigInt::zero(), shl(r + h + 32)] {
            let big_r: BigInt = &b + shl(j) * (&bound + 14);
            assert!(big_r > bound && big_r >= int(14));
            let x = modpow(&int(9), &big_r, &modulus);
            assert!(modulo(&(&a * &x + &c), &modulus).is_zero());
            let (u_mod, rem) = divmod_pow2(&(&x + 7), m);
            assert!(rem.is_zero());
            let a_mod = modulo(&(modpow(&int(3), &int(33 + 7 * r), &shl(k)) * u_mod), &shl(k));
            assert!(modulo(&(&a_mod * 9 + 1), &shl(k)).is_zero() && small(&modulo(&a_mod, &int(64))) == 7);
            counts.add("modular_pure_lifts", 1);
            if r >= 128 || h >= 4096 {
                rows.push(ModularRow { r, h, r_bits: bits(&big_r), b_bits: bits(&bound) });
            }
        }
    }
    Modular {
        r_interval: [0, 8],
        h_interval: [0, 16],
        additional_pairs: [[128, 128], [512, 0], [0, 4096]],
        bounds: ["0", "2**(r+H+32)"],
        large_rows: rows,
        scope: "Only exponent coordinates and modular powers are computed for pure sources. Their huge starting integers, quotients, and full trajectories are not materialized. The all-horizon existence and separation statements are kernel theorems.",
    }
}

#[derive(Serialize)]
struct Witness {
    #[serde(rename = "R")]
    r_big: u64,
    r: u64,
    #[serde(rename = "H")]
    h: u64,
    weight: String,
    unit: String,
    sources: Vec<String>,
    first_arrival_clocks: [u64; 3],
    scope: &'static str,
}

fn witness_checks(root: &Path, counts: &mut Counts) -> Witness {
    let (big_r, r, h) = (14u64, 0u64, 128u64);
    let w = weight(big_r, r, h, 0);
    let (starts, _ends, _clocks, _words, a, u, _x) = coordinates(big_r, r, h, &w);
    let source = read_text(&root.join(SOURCE));
    assert!(source.contains(&format!("def witnessWeight : Nat := {w}")));
    assert!(source.contains(&format!("def witnessUnit : Nat := {u}")));
    let arrivals = [1795u64, 1978, 2660];
    for (n, t) in starts.iter().zip(arrivals) {
        let path = ordinary(n, t);
        assert!(path == paired(n, t));
        let (last, earlier) = path.split_last().unwrap();
        assert!(*last == BigInt::one() && !earlier.contains(&BigInt::one()));
        counts.add("convergent_witness_ordinary_steps", t);
    }
    separated_windows(&a, h, counts);
    Witness {
        r_big: big_r,
        r,
        h,
        weight: w.to_string(),
        unit: u.to_string(),
        sources: starts.iter().map(|n| n.to_string()).collect(),
        first_arrival_clocks: arrivals,
        scope: "Lean certifies arrivals at one and the separating coordinate conditions for this explicit triple. Python also checks first-arrival minimality and the separated 129-state exit windows.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    r_big: u64,
    r: u64,
    #[serde(rename = "H")]
    h: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    full_prefixes_replayed: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<Large>,
    scope: &'static str,
}

fn larger_coordinates(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for big_r in [65536u64, 1048576] {
        let (r, h) = (0u64, 32u64);
        let w = weight(big_r, r, h, 0);
        let (starts, ends, _clocks, _words, a, _u, x) = coordinates(big_r, r, h, &w);
        let tails = [&x * 4 - 5, &x * 243 - 1, &x * 14348907 - 1];
        for ((n, t), expected) in tails.iter().zip([91u64, 89, 69]).zip(&ends) {
            assert!(endpoint(n, t, counts, "larger_transition_tail_steps") == *expected);
        }
        separated_windows(&a, h, counts);
        rows.push(Large { r_big: big_r, r, h, n_bits: bits(&starts[0]), full_prefixes_replayed: false });
    }
    Larger {
        rows,
        scope: "Exact weighted source coordinates, short transition tails, and exit windows are checked. The full initial growing prefixes are not iterated.",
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
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumSeventeenSeparation.{t}")).collect();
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
    root: &Path, out: &Path, directory: &Path, prior: &'a Json, sources: &[String], lean: &str, threads: u64,
    cache: Option<&Path>,
) -> (String, Vec<Build<'a>>) {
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
    (version, builds)
}

#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    generic_checks: Generic,
    complete_paths: Complete,
    modular_checks: Modular,
    witness_checks: Witness,
    larger_coordinates: Larger,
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
    let directory = env::temp_dir().join(format!("collatz-seventeen-separation-{suffix}"));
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
        eprintln!("usage: verify-minimum-seventeen-separation [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
    let mut sources: Vec<String> = Vec::new();
    for b in prior.at("builds").list() {
        let s = b.at("source").str().to_string();
        if !sources.contains(&s) {
            sources.push(s);
        }
    }
    sources.push(SOURCE.to_string());
    assert!(sources.len() == 40 && sources.iter().collect::<BTreeSet<_>>().len() == 40);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        build_lean(&root, &out, &directory, &prior, &sources, &lean, threads, cache.as_deref())
    }));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let generic = generic_checks(&mut counts);
    println!("Independent replay passed: generic_checks");
    let complete = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let modular = modular_checks(&mut counts);
    println!("Independent replay passed: modular_checks");
    let witness = witness_checks(&root, &mut counts);
    println!("Independent replay passed: witness_checks");
    let larger = larger_coordinates(&mut counts);
    println!("Independent replay passed: larger_coordinates");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            generic_checks: generic,
            complete_paths: complete,
            modular_checks: modular,
            witness_checks: witness,
            larger_coordinates: larger,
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
        axiom_free_roots: [],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "Three finite shadow sets are closed under c -> 3c-9 for odd c and c/2 for even c. The main set is disjoint from either partner set.",
            "Divisibility by 2*d of 9*n+c transfers under one ordinary Collatz step to divisibility by d of 9*C(n)+shadowStep(c), provided c>=9.",
            "For every H and positive a with 2^(H+12) dividing 9a+1, neither partner 81a-17 or64a-17 meets 72a-17 at any pair of clocks s,t<=H. Such a is7mod64.",
            "For every fixed transition block count r and horizon H, arbitrarily large pure exponents R satisfy the transition identities and this separation of the three exit windows.",
            "For every fixed R>=14,r,H and weight bound B, a weight w>B satisfies the transition identities, both partners are smaller than N, and the exit windows are separated.",
            "There is no uniform scalar meeting-clock bound even at any fixed r.",
            "One explicit R14,r0,H128 weighted triple has its coordinate conditions and all three arrivals at1 kernel certified.",
        ],
        cache_policy: "Dependencies are reused only after compiler, source, prior log and object authentication; exact objects are copied into an isolated import directory. Missing or mismatched entries are rebuilt. Prior reused-build provenance is retained. The new module is always fresh.",
        external_dependency: "Lean4.33.1 and standard libraries; no external mathematical premise, new installation, or credential access.",
        finite_scope_limit: "Full weighted prefixes and finite exit windows, larger tail-only coordinates, modular-only pure exponents, and universal kernel statements are distinct. First-arrival minimality of the witness is Python checked; the kernel certifies arrival.",
        not_proved: [
            "Failure of eventual coalescence, any divergent positive trajectory, or a nontrivial positive cycle.",
            "Separation of all earlier original-source visits or all visits beyond the specified windows.",
            "Impossibility of a cover using unbounded later clocks or additional partner sources.",
            "Exclusion of arbitrary least counterexamples, convergence of the full transition family, or the Collatz conjecture.",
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
