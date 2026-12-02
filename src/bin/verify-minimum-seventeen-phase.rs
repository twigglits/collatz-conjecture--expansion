//! Audits exact binary-phase obstructions for primary and secondary exits: fresh Lean builds of the
//! forty-two files behind it (after authenticating the prior fourth-source record; dependencies that
//! authenticate against that record may be reused from `--cache`), finite phase closure checks, full
//! weighted prefixes, delayed mergers, modular pure lifts, the convergent witness and larger tail-only
//! examples. It reproduces the output of the Python script `verify_minimum_seventeen_phase.py`.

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

use minimum_inverse_locality::{digest, save};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use minimum_seventeen_fourth::{endpoint, full_meeting, second_bridge, weight as merger_weight};
use minimum_seventeen_phase::{coordinates, four_windows, phase_orbit, secondary_window};
use minimum_seventeen_separation::{affine_seed, paired_stream, weight as primary_weight};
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

const SELF_PATH: &str = "src/bin/verify-minimum-seventeen-phase.rs";
const HELPERS: [&str; 5] = [
    "src/minimum_inverse_locality.rs",
    "src/minimum_ladder_block_exit.rs",
    "src/minimum_seventeen_transition.rs",
    "src/minimum_seventeen_separation.rs",
    "src/minimum_seventeen_fourth.rs",
];
const OUT_DIR: &str = "results/minimum-seventeen-phase";
const PRIOR: &str = "results/minimum-seventeen-fourth/verification.json";
const SOURCE: &str = "lean/MinimumSeventeenPhase.lean";
const NOTE: &str = "docs/MINIMUM-SEVENTEEN-PHASE.md";
const THEOREMS: [&str; 22] = [
    "binary_exponent_unique", "exact_phase_step", "phase_track", "phase_separation",
    "finite_phase_sets", "exact_binary_from_divisibility", "fourth_scalar_separation",
    "four_scalar_separation", "four_source_separation", "pure_four_separation",
    "weighted_four_separation", "no_uniform_four_scalar_clock", "secondary_scalar_separation",
    "secondary_source_separation", "odd_binary_inverse", "pure_delayed_merger",
    "weighted_delayed_merger", "pure_secondary_unit_lift", "pure_secondary_separation",
    "weighted_secondary_separation", "no_uniform_secondary_exit_clock",
    "finite_secondary_convergent_witness",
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

/// An object whose keys keep the order given, with `None` written as null.
struct Fields(Vec<(&'static str, Option<u64>)>);

impl Serialize for Fields {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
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

/// Python's `pow(x, -1, m)` for odd `x` and `m` a power of two.
fn inverse_pow2(x: &BigInt, m: &BigInt) -> BigInt {
    let mut inv = BigInt::one();
    while modulo(&(x * &inv), m) != BigInt::one() {
        inv = modulo(&(&inv * (int(2) - x * &inv)), m);
    }
    inv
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

/// Python's `divmod(x, 1 << e)` for nonnegative `x`.
fn divmod_pow2(x: &BigInt, e: u64) -> (BigInt, BigInt) {
    let q = x >> usize::try_from(e).expect("shift fits");
    let r = x - (&q << usize::try_from(e).expect("shift fits"));
    (q, r)
}

/// Python's `inverse_lift(k, c)`: the inverse of the odd `c` modulo `2^(k+1)`, built bit by bit.
fn inverse_lift(k: u64, c: &BigInt) {
    let mut e = BigInt::one();
    let mut q: BigInt = (c - 1) >> 1usize;
    assert!(is_odd(c));
    for bit in 1..=k {
        if is_odd(&q) {
            e += shl(bit);
            q = (&q + c) >> 1usize;
        } else {
            q >>= 1usize;
        }
        assert!(c * &e == 1 + (&q << usize::try_from(bit + 1).expect("shift fits")));
    }
    assert!(BigInt::zero() < e && e < shl(k + 1) && is_odd(&e));
    assert!(modulo(&(c * &e), &shl(k + 1)) == BigInt::one());
}

#[derive(Serialize)]
struct Generic {
    primary_phase_tables: [Vec<(i64, u64)>; 2],
    secondary_phase_tables: [Vec<(i64, u64)>; 2],
    cycle_start_indices: [u64; 4],
    cycle_halving_periods: [u64; 4],
    #[serde(rename = "generic_H_interval")]
    generic_h_interval: [u64; 2],
    #[serde(rename = "additional_H")]
    additional_h: [u64; 3],
    offsets: [u64; 4],
    inverse_k_interval: [u64; 2],
    additional_inverse_k: [u64; 2],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let main = phase_orbit(9, 11, 225).0;
    let fourth = phase_orbit(9, 11, 201).0;
    let exit_main = phase_orbit(1, 3, 13).0;
    let exit_partner = phase_orbit(1, 3, 14).0;
    for (m, l, b, left, right, a, d) in
        [(9i64, 11u64, 13u32, &main, &fourth, 3u64, 4u64), (1, 3, 6, &exit_main, &exit_partner, 2, 0)]
    {
        for states in [left, right] {
            for &(c, h) in states {
                let next = if c & 1 == 1 { (3 * c - m, h) } else { (c >> 1, (h + 1) % l) };
                assert!(m <= c && c < (1i64 << b) && states.contains(&next));
                counts.add("finite_phase_states", 1);
            }
        }
        assert!(left.iter().any(|(c, _)| right.iter().any(|(d2, _)| d2 == c)));
        assert!(left.iter().all(|&(c, h)| right.iter().all(|&(d2, k)| c != d2 || (h + d) % l != (k + a) % l)));
    }
    for h in (0..65u64).chain([128, 512, 4096]) {
        for offset in [0u64, 1, 2, 17] {
            let modulus = shl(h + 13);
            let a: BigInt = modulo(&(-inverse_pow2(&int(9), &modulus)), &modulus) + int(offset) * &modulus;
            four_windows(&a, h, counts);
            let b: BigInt = 1 + int(2 * offset + 1) * shl(h + 6);
            secondary_window(&b, h, counts);
            counts.add("generic_primary_secondary_pairs", 1);
        }
    }
    for k in (0..129u64).chain([512, 1024]) {
        for c in (1..66u64).step_by(2).map(int).chain([pow(3, 128), pow(3, 1024)]) {
            inverse_lift(k, &c);
            counts.add("odd_inverse_checks", 1);
        }
    }
    Generic {
        primary_phase_tables: [main, fourth],
        secondary_phase_tables: [exit_main, exit_partner],
        cycle_start_indices: [0, 13, 5, 0],
        cycle_halving_periods: [11, 11, 3, 3],
        generic_h_interval: [0, 64],
        additional_h: [128, 512, 4096],
        offsets: [0, 1, 2, 17],
        inverse_k_interval: [0, 128],
        additional_inverse_k: [512, 1024],
        scope: "Finite phase closure and nonresonance checks, actual scalar windows, and binary inverses independently supplement universal kernel proofs.",
    }
}

/// Python's `unit_weight(R, r, j, H, offset)`.
fn unit_weight(big_r: u64, r: u64, j: u64, h: u64, offset: u64) -> BigInt {
    let (m, k, l) = (57 + 11 * r, 9 + 11 * j, h + 6);
    let (d, e, v) = (shl(m), shl(k), shl(l));
    let modulus: BigInt = &d * &e * &v;
    let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
    let eps = inverse_pow2(&modpow(&int(3), &int(6 + 7 * j), &v), &v);
    let x = modpow(&int(9), &int(big_r), &modulus);
    let numerator: BigInt = &d * &e * &eps - &a * 7 - &d;
    let w = modulo(&(numerator * inverse_pow2(&(&a * x), &modulus)), &modulus) + int(offset) * &modulus;
    assert!(w > BigInt::zero() && is_odd(&w));
    w
}

/// Python's `full_case`: replays the four full source paths for weight `w` (with the secondary exits when `j` is given) and the separated windows; returns the row of sizes and clocks.
fn full_case(big_r: u64, r: u64, h: u64, w: &BigInt, counts: &mut Counts, j: Option<u64>) -> Fields {
    let c = coordinates(big_r, r, w);
    let (starts, mut ends, mut clocks, mut words, a) = (c.starts, c.ends, c.clocks, c.words, c.a);
    let (primary_ends, primary_clocks) = (ends.clone(), clocks);
    let mut b = None;
    if let Some(j) = j {
        let (q, rem) = divmod_pow2(&(&a * 9 + 1), 9 + 11 * j);
        assert!(rem.is_zero() && q > BigInt::zero() && is_odd(&q));
        let bb: BigInt = pow(3, 6 + 7 * j) * q;
        assert!(modulo(&(&bb - 1), &shl(h + 6)).is_zero());
        ends[0] = &bb * 4 - 17;
        ends[3] = &bb * 3 - 17;
        clocks[0] += 16 + 18 * j;
        clocks[3] += 21 + 18 * j;
        words[0] += &(second_bridge() + &repeat(CYCLE, j));
        words[3] += &("O".to_string() + &bridges()[0] + &repeat(CYCLE, j));
        b = Some(bb);
    }
    for i in 0..4 {
        let checkpoints = [(primary_clocks[i], primary_ends[i].clone())];
        assert!(word_clock(&words[i]) == clocks[i]);
        assert!(endpoint(&starts[i], clocks[i], counts, "full_source_steps", Some(&checkpoints)) == ends[i]);
        assert!(shortcut(&starts[i], &words[i], counts) == ends[i]);
        assert!(inverse(&ends[i], &reversed(&words[i]), counts) == starts[i]);
    }
    match (&b, j) {
        (None, _) => {
            four_windows(&a, h, counts);
            counts.add("complete_primary_cases", 1);
        }
        (Some(b), Some(j)) => {
            secondary_window(b, h, counts);
            if j > 0 {
                four_windows(&a, 11 * j - 4, counts);
                counts.add("secondary_cases_with_primary_separation", 1);
            }
            counts.add("complete_secondary_cases", 1);
        }
        _ => unreachable!(),
    }
    Fields(vec![
        ("R", Some(big_r)),
        ("r", Some(r)),
        ("j", j),
        ("H", Some(h)),
        ("weight_bits", Some(bits(w))),
        ("N_bits", Some(bits(&starts[0]))),
        ("S_bits", Some(bits(&starts[3]))),
        ("a_bits", Some(bits(&a))),
        ("b_bits", b.as_ref().map(bits)),
        ("N_clock", Some(clocks[0])),
        ("S_clock", Some(clocks[3])),
        ("primary_horizon", match j {
            None => Some(h),
            Some(0) => None,
            Some(j) => Some(11 * j - 4),
        }),
    ])
}

#[derive(Serialize)]
struct Complete {
    primary_cases: usize,
    secondary_cases: usize,
    maxima: Ordered<u64>,
    large_rows: Vec<Fields>,
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut primary: BTreeSet<(u64, u64, u64)> = BTreeSet::new();
    let mut secondary: BTreeSet<(u64, u64, u64, u64)> = BTreeSet::new();
    for big_r in 14..22u64 {
        for r in 5..11u64 {
            for h in [0u64, 1, 2, 4, 8, 16, 32, 64, 128] {
                primary.insert((big_r, r, h));
            }
        }
    }
    for big_r in [128u64, 1024, 16384] {
        for r in [5u64, 9] {
            for h in [32u64, 256] {
                primary.insert((big_r, r, h));
            }
        }
    }
    for r in [128u64, 512, 4096] {
        for h in [32u64, 256] {
            primary.insert((14, r, h));
        }
    }
    for h in [512u64, 1024, 4096, 16384] {
        for r in [5u64, 9] {
            primary.insert((14, r, h));
        }
    }
    for big_r in 14..19u64 {
        for r in 5..9u64 {
            for j in 0..5u64 {
                for h in [0u64, 1, 4, 16, 64] {
                    secondary.insert((big_r, r, j, h));
                }
            }
        }
    }
    for j in [128u64, 512, 4096] {
        secondary.insert((14, 5, j, 32));
    }
    for h in [128u64, 512, 4096, 16384] {
        secondary.insert((14, 5, 1, h));
    }
    for big_r in [128u64, 1024, 16384] {
        secondary.insert((big_r, 5, 1, 32));
    }
    for r in [128u64, 512, 4096] {
        secondary.insert((14, r, 1, 32));
    }
    let mut rows = Vec::new();
    for &(big_r, r, h) in &primary {
        rows.push(full_case(big_r, r, h, &primary_weight(big_r, r, h + 1, 0), counts, None));
    }
    for &(big_r, r, j, h) in &secondary {
        rows.push(full_case(big_r, r, h, &unit_weight(big_r, r, j, h, 0), counts, Some(j)));
    }
    let mut maxima: Vec<(String, u64)> = Vec::new();
    for row in &rows {
        for &(key, value) in &row.0 {
            let Some(value) = value else { continue };
            match maxima.iter_mut().find(|(k, _)| k == key) {
                Some(slot) => slot.1 = slot.1.max(value),
                None => maxima.push((key.to_string(), value)),
            }
        }
    }
    let value = |row: &Fields, key: &str| row.0.iter().find(|(k, _)| *k == key).and_then(|(_, v)| *v);
    let large_rows = rows
        .into_iter()
        .filter(|r| {
            value(r, "R") >= Some(16384) || value(r, "r") >= Some(512) || value(r, "H") >= Some(512)
                || value(r, "j").unwrap_or(0) >= 512
        })
        .collect();
    Complete {
        primary_cases: primary.len(),
        secondary_cases: secondary.len(),
        maxima: Ordered(maxima),
        large_rows,
        scope: "All four full source paths are replayed by ordinary, shortcut and inverse operations. Secondary cases continue N,S to their secondary endpoints and verify q odd. Both types check all pairs of window times by disjoint exact phase signatures. Small windows also compare actual value sets.",
    }
}

#[derive(Serialize)]
struct Delayed {
    rows: Vec<Fields>,
    scope: &'static str,
}

fn delayed_checks(counts: &mut Counts) -> Delayed {
    let mut rows = Vec::new();
    for (big_r, r, j) in [(14u64, 5u64, 1u64), (14, 5, 128), (14, 512, 16), (16384, 5, 16)] {
        let w = merger_weight(big_r, r, j, 0);
        let row = full_meeting(big_r, r, j, &w, counts);
        let c = coordinates(big_r, r, &w);
        let h = 11 * j - 4;
        four_windows(&c.a, h, counts);
        assert!(26 + 18 * j > h);
        let mut fields = row.fields().to_vec();
        fields.push(("all_four_primary_horizon", Some(h)));
        rows.push(Fields(fields));
        counts.add("delayed_merger_cases", 1);
    }
    Delayed {
        rows,
        scope: "Full N,S meetings and old-partner prefixes are independently replayed, while all three partners have primary exit windows disjoint from the main window. These examples refute an interpretation of window separation as eventual noncoalescence.",
    }
}

#[derive(Serialize)]
struct ModularRow {
    r: u64,
    j: u64,
    #[serde(rename = "H")]
    h: u64,
    #[serde(rename = "R_bits")]
    r_bits: u64,
    #[serde(rename = "B_bits")]
    b_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    regular_r_interval: [u64; 2],
    regular_j_interval: [u64; 2],
    #[serde(rename = "regular_H")]
    regular_h: [u64; 5],
    additional_coordinates: [[u64; 3]; 3],
    large_rows: Vec<ModularRow>,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    let mut params: Vec<(u64, u64, u64)> = Vec::new();
    for r in 5..9u64 {
        for j in 0..5u64 {
            for h in [0u64, 1, 8, 32, 128] {
                params.push((r, j, h));
            }
        }
    }
    params.extend([(128, 128, 128), (512, 1, 0), (5, 512, 4096)]);
    let mut rows = Vec::new();
    for (r, j, h) in params {
        let (m, k, l) = (57 + 11 * r, 9 + 11 * j, h + 6);
        let (d, e, v) = (shl(m), shl(k), shl(l));
        let modulus: BigInt = &d * &e * &v;
        let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
        let eps = inverse_pow2(&modpow(&int(3), &int(6 + 7 * j), &v), &v);
        let f: BigInt = &a * 7 + &d + (&v - &eps) * &d * &e;
        let precision = m + k + h + 3;
        let seed = affine_seed(precision, &a, &f);
        for b in [BigInt::zero(), shl(r + j + h + 32)] {
            let big_r: BigInt = &seed + shl(precision) * (&b + 14);
            assert!(big_r > b && big_r >= int(14));
            let x = modpow(&int(9), &big_r, &modulus);
            assert!(modulo(&(&a * (&x + 7) + &d), &modulus) == &d * &e * &eps);
            let t: BigInt = &x + 7;
            let (u_mod, rem): (BigInt, BigInt) = (&t / &d, &t % &d);
            assert!(rem.is_zero());
            let ev: BigInt = &e * &v;
            let a_mod = modpow(&int(3), &int(33 + 7 * r), &ev) * u_mod % &ev;
            let t: BigInt = &a_mod * 9 + 1;
            let (q_mod, rem): (BigInt, BigInt) = (&t / &e, &t % &e);
            assert!(rem.is_zero() && modulo(&q_mod, &v) == eps && is_odd(&q_mod));
            assert!(modulo(&(modpow(&int(3), &int(6 + 7 * j), &v) * &q_mod), &v) == BigInt::one());
            counts.add("modular_secondary_pure_lifts", 1);
            if r >= 128 || j >= 128 || h >= 4096 {
                rows.push(ModularRow { r, j, h, r_bits: bits(&big_r), b_bits: bits(&b) });
            }
        }
    }
    Modular {
        regular_r_interval: [5, 8],
        regular_j_interval: [0, 4],
        regular_h: [0, 1, 8, 32, 128],
        additional_coordinates: [[128, 128, 128], [512, 1, 0], [5, 512, 4096]],
        large_rows: rows,
        scope: "Pure exponent coordinates and normalized secondary units are checked using modular powers. Enormous pure sources and complete trajectories are not materialized.",
    }
}

#[derive(Serialize)]
struct Witness {
    #[serde(rename = "R")]
    big_r: u64,
    r: u64,
    j: u64,
    #[serde(rename = "H")]
    h: u64,
    weight: String,
    unit: String,
    q: String,
    source_bits: Vec<u64>,
    first_arrival_clocks: [u64; 4],
    scope: &'static str,
}

fn witness_checks(root: &Path, counts: &mut Counts) -> Witness {
    let (big_r, r, j, h) = (14u64, 5u64, 1u64, 128u64);
    let w = unit_weight(big_r, r, j, h, 0);
    let c = coordinates(big_r, r, &w);
    let u: BigInt = (&c.x + 7) >> usize::try_from(57 + 11 * r).expect("shift fits");
    let q: BigInt = (&c.a * 9 + 1) >> usize::try_from(9 + 11 * j).expect("shift fits");
    let source = read_text(&root.join(SOURCE));
    for (name, value) in [("phaseWitnessWeight", &w), ("phaseWitnessUnit", &u), ("phaseWitnessExit", &q)] {
        assert!(source.contains(&format!("def {name} : Nat := {value}")));
    }
    let arrivals = [2683u64, 3675, 2682, 2680];
    for (start, t) in c.starts.iter().zip(arrivals) {
        let mut n = start.clone();
        let mut other = paired_stream(&n);
        for s in 0..=t {
            assert!(n == other.next().expect("endless"));
            assert!((n == BigInt::one()) == (s == t));
            if s != t {
                n = if is_odd(&n) { &n * 3 + 1 } else { n >> 1usize };
            }
        }
        counts.add("convergent_witness_steps", t);
    }
    four_windows(&c.a, 7, counts);
    secondary_window(&(pow(3, 6 + 7 * j) * &q), h, counts);
    Witness {
        big_r,
        r,
        j,
        h,
        weight: w.to_string(),
        unit: u.to_string(),
        q: q.to_string(),
        source_bits: c.starts.iter().map(bits).collect(),
        first_arrival_clocks: arrivals,
        scope: "The kernel certifies positive coordinates, odd exit, secondary separation condition and all four arrivals at one. Python also checks first-arrival minimality and both separated windows.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    big_r: u64,
    r: u64,
    j: u64,
    #[serde(rename = "H")]
    h: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "S_bits")]
    s_bits: u64,
    full_growing_prefixes_replayed: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<Large>,
    scope: &'static str,
}

fn larger_coordinates(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for big_r in [65536u64, 1048576] {
        let r = 5u64;
        for (j, h) in [(1u64, 32u64), (16, 128)] {
            let w = unit_weight(big_r, r, j, h, 0);
            let c = coordinates(big_r, r, &w);
            let (q, rem) = divmod_pow2(&(&c.a * 9 + 1), 9 + 11 * j);
            assert!(rem.is_zero() && is_odd(&q));
            let b: BigInt = pow(3, 6 + 7 * j) * q;
            let starts = [&c.x * 4 - 5, &c.x * 243 - 1, &c.x * 14348907 - 1, &c.x * 1594323 - 1];
            let clocks = [91 + 18 * r, 89 + 18 * r, 69 + 18 * r, 164 + 18 * (r - 5)];
            for ((n, t), expected) in starts.iter().zip(clocks).zip(&c.ends) {
                assert!(endpoint(n, t, counts, "larger_transition_steps", None) == *expected);
            }
            assert!(endpoint(&c.ends[0], 16 + 18 * j, counts, "larger_secondary_steps", None) == &b * 4 - 17);
            assert!(endpoint(&c.ends[3], 21 + 18 * j, counts, "larger_secondary_steps", None) == &b * 3 - 17);
            four_windows(&c.a, 11 * j - 4, counts);
            secondary_window(&b, h, counts);
            rows.push(Large {
                big_r,
                r,
                j,
                h,
                n_bits: bits(&c.starts[0]),
                s_bits: bits(&c.starts[3]),
                full_growing_prefixes_replayed: false,
            });
        }
    }
    Larger {
        rows,
        scope: "Exact weighted coordinates, four transition tails, two secondary tails and both separated windows are checked. Full growing prefixes are not iterated.",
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
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumSeventeenPhase.{t}")).collect();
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
    assert!(sources.len() == 42 && sources.iter().collect::<BTreeSet<_>>().len() == 42);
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
    complete_paths: Complete,
    delayed_checks: Delayed,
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
    kernel_scope: [&'static str; 6],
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
    let directory = env::temp_dir().join(format!("collatz-seventeen-phase-{suffix}"));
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
        eprintln!("usage: verify-minimum-seventeen-phase [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
    let complete = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let delayed = delayed_checks(&mut counts);
    println!("Independent replay passed: delayed_checks");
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
            delayed_checks: delayed,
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
            "Exact binary exponents and finite halving-phase tables separate paths whose reference cycles can overlap. The generic proof uses an odd scale and all pairs of clocks in a finite window.",
            "For a>0 and 2^(H+13) dividing 9a+1, all three scalar partners 81a-17,64a-17,48a-17 have windows disjoint from 72a-17 through every pair of ordinary clocks at most H.",
            "For every r>=5,H and exponent bound there are pure transition exponents with all four primary windows separated. Weights beyond every bound exist at every fixed R>=14,r>=5.",
            "For b>=6 and 2^(H+6) dividing b-1, the windows from 3b-17 and 4b-17 are separated through every pair of clocks at most H.",
            "For every fixed r>=5,j,H and exponent bound, pure sources realize the secondary separation with q positive odd in 9a+1=2^(9+11j)*q. Weights beyond every bound exist at fixed R>=14. Thus the secondary delay is not an unremoved power of two in q.",
            "Arbitrarily large pure exponents and fixed-prefix weights also realize the earlier successful secondary unit23 merger together with arbitrarily long four-source primary separation.",
        ],
        cache_policy: "Exact compiler, source, prior log and object authentication precedes dependency reuse. Objects are copied into an isolated import directory; mismatches are rebuilt and nested prior provenance is retained. The new module is always freshly built.",
        external_dependency: "Lean4.33.1 and standard libraries; no external mathematical premise, new installation or credential access.",
        finite_scope_limit: "Full weighted prefixes, delayed full meetings, exact phase signatures, modular-only pure exponents and larger tail-only cases are distinct. Primary checks replay the main window twice, in the old three-source check and in the new two-source phase check; their state counts are not a count of distinct visits. No quadratic enumeration of all time pairs is claimed.",
        not_proved: [
            "Separation for all time, failure of eventual coalescence or a divergent orbit.",
            "A merger for every normalized secondary unit or every transition source.",
            "A uniform source-size bound on meeting clocks or a successful unrestricted variable-clock cover.",
            "Convergence of all family members, exclusion of arbitrary least counterexamples, nontrivial cycles, divergence or the full Collatz conjecture.",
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
