//! Audits variable odd-block exits and their complementary residual pair: fresh Lean builds of the
//! forty-four files behind it (after authenticating the prior negative-five transition record;
//! dependencies that authenticate against that record may be reused from `--cache`), finite generic
//! bridges and local exits, complete weighted paths, modular pure lifts and larger tail-only cases.
//! It reproduces the output of the Python script `verify_minimum_five_odd_exit.py`.

#[path = "../minimum_five_odd_exit.rs"]
mod minimum_five_odd_exit;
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

use minimum_five_odd_exit::replay_word;
use minimum_five_transition::{FIVE_CYCLE, N_BRIDGE, S_BRIDGE};
use minimum_inverse_locality::{digest, ordinary, paired, save};
use minimum_ladder_block_exit::Counts;
use minimum_seventeen_fourth::{endpoint, second_bridge};
use minimum_seventeen_phase::{coordinates as base_coordinates, four_windows, secondary_window};
use minimum_seventeen_separation::affine_seed;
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

const SELF_PATH: &str = "src/bin/verify-minimum-five-odd-exit.rs";
const HELPERS: [&str; 7] = [
    "src/minimum_inverse_locality.rs",
    "src/minimum_ladder_block_exit.rs",
    "src/minimum_seventeen_transition.rs",
    "src/minimum_seventeen_separation.rs",
    "src/minimum_seventeen_fourth.rs",
    "src/minimum_seventeen_phase.rs",
    "src/minimum_five_transition.rs",
];
const OUT_DIR: &str = "results/minimum-five-odd-exit";
const PRIOR: &str = "results/minimum-five-transition/verification.json";
const SOURCE: &str = "lean/MinimumFiveOddExit.lean";
const NOTE: &str = "docs/MINIMUM-FIVE-ODD-EXIT.md";
const THEOREMS: [&str; 20] = [
    "adjacent_bridges",
    "odd_exit_meeting",
    "opposite_exit_meeting",
    "full_odd_exit_meeting",
    "odd_exit_not_least",
    "pure_residue_lift",
    "binary_target",
    "pure_odd_exit_lift",
    "weighted_odd_exit_lift",
    "exit_growth_bound",
    "companion_above_source",
    "exit_units_odd",
    "realization_windows",
    "build_odd_escape",
    "pure_odd_escape",
    "weighted_odd_escape",
    "full_opposite_meeting",
    "odd_exit_dichotomy",
    "least_odd_exit_constraint",
    "opposite_exit_profiles",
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

fn repeat(word: &str, n: u64) -> String {
    word.repeat(usize::try_from(n).expect("fits"))
}

/// Python's `divmod(x, 1 << e)` for nonnegative `x`.
fn divmod_pow2(x: &BigInt, e: u64) -> (BigInt, BigInt) {
    let q = x >> usize::try_from(e).expect("shift fits");
    let r = x - (&q << usize::try_from(e).expect("shift fits"));
    (q, r)
}


/// Python's `divmod(x, m)` for positive `m` (floor division).
fn floor_divmod(x: &BigInt, m: &BigInt) -> (BigInt, BigInt) {
    let r = modulo(x, m);
    ((x - &r) / m, r)
}

/// `3^(l+1)` modulo 4 (it is its own inverse there).
fn three_unit(l: u64) -> u64 {
    if l % 2 == 0 { 3 } else { 1 }
}

/// Python's `exit_unit(k, l, g)`: the unit `eps`, the residue `z0` and the `target` modulo `2^(l+3)`, after checking them.
fn exit_unit(k: u64, l: u64, g: u64) -> (BigInt, u64, BigInt) {
    assert!(g == 1 || g == 3);
    let (v, dd) = (shl(l + 3), shl(l + 1));
    let z0 = g * three_unit(l) % 4;
    let target: BigInt = &dd * z0 + 1;
    let nine = modpow(&int(9), &int(k + 1), &v);
    let eps = modulo(&(&target * inverse_pow2(&nine, &v)), &v);
    assert!(eps > BigInt::zero() && eps < v && is_odd(&eps));
    assert!(0 < z0 && z0 < 4 && z0 % 2 == 1 && three_unit(l) * z0 % 4 == g);
    assert!(modulo(&(nine * &eps), &v) == target);
    (eps, z0, target)
}

/// Python's `weight(R, r, j, k, l, g, offset)`.
fn weight(big_r: u64, r: u64, j: u64, k: u64, l: u64, g: u64, offset: u64) -> BigInt {
    let (d, e, t, v) = (shl(57 + 11 * r), shl(9 + 11 * j), shl(3 * k + 4), shl(l + 3));
    let m: BigInt = &v * &d * &e * &t;
    let a = modpow(&int(3), &int(35 + 7 * r), &m);
    let c = modpow(&int(3), &int(6 + 7 * j), &m);
    let (eps, _, _) = exit_unit(k, l, g);
    let numerator: BigInt = &d * &e * (&t * &eps + 1) - &c * &d - &c * &a * 7;
    let base: BigInt = &c * &a * modpow(&int(9), &int(big_r), &m);
    let w = modulo(&(numerator * inverse_pow2(&modulo(&base, &m), &m)), &m) + int(offset) * &m;
    assert!(w > BigInt::zero() && is_odd(&w));
    w
}

/// The values of Python's `coordinates(R, r, j, k, l, g, w)`: the phase coordinates plus `b`, `v`, `d` and `z`.
struct Full {
    base: minimum_seventeen_phase::Coordinates,
    b: BigInt,
    d: BigInt,
    z: BigInt,
}

/// Python's `coordinates(R, r, j, k, l, g, w)`, after checking the unit conditions.
fn coordinates(big_r: u64, r: u64, j: u64, k: u64, l: u64, g: u64, w: &BigInt) -> Full {
    let base = base_coordinates(big_r, r, w);
    let (u, rem) = divmod_pow2(&(&base.x + 7), 57 + 11 * r);
    assert!(rem.is_zero() && u > BigInt::zero() && is_odd(&u));
    let (q, rem) = divmod_pow2(&(&base.a * 9 + 1), 9 + 11 * j);
    assert!(rem.is_zero() && q > BigInt::zero() && is_odd(&q));
    let b: BigInt = pow(3, 6 + 7 * j) * q;
    let (v, rem) = divmod_pow2(&(&b - 1), 3 * k + 4);
    assert!(rem.is_zero() && v > BigInt::zero() && is_odd(&v));
    let d: BigInt = pow(9, k + 1) * v;
    let (z, rem) = divmod_pow2(&(&d - 1), l + 1);
    assert!(rem.is_zero() && z > BigInt::zero() && is_odd(&z));
    assert!(BigInt::from(three_unit(l)) * &z % 4 == int(g));
    assert!(&d * 3 >= shl(3 * big_r) * 5 * w && &d * 3 - 4 > base.starts[0]);
    Full { base, b, d, z }
}

/// The values of Python's `local_exit(l, z, g)`.
struct Local {
    d: BigInt,
    nend: BigInt,
    send: BigInt,
    nw: String,
    sw: String,
    tw: Option<String>,
}

fn local_exit(l: u64, z: &BigInt, g: u64) -> Local {
    assert!(l >= 1 && *z > BigInt::zero() && is_odd(z) && BigInt::from(three_unit(l)) * z % 4 == int(g));
    let d: BigInt = shl(l + 1) * z + 1;
    if g == 1 {
        let target: BigInt = (pow(3, l + 1) * z - 1) / 4;
        return Local {
            d,
            nend: target.clone(),
            send: target,
            nw: format!("E{}EE", repeat("O", l)),
            sw: format!("OEE{}EO", repeat("O", l - 1)),
            tw: None,
        };
    }
    let (h, rem) = floor_divmod(&(pow(3, l) * z - 1), &int(4));
    assert!(rem.is_zero() && h > BigInt::zero() && modulo(&h, &int(3)) == int(2));
    Local {
        d,
        nend: &h * 9 + 2,
        send: h,
        nw: format!("E{}EO", repeat("O", l)),
        sw: format!("OEE{}EE", repeat("O", l - 1)),
        tw: Some(format!("{}EE", repeat("O", l + 1))),
    }
}

#[derive(Serialize)]
struct Generic {
    bridge_l_interval: [u64; 2],
    additional_bridge_l: [u64; 2],
    bridge_z: [u64; 5],
    local_l_interval: [u64; 2],
    local_odd_z_interval: [u64; 2],
    additional_local_l: [u64; 3],
    additional_local_z: [u64; 4],
    binary_target_h_interval: [u64; 2],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    for l in (0..65u64).chain([128, 1024]) {
        for z in [1u64, 2, 3, 5, 17] {
            let d: BigInt = shl(l + 1) * z + 1;
            let a: BigInt = (shl(l) * (3 * z)) - 1;
            let n3: BigInt = &d * 3 - 5;
            assert!(ordinary(&n3, 1) == paired(&n3, 1));
            assert!(endpoint(&n3, 1, counts, "bridge_steps", None) == a);
            let n2: BigInt = &d * 2 - 5;
            assert!(ordinary(&n2, 3) == paired(&n2, 3));
            assert!(endpoint(&n2, 3, counts, "bridge_steps", None) == &a - 1);
            counts.add("bridge_pairs", 1);
        }
    }
    let mut params: Vec<(u64, u64)> = Vec::new();
    for l in 1..65u64 {
        for z in (1..128u64).step_by(2) {
            params.push((l, z));
        }
    }
    for l in [128u64, 1024, 4096] {
        for z in [1u64, 3, 17, 31] {
            params.push((l, z));
        }
    }
    for (l, z) in params {
        let zz = int(z);
        let g = three_unit(l) * z % 4;
        let Local { d, nend, send, nw, sw, tw } = local_exit(l, &zz, g);
        let nc = replay_word(&(&d * 3 - 5), &nw, &nend, counts, "local_N_steps", None, true);
        let sc = replay_word(&(&d * 2 - 5), &sw, &send, counts, "local_S_steps", None, true);
        if g == 1 {
            assert!(nend == send && (nc, sc) == (2 * l + 3, 2 * l + 5));
            counts.add("local_successful_pairs", 1);
        } else {
            assert!(nc == sc && sc == 2 * l + 4 && nend == &send * 9 + 2);
            let tc = replay_word(&(&d * 3 - 4), &tw.expect("opposite exit has a companion"), &nend, counts, "local_companion_steps", None, true);
            assert!(tc == 2 * l + 4);
            counts.add("local_opposite_pairs", 1);
        }
    }
    for h in 0..5u64 {
        let m = 1u64 << (h + 1);
        for c in (1..m).step_by(2) {
            for g in (1..m).step_by(2) {
                let inv = (1..m).find(|e| c * e % m == 1).expect("odd units are invertible");
                let eps = g * inv % m;
                assert!(0 < eps && eps < m && eps % 2 == 1 && c * eps % m == g);
                counts.add("binary_target_cases", 1);
            }
        }
    }
    Generic {
        bridge_l_interval: [0, 64],
        additional_bridge_l: [128, 1024],
        bridge_z: [1, 2, 3, 5, 17],
        local_l_interval: [1, 64],
        local_odd_z_interval: [1, 127],
        additional_local_l: [128, 1024, 4096],
        additional_local_z: [1, 3, 17, 31],
        binary_target_h_interval: [0, 4],
        scope: "Both residue exits, the complementary larger companion, and the residual pair 9h+2,h are independently replayed with ordinary, paired, shortcut and inverse operations.",
    }
}

/// Python's `complete_case`: replays the full `N` and `S` paths from the weight `w` to their final exits, the companion, the older partners and the separated windows; returns the row of sizes and clocks.
fn complete_case(big_r: u64, r: u64, j: u64, k: u64, l: u64, g: u64, w: &BigInt, counts: &mut Counts) -> Fields {
    let Full { base: c, b, d, z } = coordinates(big_r, r, j, k, l, g, w);
    let (starts, ends, clocks, words, a) = (&c.starts, &c.ends, c.clocks, &c.words, &c.a);
    let Local { d: d2, nend, send, nw: nw0, sw: sw0, tw } = local_exit(l, &z, g);
    assert!(d2 == d);
    let nw = format!("{}{}{}{N_BRIDGE}{}{nw0}", words[0], second_bridge(), repeat(CYCLE, j), repeat(FIVE_CYCLE, k));
    let sw = format!("{}O{}{}{S_BRIDGE}{}{sw0}", words[3], bridges()[0], repeat(CYCLE, j), repeat(FIVE_CYCLE, k));
    let npoints = [
        (clocks[0], ends[0].clone()),
        (clocks[0] + 16 + 18 * j, &b * 4 - 17),
        (clocks[0] + 25 + 18 * j + 5 * k, &d * 3 - 5),
    ];
    let spoints = [
        (clocks[3], ends[3].clone()),
        (clocks[3] + 21 + 18 * j, &b * 3 - 17),
        (clocks[3] + 25 + 18 * j + 5 * k, &d * 2 - 5),
    ];
    let nc = replay_word(&starts[0], &nw, &nend, counts, "full_N_steps", Some(&npoints), false);
    let sc = replay_word(&starts[3], &sw, &send, counts, "full_S_steps", Some(&spoints), false);
    if g == 1 {
        assert!(nc == 5 * big_r + 119 + 18 * r + 18 * j + 5 * k + 2 * l);
        assert!(sc == 4 * big_r + 130 + 18 * r + 18 * j + 5 * k + 2 * l && nend == send);
        counts.add("complete_successful_cases", 1);
    } else {
        assert!(nc == 5 * big_r + 120 + 18 * r + 18 * j + 5 * k + 2 * l);
        assert!(sc == 4 * big_r + 129 + 18 * r + 18 * j + 5 * k + 2 * l && nend == &send * 9 + 2);
        let tc = replay_word(&(&d * 3 - 4), &tw.expect("opposite exit has a companion"), &nend, counts, "full_companion_steps", None, false);
        assert!(tc == 2 * l + 4);
        counts.add("complete_opposite_cases", 1);
    }
    for i in [1usize, 2] {
        assert!(replay_word(&starts[i], &words[i], &ends[i], counts, "older_partner_prefix_steps", None, false) == clocks[i]);
    }
    if j > 0 {
        four_windows(a, 11 * j - 4, counts);
        counts.add("complete_primary_windows", 1);
    }
    if k > 0 {
        secondary_window(&b, 3 * k - 2, counts);
        counts.add("complete_secondary_windows", 1);
    }
    if j > 0 && k > 0 {
        counts.add("complete_both_windows", 1);
    }
    counts.add("complete_four_source_cases", 1);
    Fields(vec![
        ("R", Some(big_r)),
        ("r", Some(r)),
        ("j", Some(j)),
        ("k", Some(k)),
        ("l", Some(l)),
        ("g", Some(g)),
        ("weight_bits", Some(bits(w))),
        ("N_bits", Some(bits(&starts[0]))),
        ("S_bits", Some(bits(&starts[3]))),
        ("a_bits", Some(bits(a))),
        ("b_bits", Some(bits(&b))),
        ("d_bits", Some(bits(&d))),
        ("z_bits", Some(bits(&z))),
        ("N_clock", Some(nc)),
        ("S_clock", Some(sc)),
        ("primary_horizon", (j > 0).then(|| 11 * j - 4)),
        ("secondary_horizon", (k > 0).then(|| 3 * k - 2)),
    ])
}

#[derive(Serialize)]
struct Complete {
    distinct_cases: usize,
    maxima: Ordered<u64>,
    large_rows: Vec<Fields>,
    #[serde(rename = "regular_R_interval")]
    regular_big_r_interval: [u64; 2],
    regular_r: [u64; 2],
    regular_j_k_interval: [u64; 2],
    regular_l_interval: [u64; 2],
    exit_residues: [u64; 2],
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut params: BTreeSet<(u64, u64, u64, u64, u64, u64)> = BTreeSet::new();
    for big_r in 14..17u64 {
        for r in [5u64, 6] {
            for j in 0..3u64 {
                for k in 0..3u64 {
                    for l in 1..9u64 {
                        for g in [1u64, 3] {
                            params.insert((big_r, r, j, k, l, g));
                        }
                    }
                }
            }
        }
    }
    for g in [1u64, 3] {
        for big_r in [128u64, 1024, 16384] {
            params.insert((big_r, 5, 1, 1, 16, g));
        }
        for r in [128u64, 512, 4096] {
            params.insert((14, r, 1, 1, 16, g));
        }
        for j in [128u64, 512, 4096] {
            params.insert((14, 5, j, 1, 16, g));
        }
        for k in [128u64, 512, 4096] {
            params.insert((14, 5, 1, k, 16, g));
        }
        for l in [128u64, 512, 4096] {
            params.insert((14, 5, 1, 1, l, g));
        }
        params.insert((128, 128, 128, 128, 128, g));
    }
    let (mut rows, mut maxima): (Vec<Fields>, Vec<(String, u64)>) = (Vec::new(), Vec::new());
    for &(big_r, r, j, k, l, g) in &params {
        let row = complete_case(big_r, r, j, k, l, g, &weight(big_r, r, j, k, l, g, 0), counts);
        for (key, value) in &row.0 {
            if let Some(value) = *value {
                match maxima.iter_mut().find(|(m, _)| m == key) {
                    Some(slot) => slot.1 = slot.1.max(value),
                    None => maxima.push((key.to_string(), value)),
                }
            }
        }
        if big_r >= 128 || r.max(j).max(k).max(l) >= 128 {
            rows.push(row);
        }
    }
    Complete {
        distinct_cases: params.len(),
        maxima: Ordered(maxima),
        large_rows: rows,
        regular_big_r_interval: [14, 16],
        regular_r: [5, 6],
        regular_j_k_interval: [0, 2],
        regular_l_interval: [1, 8],
        exit_residues: [1, 3],
        scope: "Complete N,S paths reach the successful common value or the complementary residual pair. P,Q have complete primary-prefix replays. Complementary larger companions are replayed to the same N endpoint. Every claimed checkpoint, unit parity, source bound and both available windows are checked.",
    }
}

#[derive(Serialize)]
struct ModularRow {
    r: u64,
    j: u64,
    k: u64,
    l: u64,
    g: u64,
    #[serde(rename = "R_bits")]
    r_bits: u64,
    #[serde(rename = "B_bits")]
    b_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    regular_r: [u64; 3],
    regular_j_k_interval: [u64; 2],
    regular_l_interval: [u64; 2],
    exit_residues: [u64; 2],
    maxima: Ordered<u64>,
    large_rows: Vec<ModularRow>,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    let mut params: Vec<(u64, u64, u64, u64, u64)> = Vec::new();
    for r in [0u64, 5, 6] {
        for j in 0..3u64 {
            for k in 0..3u64 {
                for l in 1..9u64 {
                    for g in [1u64, 3] {
                        params.push((r, j, k, l, g));
                    }
                }
            }
        }
    }
    for (r, j, k, l) in [(128u64, 128u64, 128u64, 128u64), (512, 1, 1, 64), (5, 512, 4096, 1024), (5, 1, 1, 8192)] {
        for g in [1u64, 3] {
            params.push((r, j, k, l, g));
        }
    }
    let (mut rows, mut exponent_bits, mut modulus_bits) = (Vec::new(), 0u64, 0u64);
    for (r, j, k, l, g) in params {
        let (m, kk) = (57 + 11 * r, 9 + 11 * j);
        let (d, e, t, v) = (shl(m), shl(kk), shl(3 * k + 4), shl(l + 3));
        let modulus: BigInt = &d * &e * &t * &v;
        let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
        let c = pow(3, 6 + 7 * j);
        let (eps, z0, target) = exit_unit(k, l, g);
        let ca = modulo(&(&c * &a), &modulus);
        let f: BigInt = &ca * 7 + &d * (&c - &e) + (&v - &eps) * &d * &e * &t;
        assert!(c >= e);
        let precision = m + kk + 3 * k + l + 4;
        let seed = affine_seed(precision, &ca, &f);
        for bb in [BigInt::zero(), shl(r + j + k + l + 32)] {
            let big_r: BigInt = &seed + shl(precision) * (&bb + 14);
            assert!(big_r > bb && big_r >= int(14));
            let x = modpow(&int(9), &big_r, &modulus);
            assert!(modulo(&(&ca * (&x + 7) + &c * &d), &modulus) == &d * &e * (&t * &eps + 1));
            let (u_mod, rem) = floor_divmod(&(&x + 7), &d);
            assert!(rem.is_zero() && is_odd(&u_mod));
            let etv: BigInt = &e * &t * &v;
            let au_mod = modulo(&(modpow(&int(3), &int(35 + 7 * r), &etv) * &u_mod), &etv);
            let (q_mod, rem) = floor_divmod(&(&au_mod + 1), &e);
            assert!(rem.is_zero() && is_odd(&q_mod));
            let tv: BigInt = &t * &v;
            let b_mod = modulo(&(&c * &q_mod), &tv);
            let (v_mod, rem) = floor_divmod(&(&b_mod - 1), &t);
            assert!(rem.is_zero() && v_mod == eps && is_odd(&v_mod));
            let d_mod = modulo(&(modpow(&int(9), &int(k + 1), &v) * &v_mod), &v);
            assert!(d_mod == target);
            let (z_mod, rem) = floor_divmod(&(&d_mod - 1), &shl(l + 1));
            assert!(rem.is_zero() && z_mod == int(z0) && is_odd(&z_mod));
            assert!(BigInt::from(three_unit(l)) * &z_mod % 4 == int(g));
            counts.add("modular_pure_lifts", 1);
            exponent_bits = exponent_bits.max(bits(&big_r));
            modulus_bits = modulus_bits.max(bits(&modulus));
            if r.max(j).max(k).max(l) >= 128 {
                rows.push(ModularRow { r, j, k, l, g, r_bits: bits(&big_r), b_bits: bits(&bb) });
            }
        }
    }
    Modular {
        regular_r: [0, 5, 6],
        regular_j_k_interval: [0, 2],
        regular_l_interval: [1, 8],
        exit_residues: [1, 3],
        maxima: Ordered(vec![("exponent_bits".to_string(), exponent_bits), ("modulus_bits".to_string(), modulus_bits)]),
        large_rows: rows,
        scope: "Both final residues and all four exact odd quotients are checked using modular powers. Pure starting values and full trajectories are not materialized. The lift permits r below the merger threshold.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    big_r: u64,
    r: u64,
    j: u64,
    k: u64,
    l: u64,
    g: u64,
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
        for (j, k, l, g) in [(1u64, 16u64, 128u64, 1u64), (16, 128, 512, 3)] {
            let w = weight(big_r, r, j, k, l, g, 0);
            let Full { base: c, b, d, z } = coordinates(big_r, r, j, k, l, g, &w);
            let starts = [&c.x * 4 - 5, &c.x * 243 - 1, &c.x * 14348907 - 1, &c.x * 1594323 - 1];
            let clocks = [91 + 18 * r, 89 + 18 * r, 69 + 18 * r, 164 + 18 * (r - 5)];
            for ((n, t), expected) in starts.iter().zip(clocks).zip(&c.ends) {
                assert!(endpoint(n, t, counts, "larger_transition_steps", None) == *expected);
            }
            let (b4, b3): (BigInt, BigInt) = (&b * 4 - 17, &b * 3 - 17);
            assert!(endpoint(&c.ends[0], 16 + 18 * j, counts, "larger_secondary_steps", None) == b4);
            assert!(endpoint(&c.ends[3], 21 + 18 * j, counts, "larger_secondary_steps", None) == b3);
            assert!(endpoint(&b4, 9 + 5 * k, counts, "larger_third_steps", None) == &d * 3 - 5);
            assert!(endpoint(&b3, 4 + 5 * k, counts, "larger_third_steps", None) == &d * 2 - 5);
            let Local { nend, send, nw, sw, tw, .. } = local_exit(l, &z, g);
            replay_word(&(&d * 3 - 5), &nw, &nend, counts, "larger_exit_steps", None, false);
            replay_word(&(&d * 2 - 5), &sw, &send, counts, "larger_exit_steps", None, false);
            if g == 3 {
                replay_word(&(&d * 3 - 4), &tw.expect("opposite exit has a companion"), &nend, counts, "larger_companion_steps", None, false);
            }
            four_windows(&c.a, 11 * j - 4, counts);
            secondary_window(&b, 3 * k - 2, counts);
            rows.push(Large {
                big_r,
                r,
                j,
                k,
                l,
                g,
                n_bits: bits(&c.starts[0]),
                s_bits: bits(&c.starts[3]),
                full_growing_prefixes_replayed: false,
            });
        }
    }
    Larger {
        rows,
        scope: "Exact weighted coordinates, four primary tails, both secondary/third tails, both final exits and the two earlier separated windows. Full initial growing prefixes are not replayed.",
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
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumFiveOddExit.{t}")).collect();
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
    assert!(sources.len() == 44 && sources.iter().collect::<BTreeSet<_>>().len() == 44);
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
    modular_checks: Modular,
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
    let directory = env::temp_dir().join(format!("collatz-five-odd-exit-{suffix}"));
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
        eprintln!("usage: verify-minimum-five-odd-exit [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
    let modular = modular_checks(&mut counts);
    println!("Independent replay passed: modular_checks");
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
            "For l>=1,z>0,d=1+2^(l+1)*z and 3^(l+1)*z=1mod4, C^(2l+5)(2d-5)=C^(2l+3)(3d-5). Full N,S clocks are 5R+119+18r+18j+5k+2l and 4R+130+18r+18j+5k+2l.",
            "The positive smaller S excludes N as a least counterexample for R>=14,r>=5. Both earlier separated windows coexist with the later merger under their explicit horizon bounds, at every l>=1.",
            "A general residue lift realizes any positive nonzero residue of v modulo any power 2^(h+1). Both final odd-block residues g=1 and g=3 occur at unbounded pure exponents and unbounded weights at each fixed initial R, for every r,j,k,l.",
            "At the opposite residue, the companion 3d-4 merges with 3d-5 at equal local clocks 2l+4 and with full N at clock5R+120+18r+18j+5k+2l. This companion is strictly larger than N throughout the coordinate family with R>=14,r>=5.",
            "For d>1,d=1mod4, exact odd factorization gives the two final residue alternatives. A least source in these coordinates must take the g=3 branch.",
            "In the opposite branch let 3^l*z=4h+1. At the same local clock2l+4, the third N,S endpoints reach9h+2,h respectively. This is a residual pair, not a merger.",
            "The coordinates force u,q,v odd; the lifts also give positive odd z, so all four binary valuations are exact.",
        ],
        cache_policy: "Exact compiler, source, prior log and object authentication precedes reuse. Copied dependency objects are isolated, provenance is retained, and the new module is always freshly built.",
        external_dependency: "Lean4.33.1 and standard libraries; no external mathematical premise, new installation or credential access.",
        finite_scope_limit: "Generic finite checks, complete weighted paths, pure modular-only lifts and larger tail-only cases have separate scopes. No claim of earliest meeting. Primary phase counts include a repeated main window in the old and new phase checks.",
        not_proved: [
            "A smaller original source for every complementary final exit, or a merger between every residual pair9h+2,h.",
            "A merger for d=3mod4 or every normalized secondary exit.",
            "Convergence of the whole family or of all smaller fourth sources.",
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
