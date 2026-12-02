//! Audits the contracting adjacent pair and the later d=3 mod 4 merger: fresh Lean builds of the
//! forty-seven files behind it (after authenticating the prior inverse-cone record; dependencies that
//! authenticate against that record may be reused from `--cache`), generic even-valuation and adjacent
//! block checks, complete local exits, complete weighted paths with their inverse trees, and modular
//! pure lifts. It reproduces the output of the Python script `verify_minimum_five_even_exit.py`.

#[path = "../minimum_five_inverse_cone.rs"]
mod minimum_five_inverse_cone;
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

use minimum_five_inverse_cone::forward_check;
use minimum_five_odd_exit::replay_word;
use minimum_five_transition::{FIVE_CYCLE, N_BRIDGE, S_BRIDGE};
use minimum_inverse_locality::{digest, inverse_tree, ordinary, paired, save};
use minimum_ladder_block_exit::Counts;
use minimum_seventeen_fourth::second_bridge;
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

const SELF_PATH: &str = "src/bin/verify-minimum-five-even-exit.rs";
const OUT_DIR: &str = "results/minimum-five-even-exit";
const PRIOR: &str = "results/minimum-five-inverse-cone/verification.json";
const SOURCE: &str = "lean/MinimumFiveEvenExit.lean";
const NOTE: &str = "docs/MINIMUM-FIVE-EVEN-EXIT.md";
const THEOREMS: [&str; 22] = [
    "adjacent_even_step", "adjacent_even_blocks", "even_bridges", "even_exit_meeting",
    "even_opposite_profiles", "fourth_third_profile", "full_even_exit_meeting",
    "even_exit_not_least", "even_branch_residue", "exit_residue",
    "pure_even_exit_lift", "weighted_even_exit_lift", "build_even_escape",
    "pure_even_escape", "weighted_even_escape", "realization_windows",
    "realized_inverse_obstruction", "even_exit_dichotomy",
    "full_even_opposite_profiles", "pure_later_escape",
    "even_valuation_profiles", "three_mod_four_split",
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

/// Python's `exit_unit(k, t, l, g)`: the unit `eps`, the residues `z0` and `y0` and the `target`, after checking them.
fn exit_unit(k: u64, t: u64, l: u64, g: u64) -> (BigInt, BigInt, u64, BigInt) {
    assert!(t >= 1 && l >= 1 && (g == 1 || g == 3));
    let (zm, a, v) = (shl(l + 2), shl(2 * t + 1), shl(2 * t + l + 3));
    let y0 = g * three_unit(l) % 4;
    let inv3 = inverse_pow2(&modpow(&int(3), &int(t), &zm), &zm);
    let z0 = modulo(&((shl(l) * y0 - 1) * inv3), &zm);
    let target: BigInt = &a * &z0 + 3;
    let nine = modpow(&int(9), &int(k + 1), &v);
    let eps = modulo(&(&target * inverse_pow2(&nine, &v)), &v);
    assert!(z0 > BigInt::zero() && z0 < zm && is_odd(&z0) && 0 < y0 && y0 < 4 && y0 % 2 == 1);
    assert!(modulo(&(modpow(&int(3), &int(t), &zm) * &z0 + 1), &zm) == shl(l) * y0);
    assert!(three_unit(l) * y0 % 4 == g);
    assert!(target > BigInt::zero() && target < v && &target % 8 == int(3));
    assert!(eps > BigInt::zero() && eps < v && is_odd(&eps) && modulo(&(nine * &eps), &v) == target);
    (eps, z0, y0, target)
}

/// Python's `weight(R, r, j, k, t, l, g, offset)`.
fn weight(big_r: u64, r: u64, j: u64, k: u64, t: u64, l: u64, g: u64, offset: u64) -> BigInt {
    let (d, e, tt, v) = (shl(57 + 11 * r), shl(9 + 11 * j), shl(3 * k + 4), shl(2 * t + l + 3));
    let m: BigInt = &v * &d * &e * &tt;
    let a = modpow(&int(3), &int(35 + 7 * r), &m);
    let c = modpow(&int(3), &int(6 + 7 * j), &m);
    let (eps, _, _, _) = exit_unit(k, t, l, g);
    let numerator: BigInt = &d * &e * (&tt * &eps + 1) - &c * &d - &c * &a * 7;
    let base: BigInt = &c * &a * modpow(&int(9), &int(big_r), &m);
    let w = modulo(&(numerator * inverse_pow2(&modulo(&base, &m), &m)), &m) + int(offset) * &m;
    assert!(w > BigInt::zero() && is_odd(&w));
    w
}

/// The values of Python's `coordinates(R, r, j, k, t, l, g, w)`: the phase coordinates plus `b`, `v`, `d`, `z` and `y`.
struct Full {
    base: minimum_seventeen_phase::Coordinates,
    b: BigInt,
    d: BigInt,
    z: BigInt,
    y: BigInt,
}

fn coordinates(big_r: u64, r: u64, j: u64, k: u64, t: u64, l: u64, g: u64, w: &BigInt) -> Full {
    let base = base_coordinates(big_r, r, w);
    let (u, rem) = divmod_pow2(&(&base.x + 7), 57 + 11 * r);
    assert!(rem.is_zero() && u > BigInt::zero() && is_odd(&u));
    let (q, rem) = divmod_pow2(&(&base.a * 9 + 1), 9 + 11 * j);
    assert!(rem.is_zero() && q > BigInt::zero() && is_odd(&q));
    let b: BigInt = pow(3, 6 + 7 * j) * q;
    let (v, rem) = divmod_pow2(&(&b - 1), 3 * k + 4);
    assert!(rem.is_zero() && v > BigInt::zero() && is_odd(&v));
    let d: BigInt = pow(9, k + 1) * v;
    let (z, rem) = divmod_pow2(&(&d - 3), 2 * t + 1);
    assert!(rem.is_zero() && z > BigInt::zero() && is_odd(&z) && &d % 8 == int(3));
    let (y, rem) = divmod_pow2(&(pow(3, t) * &z + 1), l);
    assert!(rem.is_zero() && y > BigInt::zero() && is_odd(&y) && BigInt::from(three_unit(l)) * &y % 4 == int(g));
    assert!(BigInt::zero() < base.starts[3] && base.starts[3] < base.starts[0]);
    Full { base, b, d, z, y }
}

/// The values of Python's `local_exit(t, z, l, y, g)`.
struct Local {
    d: BigInt,
    nend: BigInt,
    send: BigInt,
    nw: String,
    sw: String,
}

fn local_exit(t: u64, z: &BigInt, l: u64, y: &BigInt, g: u64) -> Local {
    let d: BigInt = (z << usize::try_from(2 * t + 1).expect("shift fits")) + 3;
    assert!(pow(3, t) * z + 1 == (y << usize::try_from(l).expect("shift fits")) && is_odd(y));
    assert!(BigInt::from(three_unit(l)) * y % 4 == int(g));
    let nw = format!("E{}{}", repeat("EO", t), repeat("O", l));
    let sw = format!("{}E{}", repeat("OE", t + 1), repeat("O", l - 1));
    if g == 1 {
        let target: BigInt = (pow(3, l + 1) * y - 1) >> 2usize;
        return Local { d, nend: target.clone(), send: target, nw: nw + "EE", sw: sw + "EO" };
    }
    let (h, rem) = floor_divmod(&(pow(3, l) * y - 1), &int(4));
    assert!(rem.is_zero() && h > BigInt::zero() && modulo(&h, &int(3)) == int(2));
    Local { d, nend: &h * 9 + 2, send: h, nw: nw + "EO", sw: sw + "EE" }
}

#[derive(Serialize)]
struct Generic {
    regular_t: [u64; 2],
    regular_odd_z: [u64; 2],
    large_t_l: [[u64; 2]; 6],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    for d in (7..16384u64).step_by(4) {
        let n = d - 3;
        let kk = u64::from(n.trailing_zeros());
        let z = n >> kk;
        assert!(kk >= 2 && z > 0 && z % 2 == 1);
        if kk % 2 == 1 {
            let t = kk / 2;
            assert!(t >= 1 && d == 3 + 2 * (1u64 << (2 * t)) * z);
        } else {
            let t = kk / 2 - 1;
            assert!(d == 3 + (1u64 << (2 * (t + 1))) * z);
            let u: BigInt = (pow(3, t + 1) * z + 1) >> 1usize;
            assert!(*ordinary(&int(3 * d - 5), 3 * t + 3).last().unwrap() == u);
            assert!(*ordinary(&int(2 * d - 5), 3 * t + 7).last().unwrap() == &u * 9 - 1);
            counts.add("even_valuation_pairs", 1);
            counts.add("even_valuation_steps", 6 * t + 10);
        }
        counts.add("three_mod_four_splits", 1);
    }
    for t in (0..33u64).chain([128, 1024]) {
        for q in [0u64, 1, 2, 3, 17] {
            for c in [1u64, 2] {
                let (start, end): (BigInt, BigInt) = (pow(4, t) * q + c, pow(3, t) * q + c);
                let p = ordinary(&start, 3 * t);
                assert!(*p.last().unwrap() == end && p == paired(&start, 3 * t));
                counts.add("adjacent_block_paths", 1);
                counts.add("adjacent_block_steps", 3 * t);
            }
        }
    }
    let mut params: Vec<(u64, BigInt, u64, BigInt, u64)> = Vec::new();
    for t in 1..25u64 {
        for z in (1..128u64).step_by(2) {
            let n: BigInt = pow(3, t) * z + 1;
            let l = n.magnitude().trailing_zeros().expect("n is positive");
            let y = &n >> usize::try_from(l).expect("shift fits");
            let ym = u64::try_from(&y % 4).expect("fits");
            params.push((t, int(z), l, y, three_unit(l) * ym % 4));
        }
    }
    for (t, l) in [(1u64, 128u64), (128, 1), (128, 128), (1024, 1024), (4096, 16), (16, 4096)] {
        for g in [1u64, 3] {
            for offset in [0u64, 1] {
                let (_, z0, _, _) = exit_unit(0, t, l, g);
                let z = z0 + shl(l + 2) * offset;
                let (y, rem) = divmod_pow2(&(pow(3, t) * &z + 1), l);
                assert!(rem.is_zero() && is_odd(&y));
                params.push((t, z, l, y, g));
            }
        }
    }
    for (t, z, l, y, g) in &params {
        let (t, l, g) = (*t, *l, *g);
        let Local { d, nend, send, nw, sw } = local_exit(t, z, l, y, g);
        let upper: BigInt = pow(3, t + 1) * z + 2;
        let nc = replay_word(&(&d * 3 - 5), &nw, &nend, counts, "local_N_steps", Some(&[(1 + 3 * t, upper.clone())]), true);
        let sc = replay_word(&(&d * 2 - 5), &sw, &send, counts, "local_S_steps", Some(&[(3 + 3 * t, &upper - 1)]), true);
        assert!(nc == 3 * t + 2 * l + if g == 1 { 3 } else { 4 });
        assert!(sc == 3 * t + 2 * l + if g == 1 { 5 } else { 4 });
        counts.add(if g == 1 { "local_successful_pairs" } else { "local_opposite_pairs" }, 1);
    }
    Generic {
        regular_t: [1, 24],
        regular_odd_z: [1, 127],
        large_t_l: [[1, 128], [128, 1], [128, 128], [1024, 1024], [4096, 16], [16, 4096]],
        scope: "Complete local pairs for both exits, ordinary and paired paths, all prescribed shortcut parities, inverse replay, and the contraction boundary checkpoints.",
    }
}

#[derive(Serialize)]
struct Complete {
    rows: Vec<Fields>,
    maxima: Ordered<u64>,
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut params: Vec<(u64, u64, u64, u64, u64, u64, u64, u64)> = Vec::new();
    for big_r in [14u64, 36] {
        for r in [5u64, 6] {
            for j in [0u64, 1] {
                for k in [0u64, 1] {
                    for t in [1u64, 2, 8] {
                        for l in [1u64, 2, 5] {
                            for g in [1u64, 3] {
                                params.push((big_r, r, j, k, t, l, g, 0));
                            }
                        }
                    }
                }
            }
        }
    }
    for (big_r, r, j, k, t, l) in [
        (4096u64, 5u64, 1u64, 1u64, 128u64, 128u64), (36, 128, 128, 128, 128, 128),
        (36, 5, 1, 1, 4096, 16), (36, 5, 1, 1, 16, 4096), (36, 5, 1, 4096, 4, 4),
    ] {
        for g in [1u64, 3] {
            params.push((big_r, r, j, k, t, l, g, 0));
        }
    }
    for t in [1u64, 4] {
        for l in [1u64, 4] {
            for g in [1u64, 3] {
                params.push((36, 5, 1, 6, t, l, g, 1));
            }
        }
    }
    let (mut rows, mut maxima): (Vec<Fields>, Vec<(String, u64)>) = (Vec::new(), Vec::new());
    for (big_r, r, j, k, t, l, g, offset) in params {
        let w = weight(big_r, r, j, k, t, l, g, offset);
        let Full { base: c, b, d, z, y } = coordinates(big_r, r, j, k, t, l, g, &w);
        let (starts, ends, clocks, words, a) = (&c.starts, &c.ends, c.clocks, &c.words, &c.a);
        let Local { nend: ne, send: se, nw: nw0, sw: sw0, .. } = local_exit(t, &z, l, &y, g);
        let nw = format!("{}{}{}{N_BRIDGE}{}{nw0}", words[0], second_bridge(), repeat(CYCLE, j), repeat(FIVE_CYCLE, k));
        let sw = format!("{}O{}{}{S_BRIDGE}{}{sw0}", words[3], bridges()[0], repeat(CYCLE, j), repeat(FIVE_CYCLE, k));
        let nbase = 5 * big_r + 116 + 18 * r + 18 * j + 5 * k;
        let sbase = 4 * big_r + 125 + 18 * r + 18 * j + 5 * k;
        let upper: BigInt = pow(3, t + 1) * &z + 2;
        let np = [
            (clocks[0], ends[0].clone()),
            (clocks[0] + 16 + 18 * j, &b * 4 - 17),
            (nbase, &d * 3 - 5),
            (nbase + 1 + 3 * t, upper.clone()),
        ];
        let sp = [
            (clocks[3], ends[3].clone()),
            (clocks[3] + 21 + 18 * j, &b * 3 - 17),
            (sbase, &d * 2 - 5),
            (sbase + 3 + 3 * t, &upper - 1),
        ];
        let nc = replay_word(&starts[0], &nw, &ne, counts, "full_N_steps", Some(&np), true);
        let sc = replay_word(&starts[3], &sw, &se, counts, "full_S_steps", Some(&sp), true);
        assert!(nc == nbase + 3 * t + 2 * l + if g == 1 { 3 } else { 4 });
        assert!(sc == sbase + 3 * t + 2 * l + if g == 1 { 5 } else { 4 });
        assert!(if g == 1 { ne == se } else { ne == &se * 9 + 2 });
        counts.add(if g == 1 { "complete_successful_cases" } else { "complete_opposite_cases" }, 1);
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
        let mut budget = None;
        if big_r >= 26 {
            let (h, bud): (BigInt, u64) = ((&d * 3 - 5) >> 1usize, k.min(8));
            assert!(h == pow(4, t) * &z * 3 + 2);
            for (p, e, o) in &inverse_tree(&h, bud) {
                assert!(*p > starts[0]);
                forward_check(p, *e, *o, &h, counts);
            }
            counts.add("weighted_inverse_trees", 1);
            counts.add("weighted_trees_at_full_k_budget", u64::from(bud == k));
            budget = Some(bud);
        }
        let row = Fields(vec![
            ("R", Some(big_r)),
            ("r", Some(r)),
            ("j", Some(j)),
            ("k", Some(k)),
            ("t", Some(t)),
            ("l", Some(l)),
            ("g", Some(g)),
            ("offset", Some(offset)),
            ("weight_bits", Some(bits(&w))),
            ("N_bits", Some(bits(&starts[0]))),
            ("S_bits", Some(bits(&starts[3]))),
            ("d_bits", Some(bits(&d))),
            ("z_bits", Some(bits(&z))),
            ("y_bits", Some(bits(&y))),
            ("N_clock", Some(nc)),
            ("S_clock", Some(sc)),
            ("inverse_budget", budget),
        ]);
        for (key, value) in &row.0 {
            if let Some(value) = *value {
                match maxima.iter_mut().find(|(m, _)| m == key) {
                    Some(slot) => slot.1 = slot.1.max(value),
                    None => maxima.push((key.to_string(), value)),
                }
            }
        }
        rows.push(row);
    }
    Complete {
        rows,
        maxima: Ordered(maxima),
        scope: "Complete weighted N and S paths, four checkpoints each, earlier separated windows and both final exits. At R>=26 inverse trees are complete at min(k,8), not always at k. No earliest-meeting assertion.",
    }
}

#[derive(Serialize)]
struct ModularRow {
    r: u64,
    j: u64,
    k: u64,
    t: u64,
    l: u64,
    g: u64,
    #[serde(rename = "R_bits")]
    r_bits: u64,
    #[serde(rename = "B_bits")]
    b_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    large_rows: Vec<ModularRow>,
    maxima: Ordered<u64>,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    let mut params: Vec<(u64, u64, u64, u64, u64, u64)> = Vec::new();
    for r in [0u64, 5, 6] {
        for (j, k) in [(0u64, 0u64), (1, 1), (2, 2)] {
            for t in [1u64, 2, 8] {
                for l in [1u64, 2, 5] {
                    for g in [1u64, 3] {
                        params.push((r, j, k, t, l, g));
                    }
                }
            }
        }
    }
    for (r, j, k, t, l) in [
        (128u64, 128u64, 128u64, 128u64, 128u64), (5, 1, 4096, 16, 128), (5, 1, 1, 4096, 1024), (5, 1, 1, 16, 8192),
    ] {
        for g in [1u64, 3] {
            params.push((r, j, k, t, l, g));
        }
    }
    let (mut rows, mut exponent_bits, mut modulus_bits) = (Vec::new(), 0u64, 0u64);
    for (r, j, k, t, l, g) in params {
        let (m, kk) = (57 + 11 * r, 9 + 11 * j);
        let (d, e, tt, v) = (shl(m), shl(kk), shl(3 * k + 4), shl(2 * t + l + 3));
        let modulus: BigInt = &d * &e * &tt * &v;
        let a = modpow(&int(3), &int(35 + 7 * r), &modulus);
        let c = pow(3, 6 + 7 * j);
        let (eps, z0, y0, target) = exit_unit(k, t, l, g);
        let ca = modulo(&(&c * &a), &modulus);
        let f: BigInt = &ca * 7 + &d * (&c - &e) + (&v - &eps) * &d * &e * &tt;
        let precision = m + kk + 3 * k + 2 * t + l + 4;
        let seed = affine_seed(precision, &ca, &f);
        for bb in [BigInt::zero(), shl(r + j + k + t + l + 32)] {
            let big_r: BigInt = &seed + shl(precision) * (&bb + 36);
            assert!(big_r > bb && big_r >= int(36));
            let x = modpow(&int(9), &big_r, &modulus);
            assert!(modulo(&(&ca * (&x + 7) + &c * &d), &modulus) == &d * &e * (&tt * &eps + 1));
            let (u, rem) = floor_divmod(&(&x + 7), &d);
            assert!(rem.is_zero() && is_odd(&u));
            let etv: BigInt = &e * &tt * &v;
            let au = modulo(&(modpow(&int(3), &int(35 + 7 * r), &etv) * &u), &etv);
            let (q, rem) = floor_divmod(&(&au + 1), &e);
            assert!(rem.is_zero() && is_odd(&q));
            let tv: BigInt = &tt * &v;
            let b = modulo(&(&c * &q), &tv);
            let (vv, rem) = floor_divmod(&(&b - 1), &tt);
            assert!(rem.is_zero() && vv == eps && is_odd(&vv));
            let dd = modulo(&(modpow(&int(9), &int(k + 1), &v) * &vv), &v);
            assert!(dd == target && &dd % 8 == int(3));
            let (z, rem) = floor_divmod(&(&dd - 3), &shl(2 * t + 1));
            assert!(rem.is_zero() && z == z0 && is_odd(&z));
            let zm = shl(l + 2);
            let ym = modulo(&(modpow(&int(3), &int(t), &zm) * &z + 1), &zm);
            let (y, rem) = floor_divmod(&ym, &shl(l));
            assert!(rem.is_zero() && y == int(y0) && BigInt::from(three_unit(l)) * &y % 4 == int(g));
            counts.add("modular_pure_lifts", 1);
            exponent_bits = exponent_bits.max(bits(&big_r));
            modulus_bits = modulus_bits.max(bits(&modulus));
            if r.max(j).max(k).max(t).max(l) >= 128 {
                rows.push(ModularRow { r, j, k, t, l, g, r_bits: bits(&big_r), b_bits: bits(&bb) });
            }
        }
    }
    Modular {
        large_rows: rows,
        maxima: Ordered(vec![("exponent_bits".to_string(), exponent_bits), ("modulus_bits".to_string(), modulus_bits)]),
        scope: "Both residues and all exact binary valuations are checked with modular powers. No pure starting value or pure trajectory is materialized; the lift itself permits r<5.",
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
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumFiveEvenExit.{t}")).collect();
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
    assert!(sources.len() == 47 && sources.iter().collect::<BTreeSet<_>>().len() == 47);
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
    let directory = env::temp_dir().join(format!("collatz-five-even-exit-{suffix}"));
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
        eprintln!("usage: verify-minimum-five-even-exit [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
    generic_checks: Generic,
    complete_paths: Complete,
    modular_checks: Modular,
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
    kernel_scope: [&'static str; 8],
    cache_policy: &'static str,
    external_dependency: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
}

/// The shared module that stands in for a listed Python script `verify_x.py`, when that module exists.
/// A prior record written by the Rust program lists `src/bin/verify-x.rs` where the Python one
/// listed `verify_x.py`; that entry stands for the same module.
fn stand_in(root: &Path, name: &str) -> String {
    let module = match name.strip_prefix("src/bin/verify-").and_then(|n| n.strip_suffix(".rs")) {
        Some(n) => Some(format!("src/{}.rs", n.replace('-', "_"))),
        None => name.strip_prefix("verify_").and_then(|n| n.strip_suffix(".py")).map(|n| format!("src/{n}.rs")),
    };
    match module {
        Some(m) if root.join(&m).is_file() => m,
        _ => name.to_string(),
    }
}

/// Whether an entry of the prior record names a helper program or module: a Python script in a
/// record written by the Python program; the program's own source or a shared module under
/// `src/` in a record written by the Rust program.
fn is_helper(name: &str) -> bool {
    name.ends_with(".py") || (name.starts_with("src/") && name.ends_with(".rs"))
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
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            generic_checks: generic,
            complete_paths: complete,
            modular_checks: modular,
        },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, NOTE, PRIOR].map(String::from));
    files.extend(hashes.iter().filter(|(n, _)| is_helper(n)).map(|(n, _)| stand_in(&root, n)));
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
            "Adjacent values4^t*q+2 and4^t*q+1 reach3^t*q+2 and3^t*q+1 after3t ordinary steps.",
            "For d=3+2*4^t*z and1+3^t*z=2^l*y, favorable residue3^(l+1)*y=1mod4 merges the two third endpoints. Full source clocks and exclusion of leastness use the known smaller fourth source.",
            "For t>=1 the new branch has d=3mod8 and is disjoint from the earlier d=1mod4 odd-exit family.",
            "For every prescribed positive t,l, both final residues have arbitrarily large pure exponents, and unbounded weights at each fixed R. Positivity and oddness of z,y and all coordinate equations are retained.",
            "For r>=5 and R>=14 the favorable exit excludes the constructed N from leastness; both earlier separated windows remain available at their stated j,k bounds.",
            "For R>=26 all inverse predecessors of the earlier H with e<=k are larger than N. A combined theorem gives arbitrarily large pure sources having this obstruction and a later merger with a smaller source.",
            "Exact odd factorization gives the two exits for every positive odd z at t>=1. The opposite exit yields9h+2,h, not a merger, with full source clock identities.",
            "Every d>3 with d=3mod4 has either the treated odd valuation of d-3 or the even valuation d=3+4^(t+1)*q. The latter has local endpoints u,9u-1 with2u=1+3^(t+1)*q; no merger is asserted.",
        ],
        cache_policy: "Exact compiler, source, prior log and object authentication precedes isolated dependency reuse. The new module is always built freshly.",
        external_dependency: "Lean4.33.1 and standard libraries. No external mathematical premise, installation or credential access in this turn.",
        not_proved: [
            "A merger for the opposite exit, or for the remaining even valuation of d-3 in the d=3mod4 branch.",
            "Earliest meeting, all-time separation, an unbounded-budget inverse minimum, or full family convergence.",
            "Exclusion of arbitrary least counterexamples, nontrivial cycles, divergence, or the full Collatz conjecture.",
        ],
        sha256: Ordered(listed.iter().map(|f| (f.clone(), digest(root.join(f)))).collect()),
    };
    save(out.join("verification.json"), &record);
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The values below were obtained from Python (`import verify_minimum_five_even_exit`) on 2026-12-02.
    #[test]
    fn exit_unit_matches_python() {
        let show = |(e, z, y, t): (BigInt, BigInt, u64, BigInt)| (e.to_string(), z.to_string(), y, t.to_string());
        let want = |e: &str, z: &str, y: u64, t: &str| (e.to_string(), z.to_string(), y, t.to_string());
        assert_eq!(show(exit_unit(0, 1, 1, 1)), want("3", "3", 1, "27"));
        assert_eq!(show(exit_unit(1, 2, 5, 3)), want("2291", "39", 3, "1251"));
        assert_eq!(show(exit_unit(0, 4, 3, 3)), want("2219", "7", 3, "3587"));
    }

    #[test]
    fn weight_matches_python() {
        assert_eq!(weight(14, 5, 0, 0, 1, 1, 1, 0).to_string(), "1056984865337312102946037793193715608393");
        assert_eq!(weight(36, 5, 1, 1, 2, 2, 3, 0).to_string(), "85615509795575555874686761404073309231645273");
    }

    #[test]
    fn local_exit_matches_python() {
        let l = local_exit(1, &int(1), 2, &int(1), 3);
        assert_eq!((l.d, l.nend, l.send, l.nw, l.sw), (int(11), int(20), int(2), "EEOOOEO".to_string(), "OEOEEOEE".to_string()));
        let l = local_exit(1, &int(3), 1, &int(5), 1);
        assert_eq!((l.d, l.nend, l.send, l.nw, l.sw), (int(27), int(11), int(11), "EEOOEE".to_string(), "OEOEEEO".to_string()));
    }
}
