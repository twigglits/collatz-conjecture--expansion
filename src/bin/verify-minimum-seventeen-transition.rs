//! Audits the transition into variable negative-seventeen blocks: fresh Lean builds of the thirty-nine
//! files behind it (after authenticating the prior phase-cover record; dependencies that authenticate
//! against that record may be reused from `--cache`), exact replays of bridges, exit choices, complete
//! weighted meeting paths, modular-only pure exponents and larger short-tail coordinates. Kernel proofs,
//! complete finite paths, coordinate-only checks and modular-only checks keep separate scopes. It
//! reproduces the output of the Python script `verify_minimum_seventeen_transition.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;
#[path = "../minimum_seventeen_transition.rs"]
mod minimum_seventeen_transition;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use minimum_seventeen_transition::{CYCLE, bridges, complete_word};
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

const SELF_PATH: &str = "src/bin/verify-minimum-seventeen-transition.rs";
const HELPERS: [&str; 2] = ["src/minimum_inverse_locality.rs", "src/minimum_ladder_block_exit.rs"];
const OUT_DIR: &str = "results/minimum-seventeen-transition";
const PRIOR: &str = "results/minimum-phase-cover/verification.json";
const SOURCE: &str = "lean/MinimumSeventeenTransition.lean";
const NOTE: &str = "docs/MINIMUM-SEVENTEEN-TRANSITION.md";
const THEOREMS: [&str; 19] = [
    "bridge_33", "bridge_1702", "bridge_fifteen", "bridge_clocks", "base_profiles", "source_bounds",
    "source_prefixes", "base_three_sources", "cycle_lift", "three_sources", "even_exit_profiles",
    "odd_exit_profiles", "scalar_cover", "weighted_escape", "weighted_not_least", "powered_unit",
    "finite_odd_targets", "lifted_exponents", "unbounded_pure_escape",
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

fn is_odd(x: &BigInt) -> bool {
    x.magnitude().bit(0)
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
fn inverse_mod(x: &BigInt, m: &BigInt) -> BigInt {
    let mut inv = BigInt::one();
    while modulo(&(x * &inv), m) != BigInt::one() {
        inv = modulo(&(&inv * (int(2) - x * &inv)), m);
    }
    inv
}

/// Python's `divmod(x, 1 << e)` for nonnegative `x`.
fn divmod_pow2(x: &BigInt, e: u64) -> (BigInt, BigInt) {
    let q = x >> usize::try_from(e).expect("shift fits");
    let r = x - (&q << usize::try_from(e).expect("shift fits"));
    (q, r)
}

/// Python's `divmod(x, m)` for nonnegative `x` and positive `m`.
fn divmod(x: &BigInt, m: &BigInt) -> (BigInt, BigInt) {
    (x / m, x % m)
}

fn v2(n: &BigInt) -> u64 {
    assert!(*n > BigInt::zero());
    n.trailing_zeros().expect("nonzero")
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

fn odd_clock(word: &str) -> u64 {
    u64::try_from(word.len() + word.matches('O').count()).expect("fits")
}

fn repeat(word: &str, n: u64) -> String {
    word.repeat(usize::try_from(n).expect("fits"))
}

fn endpoint(n: &BigInt, t: u64, counts: &mut Counts, key: &str) -> BigInt {
    let mut n = n.clone();
    for _ in 0..t {
        n = step(&n);
        assert!(n > BigInt::zero());
    }
    counts.add(key, t);
    n
}

/// `(kind, ix, s, t, k)` of the exit choice for `a` modulo 64 (Python's `local_choice`).
fn local_choice(a: &BigInt) -> (&'static str, usize, u64, u64, u64) {
    let residue = small(&modulo(a, &int(64)));
    if residue == 13 {
        return ("even", 0, 8, 13, 0);
    }
    assert!(residue == 61);
    let b: BigInt = (a * 729 - 149) / 32;
    assert!(b == ((a - 61) / 64) * 1458 + 1385);
    let k = v2(&(&b + 1));
    let q: BigInt = (&b + 1) >> usize::try_from(k).expect("fits");
    let g = (if k % 2 == 0 { 1 } else { 3 } * small(&modulo(&q, &int(4)))) % 4;
    if g == 3 {
        return ("double_odd", 0, 2 * k + 10, 2 * k + 15, k);
    }
    assert!(g == 1);
    ("adjacent_odd", 1, 2 * k + 19, 2 * k + 14, k)
}

fn local_pair(a: &BigInt, counts: &mut Counts) -> (&'static str, usize, u64, u64, u64, BigInt) {
    let (kind, ix, s, t, k) = local_choice(a);
    let n: BigInt = a * 72 - 17;
    let p: BigInt = if ix == 0 { a * 81 - 17 } else { a * 64 - 17 };
    let (left, right) = (ordinary(&p, s), ordinary(&n, t));
    assert!(left == paired(&p, s) && right == paired(&n, t));
    assert!(left.last() == right.last());
    counts.add("local_pairs", 1);
    counts.add("local_ordinary_steps", s + t);
    (kind, ix, s, t, k, left.last().unwrap().clone())
}

#[derive(Serialize)]
struct Generic {
    bridge_q_interval: [u64; 2],
    additional_q: [&'static str; 2],
    bridge_words: Vec<String>,
    cycle_word: &'static str,
    scalar_v_interval: [u64; 2],
    scalar_branches: Counts,
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let words = bridges();
    let specs = [(shl(12), 33u64, 19u64, pow(3, 7)), (shl(24), 1702, 35, pow(3, 11)), (shl(51), 100442350, 69, pow(3, 18))];
    let qs: Vec<BigInt> = (1..257u64).map(int).chain([pow(2, 128) + 1, pow(3, 128) + 7]).collect();
    for q in &qs {
        for ((a, b, t, e), word) in specs.iter().zip(&words) {
            let n: BigInt = a * q - int(*b);
            let expected: BigInt = e * q - 17;
            let path = ordinary(&n, *t);
            assert!(path == paired(&n, *t) && *path.last().unwrap() == expected);
            assert!(shortcut(&n, word, counts) == expected);
            assert!(inverse(&expected, &reversed(word), counts) == n);
            counts.add("bridge_paths", 1);
            counts.add("bridge_ordinary_steps", *t);
        }
    }
    let mut branches = Counts::default();
    for v in 0..2048u64 {
        for e in [13u64, 61] {
            let (kind, ..) = local_pair(&int(64 * v + e), counts);
            branches.add(kind, 1);
        }
    }
    for c in (1..64u64).step_by(2) {
        for e in [13u64, 61] {
            let solutions = (0..64u64).filter(|h| c * h % 64 == e).count();
            assert!(solutions == 1);
            counts.add("odd_target_permutations", 1);
        }
    }
    for d in 0..5u64 {
        for v in (1..16u64).step_by(2) {
            for h in 0..17u64 {
                let base = int(1) + int(64 * d * v);
                let u: BigInt = if d == 0 {
                    int(h * v)
                } else {
                    let (u, rem) = divmod(&(base.pow(u32::try_from(h).unwrap()) - 1), &int(64 * d));
                    assert!(rem.is_zero());
                    u
                };
                assert!(base.pow(u32::try_from(h).unwrap()) == int(1) + int(64 * d) * &u && small(&modulo(&u, &int(64))) == h * v % 64);
                counts.add("powered_unit_examples", 1);
            }
        }
    }
    Generic {
        bridge_q_interval: [1, 256],
        additional_q: ["2**128+1", "3**128+7"],
        bridge_words: words,
        cycle_word: CYCLE,
        scalar_v_interval: [0, 2047],
        scalar_branches: branches,
        scope: "Finite bridge and exit replays, odd multiplier permutations, and exact power identities supplement separate universal kernel proofs.",
    }
}

fn weight(big_r: u64, r: u64, e: u64, offset: u64) -> BigInt {
    let m = 57 + 11 * r;
    let modulus = shl(m + 6);
    let unit = inverse_mod(&modpow(&int(3), &int(33 + 7 * r), &int(64)), &int(64));
    let u0 = int(e) * unit % 64;
    let inv = inverse_mod(&modpow(&int(9), &int(big_r), &modulus), &modulus);
    let mut w = modulo(&((shl(m) * u0 - 7) * inv), &modulus);
    w += int(offset) * &modulus;
    assert!(w > BigInt::zero());
    w
}

fn long_weight(big_r: u64, r: u64, k: u64, g: u64) -> BigInt {
    let m = 57 + 11 * r;
    let unit_modulus = shl(k + 7);
    let q0 = int(g) * inverse_mod(&modpow(&int(3), &int(k), &int(4)), &int(4)) % 4;
    let denominator = inverse_mod(&(int(729) * modpow(&int(3), &int(33 + 7 * r), &unit_modulus)), &unit_modulus);
    let u0 = modulo(&((int(117) + shl(k + 5) * q0) * denominator), &unit_modulus);
    let modulus = shl(m) * &unit_modulus;
    let inv = inverse_mod(&modpow(&int(9), &int(big_r), &modulus), &modulus);
    let w = modulo(&((shl(m) * u0 - 7) * inv), &modulus);
    let (u, rem) = divmod_pow2(&(pow(9, big_r) * &w + 7), m);
    let a: BigInt = pow(3, 33 + 7 * r) * u;
    assert!(rem.is_zero() && small(&modulo(&a, &int(64))) == 61);
    let b: BigInt = (&a * 729 - 149) / 32;
    assert!(v2(&(&b + 1)) == k);
    let q: BigInt = (&b + 1) >> usize::try_from(k).expect("fits");
    assert!(small(&modpow(&int(3), &int(k), &int(4))) * small(&modulo(&q, &int(4))) % 4 == g);
    w
}

/// `(N, candidates, a, clocks, ends, words, X)` of Python's `coordinates`.
type Coordinates = (BigInt, [BigInt; 2], BigInt, [u64; 3], [BigInt; 3], [String; 3], BigInt);

fn coordinates(big_r: u64, w: &BigInt, r: u64) -> Coordinates {
    assert!(big_r >= 14 && *w > BigInt::zero());
    let x: BigInt = pow(9, big_r) * w;
    let (u, rem) = divmod_pow2(&(&x + 7), 57 + 11 * r);
    assert!(rem.is_zero() && u > BigInt::zero());
    let a: BigInt = pow(3, 33 + 7 * r) * &u;
    let residue = small(&modulo(&a, &int(64)));
    assert!((residue == 13 || residue == 61) && is_odd(&u));
    let n: BigInt = (shl(3 * big_r) * 4) * w - 5;
    let candidates = [shl(2 * big_r + 5) * w - 1, shl(2 * big_r + 15) * w - 1];
    assert!(candidates.iter().all(|p| *p > BigInt::zero() && *p < n));
    let clocks = [5 * big_r + 91 + 18 * r, 4 * big_r + 99 + 18 * r, 4 * big_r + 99 + 18 * r];
    let ends = [&a * 72 - 17, &a * 81 - 17, &a * 64 - 17];
    let b = bridges();
    let words = [
        repeat("OOE", big_r) + &b[0] + &repeat(CYCLE, r + 4),
        repeat("O", 2 * big_r + 5) + &b[1] + &repeat(CYCLE, r + 3),
        repeat("O", 2 * big_r + 15) + &b[2] + &repeat(CYCLE, r),
    ];
    assert!(words.iter().zip(clocks).all(|(word, t)| odd_clock(word) == t));
    (n, candidates, a, clocks, ends, words, x)
}

#[derive(Serialize)]
struct Row {
    #[serde(rename = "R")]
    r_big: u64,
    r: u64,
    weight_bits: u64,
    exit_residue: u64,
    branch: &'static str,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    late_odd_block: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
}

fn full_pair(big_r: u64, w: &BigInt, r: u64, counts: &mut Counts) -> Row {
    let (n, candidates, a, clocks, ends, words, _x) = coordinates(big_r, w, r);
    let (kind, ix, s, t, k, target) = local_pair(&a, counts);
    let p = &candidates[ix];
    let (nclock, pclock) = (clocks[0] + t, clocks[ix + 1] + s);
    assert!(endpoint(&n, nclock, counts, "complete_N_ordinary_steps") == target);
    assert!(endpoint(p, pclock, counts, "complete_P_ordinary_steps") == target);
    let (nl, nt) = complete_word(&ends[0], t);
    let (pl, pt) = complete_word(&ends[ix + 1], s);
    assert!(nt == pt && pt == target);
    let (nw, pw) = (words[0].clone() + &nl, words[ix + 1].clone() + &pl);
    assert!(odd_clock(&nw) == nclock && odd_clock(&pw) == pclock);
    let from_n = shortcut(&n, &nw, counts);
    let from_p = shortcut(p, &pw, counts);
    assert!(from_n == from_p && from_p == target);
    assert!(inverse(&target, &reversed(&nw), counts) == n);
    assert!(inverse(&target, &reversed(&pw), counts) == *p);
    // Also replay the unselected third source through its entire prescribed path.
    let j = 1 - ix;
    let other = &candidates[j];
    assert!(endpoint(other, clocks[j + 1], counts, "other_source_ordinary_steps") == ends[j + 1]);
    assert!(shortcut(other, &words[j + 1], counts) == ends[j + 1]);
    assert!(inverse(&ends[j + 1], &reversed(&words[j + 1]), counts) == *other);
    counts.add("complete_pairs", 1);
    Row {
        r_big: big_r,
        r,
        weight_bits: bits(w),
        exit_residue: small(&modulo(&a, &int(64))),
        branch: kind,
        n_bits: bits(&n),
        p_bits: bits(p),
        late_odd_block: k,
        n_clock: nclock,
        p_clock: pclock,
    }
}

#[derive(Serialize, Default)]
struct Maxima {
    #[serde(rename = "R")]
    r_big: u64,
    r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    weight_bits: u64,
    late_odd_block: u64,
}

#[derive(Serialize)]
struct Complete {
    distinct_pairs: usize,
    branches: Counts,
    maxima: Maxima,
    large_rows: Vec<Row>,
    #[serde(rename = "regular_R_interval")]
    regular_r_big_interval: [u64; 2],
    regular_r_interval: [u64; 2],
    #[serde(rename = "additional_R")]
    additional_r_big: [u64; 3],
    additional_r: [u64; 5],
    long_odd_r: [u64; 3],
    long_odd_k_interval: [u64; 2],
    additional_long_k: [u64; 5],
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut cases: BTreeSet<(u64, u64, BigInt)> = BTreeSet::new();
    for big_r in 14..25u64 {
        for r in 0..17u64 {
            for e in [13u64, 61] {
                cases.insert((big_r, r, weight(big_r, r, e, 0)));
            }
        }
    }
    for big_r in [128u64, 1024, 16384] {
        for r in [0u64, 7, 32] {
            for e in [13u64, 61] {
                cases.insert((big_r, r, weight(big_r, r, e, 1)));
            }
        }
    }
    for r in [64u64, 128, 512, 1024, 4096] {
        for big_r in [14u64, 17] {
            for e in [13u64, 61] {
                cases.insert((big_r, r, weight(big_r, r, e, 0)));
            }
        }
    }
    for r in [0u64, 3, 32] {
        for k in (1..33u64).chain([64, 128, 512, 1024, 4096]) {
            for g in [1u64, 3] {
                cases.insert((14, r, long_weight(14, r, k, g)));
            }
        }
    }
    let mut maxima = Maxima::default();
    let mut branches = Counts::default();
    let mut rows = Vec::new();
    for (big_r, r, w) in &cases {
        let row = full_pair(*big_r, w, *r, counts);
        branches.add(row.branch, 1);
        maxima.r_big = maxima.r_big.max(row.r_big);
        maxima.r = maxima.r.max(row.r);
        maxima.n_bits = maxima.n_bits.max(row.n_bits);
        maxima.p_bits = maxima.p_bits.max(row.p_bits);
        maxima.weight_bits = maxima.weight_bits.max(row.weight_bits);
        maxima.late_odd_block = maxima.late_odd_block.max(row.late_odd_block);
        if *big_r > 1024 || *r >= 512 || row.late_odd_block >= 512 {
            rows.push(row);
        }
    }
    assert!(["even", "double_odd", "adjacent_odd"].iter().all(|b| branches.get(b) > 0));
    Complete {
        distinct_pairs: cases.len(),
        branches,
        maxima,
        large_rows: rows,
        regular_r_big_interval: [14, 24],
        regular_r_interval: [0, 16],
        additional_r_big: [128, 1024, 16384],
        additional_r: [64, 128, 512, 1024, 4096],
        long_odd_r: [0, 3, 32],
        long_odd_k_interval: [1, 32],
        additional_long_k: [64, 128, 512, 1024, 4096],
        scope: "Both complete meeting paths and the full third source path are independently replayed by ordinary steps, shortcut steps, and inverse guards. These are weighted sources, not huge pure exponent materializations.",
    }
}

/// Python's `modular_lift(j)`: the exponent with `9**A + 7 = 0 mod 2**(j+3)`, found without building `9**A`.
fn modular_lift(j: u64) -> BigInt {
    let modulus = shl(j + 3);
    let (mut a, mut z, mut power) = (BigInt::zero(), BigInt::one(), modulo(&int(9), &modulus));
    for k in 0..j {
        let shifted: BigInt = (&z + 7) >> usize::try_from(k + 3).expect("fits");
        if shifted.magnitude().bit(0) {
            a += shl(k);
            z = modulo(&(&z * &power), &modulus);
        }
        assert!(modulo(&(&z + 7), &shl(k + 4)).is_zero());
        power = modulo(&(&power * &power), &modulus);
    }
    assert!(a < shl(j) && modulo(&(modpow(&int(9), &a, &modulus) + 7), &modulus).is_zero());
    a
}

#[derive(Serialize)]
struct ModularRow {
    r: u64,
    e: u64,
    #[serde(rename = "B_bits")]
    b_bits: u64,
    #[serde(rename = "R_bits")]
    r_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    r_interval: [u64; 2],
    additional_r: [u64; 3],
    bounds: [&'static str; 3],
    large_rows: Vec<ModularRow>,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    let mut rows = Vec::new();
    for r in (0..65u64).chain([128, 256, 1024]) {
        let m = 57 + 11 * r;
        let (d, t) = (shl(m), shl(m - 3));
        let modulus = &d * 64;
        let a = modular_lift(m + 3);
        let base = modpow(&int(9), &a, &modulus);
        assert!(modulo(&(&base + 7), &modulus).is_zero() && small(&modulo(&base, &int(64))) == 57);
        let top = modpow(&int(9), &t, &modulus);
        let (v, rem) = divmod(&(&top - 1), &d);
        assert!(rem.is_zero() && is_odd(&v));
        let unit3 = modpow(&int(3), &int(33 + 7 * r), &int(64));
        let coefficient = modulo(&(int(57) * &unit3 * &v), &int(64));
        for e in [13u64, 61] {
            let h0 = int(e) * inverse_mod(&coefficient, &int(64)) % 64;
            for b in [BigInt::zero(), shl(r) + 17, shl(r + 128)] {
                let h: BigInt = &h0 + (&b + 14) * 64;
                let big_r: BigInt = &a + &t * h;
                assert!(big_r > b && big_r >= int(14));
                let (u_mod, rem) = divmod(&(modpow(&int(9), &big_r, &modulus) + 7), &d);
                assert!(rem.is_zero());
                assert!(small(&modulo(&(&unit3 * &u_mod), &int(64))) == e && is_odd(&u_mod));
                counts.add("modular_pure_exponents", 1);
                if r >= 128 {
                    rows.push(ModularRow { r, e, b_bits: bits(&b), r_bits: bits(&big_r) });
                }
            }
        }
    }
    // Small exact exponent lifts independently test the modular implementation.
    for j in 0..10u64 {
        let a = modular_lift(j);
        assert!(modulo(&(modpow(&int(9), &a, &shl(j + 3)) + 7), &shl(j + 3)).is_zero());
        counts.add("small_exact_lifts", 1);
    }
    Modular {
        r_interval: [0, 64],
        additional_r: [128, 256, 1024],
        bounds: ["0", "2**r+17", "2**(r+128)"],
        large_rows: rows,
        scope: "Pure exponents and their congruences are checked with modular powers only. Their enormous 9**R, positive starting values, quotients, and full trajectories are not materialized. Existence and exclusion for every r and bound are separate kernel theorems.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    r_big: u64,
    r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    branch: &'static str,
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
        for (r, e) in [(0u64, 13u64), (16, 61)] {
            let w = weight(big_r, r, e, 0);
            let (n, candidates, a, _clocks, ends, _words, x) = coordinates(big_r, &w, r);
            let (kind, ix, ..) = local_pair(&a, counts);
            // Only tails beginning after the growing ladder/Mersenne prefixes.
            let starts = [&x * 4 - 5, &x * 243 - 1, &x * 14348907 - 1];
            let tail_clocks = [91 + 18 * r, 89 + 18 * r, 69 + 18 * r];
            for ((start, steps), expected) in starts.iter().zip(tail_clocks).zip(&ends) {
                assert!(endpoint(start, steps, counts, "larger_transition_tail_steps") == *expected);
            }
            rows.push(Large {
                r_big: big_r,
                r,
                n_bits: bits(&n),
                p_bits: bits(&candidates[ix]),
                branch: kind,
                full_prefixes_replayed: false,
            });
        }
    }
    Larger {
        rows,
        scope: "Exact weighted source and endpoint coordinates are materialized; only the transition and exit tails are replayed. Full growing prefixes are not iterated.",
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
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumSeventeenTransition.{t}")).collect();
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
    kernel_scope: [&'static str; 5],
    cache_policy: &'static str,
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 5],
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
    let directory = env::temp_dir().join(format!("collatz-seventeen-transition-{suffix}"));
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
        eprintln!("usage: verify-minimum-seventeen-transition [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
    assert!(sources.len() == 39 && sources.iter().collect::<BTreeSet<_>>().len() == 39);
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
            "Three positive source paths are proved for every R,w,r,u with w,u positive and 9^R*w+7=2^(57+11r)*u. Their endpoints are 72a-17,81a-17,64a-17 with a=3^(33+7r)*u.",
            "For R>=14 both Mersenne partners are strictly positive and smaller than N=4*8^R*w-5.",
            "Whenever a=13 or61 mod64, at least one partner coalesces with N. The odd exit covers every subsequent odd-block length and either exit residue.",
            "The whole specified weighted class is excluded as least positive counterexamples, without a convergence premise.",
            "For every r, every bound B, and either scalar exit e=13 or61, a pure exponent R>B with R>=14 and a positive unit u satisfying the same identities exists. Its pure source 4*8^R-5 is excluded as least.",
        ],
        cache_policy: "Only dependencies whose source, prior log, object bytes, and compiler version authenticate against the preceding manifest are reused. The authenticated object is copied into an isolated import directory; a missing or mismatched object is rebuilt. Prior reused-build provenance is retained. The new module is always fresh.",
        external_dependency: "Lean 4.33.1 and standard libraries. No external mathematical premise, new installation, or credential access.",
        finite_scope_limit: "Complete finite positive coalescences, larger short-tail coordinates, modular-only pure exponents, and universal kernel theorems have separate scopes.",
        not_proved: [
            "A merger for all scalar residues or exclusion of all quadrupled exponents and weights.",
            "Convergence of every family member or every smaller Mersenne partner.",
            "That any arbitrary least counterexample belongs to a covered source class.",
            "Earliest meetings, optimal inverse costs, or a uniform inverse budget.",
            "Universal cap/residual estimates, nontrivial-cycle exclusion, divergence exclusion, or the full Collatz conjecture.",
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_choice_matches_the_kernel_clocks() {
        assert_eq!(local_choice(&int(13)), ("even", 0, 8, 13, 0));
        assert_eq!(local_choice(&int(61)).0, "double_odd");
    }

    #[test]
    fn modular_lift_solves_its_congruence() {
        for j in [0u64, 1, 5, 9] {
            let a = modular_lift(j);
            assert!(modulo(&(modpow(&int(9), &a, &shl(j + 3)) + 7), &shl(j + 3)).is_zero());
        }
    }

    #[test]
    fn weight_gives_a_coordinate_class() {
        let w = weight(14, 0, 13, 0);
        let (_, _, a, ..) = coordinates(14, &w, 0);
        assert_eq!(small(&modulo(&a, &int(64))), 13);
    }
}
