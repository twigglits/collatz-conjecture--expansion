//! Audits the two-partner cover and the weighted doubled/quadrupled exclusions: authenticates the
//! prior doubled-ladder record, builds the thirty-eight Lean files behind it (a dependency object
//! is reused from `--cache` only if its bytes match the prior record), and replays exact local
//! meetings, generic affine bridges, modular-only exponents, complete doubled and quadrupled paths
//! and large short-tail coordinates. Kernel proofs, complete finite paths, coordinate-only checks
//! and modular-only checks keep separate scopes; no general convergence claim is made. It
//! reproduces the output of the Python script `verify_minimum_phase_cover.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-phase-cover.rs";
const MODULE_PATH: &str = "src/minimum_ladder_block_exit.rs";
const HELPER: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-phase-cover";
const PRIOR: &str = "results/minimum-double-ladder/verification.json";
const SOURCE: &str = "lean/MinimumPhaseCover.lean";
const NOTE: &str = "docs/MINIMUM-PHASE-COVER.md";
const THEOREMS: [&str; 19] = [
    "third_partner_even", "two_partner_cover", "two_source_escape",
    "two_source_not_least", "double_source_bounds", "quad_source_bounds",
    "double_coordinates", "quad_coordinates", "double_profiles", "quad_profiles",
    "double_three_paths", "quad_three_paths", "double_residual_escape",
    "quad_residual_escape", "double_residual_not_least", "quad_residual_not_least",
    "finite_phase_periods", "double_exponent_exclusion", "quad_exponent_exclusion",
];

struct Phase {
    name: &'static str,
    modulus: u64,
    residue: u64,
    power: u64,
    period: u64,
    exponent: u64,
    coefficient: u64,
    constant: u64,
    bridge_clocks: [u64; 3],
    bridge_words: [&'static str; 3],
}

const PARAMETERS: [Phase; 2] = [
    Phase { name: "double", modulus: 256, residue: 17, power: 2, period: 32, exponent: 26,
            coefficient: 81, constant: 97, bridge_clocks: [13, 10, 12],
            bridge_words: ["OEEOOEOEE", "EOEOOEE", "EOOEOEOE"] },
    Phase { name: "quad", modulus: 512, residue: 473, power: 4, period: 64, exponent: 35,
            coefficient: 243, constant: 251, bridge_clocks: [16, 14, 16],
            bridge_words: ["OOOOOEEEEEE", "OEEOEOEOO", "OEEOOEOOEO"] },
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

impl Ordered<u64> {
    /// `counter[key] += 1` on a `collections.Counter`.
    fn bump(&mut self, key: &str) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some((_, v)) => *v += 1,
            None => self.0.push((key.to_string(), 1)),
        }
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

/// Python's `divmod(x, m)` for positive `m`.
fn divmod(x: &BigInt, m: &BigInt) -> (BigInt, BigInt) {
    let r = modulo(x, m);
    ((x - &r) / m, r)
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

/// `pow(3, k, 4)`.
fn three_mod4(k: u64) -> u64 {
    if k % 2 == 0 { 1 } else { 3 }
}

fn v2(n: &BigInt) -> u64 {
    assert!(*n > BigInt::zero());
    n.trailing_zeros().expect("nonzero")
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

struct Choice {
    kind: &'static str,
    partner: BigInt,
    s: u64,
    t: u64,
    k: u64,
}

fn choose(b: &BigInt) -> Choice {
    let two: BigInt = b - 2;
    let rem: BigInt = &two % 3;
    assert!(rem.is_zero() && two >= BigInt::zero());
    let a: BigInt = &two / 3;
    let mod4 = small(&(b % 4));
    if mod4 == 0 {
        return Choice { kind: "third_even", partner: a, s: 3, t: 2, k: 0 };
    }
    if mod4 == 2 {
        // One extra common halving completes both shortcut words.
        return Choice { kind: "double_even", partner: b * 2 + 1, s: 4, t: 3, k: 0 };
    }
    let b1: BigInt = b + 1;
    let k = v2(&b1);
    let q: BigInt = &b1 >> usize::try_from(k).expect("shift fits");
    let r = three_mod4(k) * small(&(&q % 4)) % 4;
    if r == 3 {
        return Choice { kind: "double_odd", partner: b * 2 + 1, s: 2 * k + 4, t: 2 * k + 3, k };
    }
    assert!(r == 1);
    Choice { kind: "third_odd", partner: a, s: 2 * k + 3, t: 2 * k + 2, k }
}

fn local_pair(b: &BigInt, counts: &mut Counts) -> (Choice, BigInt) {
    let c = choose(b);
    let (left, right) = (ordinary(&c.partner, c.s), ordinary(b, c.t));
    assert!(left == paired(&c.partner, c.s) && right == paired(b, c.t));
    assert!(left.last() == right.last());
    counts.add("local_pairs", 1);
    counts.add("local_ordinary_steps", c.s + c.t);
    let target = left.last().unwrap().clone();
    (c, target)
}

#[derive(Serialize)]
struct Generic {
    a_interval: [u64; 2],
    branch_counts: Ordered<u64>,
    long_k_interval: [u64; 2],
    additional_long_k: [u64; 3],
    long_odd_units: [u64; 2],
    bridge_u_interval: [u64; 2],
    additional_bridge_u: [&'static str; 2],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let mut branches = Ordered(Vec::new());
    for a in 0..8192u64 {
        let (c, _) = local_pair(&int(3 * a + 2), counts);
        branches.bump(c.kind);
    }
    for k in (1..129u64).chain([512, 1024, 4096]) {
        for q in [3u64, 9] {
            let (c, _) = local_pair(&(shl(k) * q - 1), counts);
            assert!(c.k == k);
            counts.add("generic_long_odd_blocks", 1);
        }
    }
    let profiles: [(u64, u64, u64, u64, u64); 6] = [
        (1536, 541, 13, 243, 86), (2304, 818, 10, 486, 173), (256, 86, 12, 81, 28),
        (18432, 12127, 16, 2187, 1439), (9216, 6061, 14, 4374, 2879), (1024, 669, 16, 729, 479),
    ];
    for u in (0..512u64).map(int).chain([pow(2, 128) + 17, pow(3, 100) + 5]) {
        for (a, b, t, d, e) in profiles {
            let n: BigInt = int(a) * &u + b;
            let path = ordinary(&n, t);
            assert!(path == paired(&n, t) && *path.last().unwrap() == int(d) * &u + e);
            counts.add("generic_bridge_paths", 1);
            counts.add("generic_bridge_steps", t);
        }
    }
    Generic {
        a_interval: [0, 8191],
        branch_counts: branches,
        long_k_interval: [1, 128],
        additional_long_k: [512, 1024, 4096],
        long_odd_units: [3, 9],
        bridge_u_interval: [0, 511],
        additional_bridge_u: ["2**128+17", "3**100+5"],
        scope: "Finite local meetings exercise all four scalar branches and arbitrarily parameterized examples. The universal scalar cover is separately kernel proved. The double-even replay appends one common halving to the kernel base identity.",
    }
}

fn seed(p: &Phase, r: &BigInt) -> BigInt {
    let m = int(p.modulus);
    let w = modulo(&(int(p.residue) * inverse_mod(&modpow(&int(9), r, &m), &m)), &m);
    assert!(w > BigInt::zero() && w.magnitude().bit(0));
    w
}

fn long_weight(p: &Phase, r: u64, k: u64, exit_residue: u64) -> BigInt {
    let shift = if p.name == "double" { 8 } else { 9 };
    let modulus = shl(k + shift + 2);
    let eps = exit_residue * three_mod4(k) % 4;
    let correction: BigInt = int(p.modulus) - p.constant;
    let inv = inverse_mod(&(int(p.coefficient) * pow(9, r)), &modulus);
    let w = modulo(&((shl(k + shift) * eps - correction) * inv), &modulus);
    assert!(w > BigInt::zero() && w.magnitude().bit(0));
    let x: BigInt = pow(9, r) * &w;
    assert!(&x % p.modulus == int(p.residue));
    let (b, rem) = divmod(&(int(p.coefficient) * &x - p.constant), &int(p.modulus));
    assert!(rem.is_zero() && v2(&(&b + 1)) == k);
    assert!(three_mod4(k) * small(&((&b + 1 >> usize::try_from(k).expect("shift fits")) % 4)) % 4 == exit_residue);
    w
}

#[derive(Serialize)]
struct Modular {
    j_interval: [u64; 2],
    h_interval: [u64; 2],
    #[serde(rename = "weighted_R")]
    weighted_r: &'static str,
    #[serde(rename = "pure_R")]
    pure_r: &'static str,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    for p in &PARAMETERS {
        let m = int(p.modulus);
        assert!(modpow(&int(9), &int(p.period), &m).is_one());
        assert!(modpow(&int(9), &int(p.exponent), &m) == int(p.residue));
        for j in 0..129u64 {
            let r: BigInt = shl(j) + 2;
            let w0 = seed(p, &r);
            for h in 0..8u64 {
                let w: BigInt = &w0 + &m * h;
                assert!(modulo(&(modpow(&int(9), &r, &m) * &w), &m) == int(p.residue));
                counts.add("modular_weight_examples", 1);
            }
            let pure_r: BigInt = shl(j) * p.period + p.exponent;
            assert!(modpow(&int(9), &pure_r, &m) == int(p.residue));
            counts.add("modular_pure_examples", 1);
        }
    }
    Modular {
        j_interval: [0, 128],
        h_interval: [0, 7],
        weighted_r: "2**j+2",
        pure_r: "period*2**j+exponent",
        scope: "Only modular powers and exponent/weight coordinates are computed. The enormous full sources are not materialized.",
    }
}

fn endpoint(n: &BigInt, t: u64, counts: &mut Counts, key: &str, growing_prefix: u64) -> BigInt {
    let mut n = n.clone();
    let initial = n.clone();
    for j in 0..t {
        n = step(&n);
        assert!(n > BigInt::zero());
        if j < growing_prefix {
            assert!(n >= initial);
            counts.add("finite_prefix_lower_checks", 1);
        }
    }
    counts.add(key, t);
    n
}

fn complete_word(n: &BigInt, t: u64) -> (String, BigInt) {
    let (mut n, mut t) = (n.clone(), t);
    let mut word = String::new();
    while t > 0 {
        if n.magnitude().bit(0) {
            assert!(t >= 2);
            n = (&n * 3 + 1) >> 1usize;
            word.push('O');
            t -= 2;
        } else {
            n >>= 1usize;
            word.push('E');
            t -= 1;
        }
    }
    (word, n)
}

struct Coordinates {
    n: BigInt,
    candidates: [BigInt; 2],
    b: BigInt,
    a: BigInt,
    clocks: [u64; 3],
    growing: [u64; 3],
    words: [String; 3],
    ends: [BigInt; 3],
}

fn coordinates(p: &Phase, r: u64, w: &BigInt) -> Coordinates {
    let x: BigInt = pow(9, r) * w;
    assert!(&x % p.modulus == int(p.residue));
    let n: BigInt = shl(3 * r) * p.power * w - 5;
    let (b, rem) = divmod(&(int(p.coefficient) * &x - p.constant), &int(p.modulus));
    assert!(rem.is_zero() && &b % 3 == int(2));
    let a: BigInt = (&b - 2) / 3;
    let rr = usize::try_from(r).expect("fits");
    let (candidates, clocks, growing, words, ends);
    if p.name == "double" {
        let (pp, q): (BigInt, BigInt) = (shl(2 * r + 1) * w - 1, shl(3 * (r - 1)) * 3 * w - 5);
        candidates = [pp, q.clone()];
        clocks = [5 * r + 13, 4 * r + 12, 5 * r + 7];
        growing = [5 * r, 4 * r + 2, 5 * (r - 1)];
        words = ["OOE".repeat(rr), "O".repeat(2 * rr + 1), "OOE".repeat(rr - 1)];
        ends = [&x * 2 - 5, &x * 3 - 1, &x / 3 - 5];
        assert!((&n + 5) * 3 == (q + 5) * 16);
    } else {
        let (pp, q): (BigInt, BigInt) = (shl(3 * r) * 2 * w - 5, shl(3 * (r - 1)) * 2 * w - 5);
        assert!(&n + 5 == (&pp + 5) * 2 && &n + 5 == (&q + 5) * 16);
        candidates = [pp, q];
        clocks = [5 * r + 16, 5 * r + 14, 5 * r + 11];
        growing = [5 * r, 5 * r, 5 * (r - 1)];
        words = ["OOE".repeat(rr), "OOE".repeat(rr), "OOE".repeat(rr - 1)];
        ends = [&x * 4 - 5, &x * 2 - 5, (&x / 9) * 2 - 5];
    }
    let zero = BigInt::zero();
    assert!(zero < candidates[0] && candidates[0] < n && zero < candidates[1] && candidates[1] < n && a > zero);
    Coordinates { n, candidates, b, a, clocks, growing, words, ends }
}

#[derive(Serialize)]
struct Row {
    phase: &'static str,
    #[serde(rename = "R")]
    r: u64,
    weight_bits: u64,
    branch: &'static str,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    block_length: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
}

fn full_pair(p: &Phase, r: u64, w: &BigInt, counts: &mut Counts) -> Row {
    let c = coordinates(p, r, w);
    let (ch, target) = local_pair(&c.b, counts);
    let ix = usize::from(!ch.kind.starts_with("double"));
    let big_p = &c.candidates[ix];
    assert!(ch.partner == if ix == 0 { &c.b * 2 + 1 } else { c.a.clone() });
    let (nclock, pclock) = (c.clocks[0] + ch.t, c.clocks[ix + 1] + ch.s);
    assert!(endpoint(&c.n, nclock, counts, "complete_N_ordinary_steps", c.growing[0]) == target);
    assert!(endpoint(big_p, pclock, counts, "complete_P_ordinary_steps", c.growing[ix + 1]) == target);
    let (nl, nt) = complete_word(&c.b, ch.t);
    let (pl, pt) = complete_word(&ch.partner, ch.s);
    assert!(nt == target && pt == target);
    let nw = c.words[0].clone() + p.bridge_words[0] + &nl;
    let pw = c.words[ix + 1].clone() + p.bridge_words[ix + 1] + &pl;
    let odd = |word: &String| u64::try_from(word.len() + word.matches('O').count()).expect("fits");
    assert!(odd(&nw) == nclock);
    assert!(odd(&pw) == pclock);
    let from_n = shortcut(&c.n, &nw, counts);
    let from_p = shortcut(big_p, &pw, counts);
    assert!(from_n == from_p && from_p == target);
    assert!(inverse(&target, &reversed(&nw), counts) == c.n);
    assert!(inverse(&target, &reversed(&pw), counts) == *big_p);
    let expected = [c.b.clone(), &c.b * 2 + 1, c.a.clone()];
    for ((end, clock), expected) in c.ends.iter().zip(p.bridge_clocks).zip(&expected) {
        let path = ordinary(end, clock);
        assert!(path == paired(end, clock) && path.last().unwrap() == expected);
        counts.add("all_source_bridge_steps", clock);
    }
    counts.add("complete_pairs", 1);
    counts.add(&format!("{}_complete_pairs", p.name), 1);
    Row {
        phase: p.name,
        r,
        weight_bits: bits(w),
        branch: ch.kind,
        n_bits: bits(&c.n),
        p_bits: bits(big_p),
        block_length: ch.k,
        n_clock: nclock,
        p_clock: pclock,
    }
}

#[derive(Serialize, Default)]
struct Maxima {
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    weight_bits: u64,
    block_length: u64,
}

#[derive(Serialize)]
struct Complete {
    distinct_pairs: usize,
    branch_counts: Ordered<u64>,
    maxima: Maxima,
    large_rows: Vec<Row>,
    pure_h_interval: [u64; 2],
    additional_pure_h: [u64; 2],
    #[serde(rename = "weighted_R_interval")]
    weighted_r_interval: [u64; 2],
    weighted_h_interval: [u64; 2],
    #[serde(rename = "long_block_R")]
    long_block_r: u64,
    long_k_interval: [u64; 2],
    additional_long_k: [u64; 4],
    long_exit_residues: [u64; 2],
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut pairs: BTreeSet<(usize, u64, BigInt)> = BTreeSet::new();
    for (i, p) in PARAMETERS.iter().enumerate() {
        for h in (0..33u64).chain([128, 256]) {
            pairs.insert((i, p.period * h + p.exponent, BigInt::one()));
        }
        for r in 2..25u64 {
            let w0 = seed(p, &int(r));
            for h in 0..8u64 {
                pairs.insert((i, r, &w0 + int(p.modulus) * h));
            }
        }
        for k in (1..65u64).chain([128, 512, 1024, 4096]) {
            for g in [1u64, 3] {
                pairs.insert((i, 2, long_weight(p, 2, k, g)));
            }
        }
    }
    let mut maxima = Maxima::default();
    let mut branches = Ordered(Vec::new());
    let mut rows = Vec::new();
    for (i, r, w) in &pairs {
        let p = &PARAMETERS[*i];
        let row = full_pair(p, *r, w, counts);
        branches.bump(&format!("{}_{}", p.name, row.branch));
        maxima.r = maxima.r.max(row.r);
        maxima.n_bits = maxima.n_bits.max(row.n_bits);
        maxima.p_bits = maxima.p_bits.max(row.p_bits);
        maxima.weight_bits = maxima.weight_bits.max(row.weight_bits);
        maxima.block_length = maxima.block_length.max(row.block_length);
        if row.r > 2048 || row.block_length >= 512 {
            rows.push(row);
        }
    }
    assert!(branches.0.len() == 8);
    Complete {
        distinct_pairs: pairs.len(),
        branch_counts: branches,
        maxima,
        large_rows: rows,
        pure_h_interval: [0, 32],
        additional_pure_h: [128, 256],
        weighted_r_interval: [2, 24],
        weighted_h_interval: [0, 7],
        long_block_r: 2,
        long_k_interval: [1, 64],
        additional_long_k: [128, 512, 1024, 4096],
        long_exit_residues: [1, 3],
        scope: "Every distinct source/phase pair has complete ordinary, shortcut, and inverse replays of its selected meeting. All three source bridges are checked. Prefix lower bounds are finite observations; no convergence beyond a meeting or general prefix-minimum theorem is asserted.",
    }
}

#[derive(Serialize)]
struct Large {
    phase: &'static str,
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    branch: &'static str,
    block_length: u64,
    full_paths_replayed: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<Large>,
    scope: &'static str,
}

fn larger_coordinates(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for p in &PARAMETERS {
        for h in [1024u64, 16384] {
            let r = p.period * h + p.exponent;
            let c = coordinates(p, r, &BigInt::one());
            let ch = choose(&c.b);
            let ix = usize::from(!ch.kind.starts_with("double"));
            let expected = [c.b.clone(), &c.b * 2 + 1, c.a.clone()];
            for ((end, clock), expected) in c.ends.iter().zip(p.bridge_clocks).zip(&expected) {
                assert!(endpoint(end, clock, counts, "larger_tail_steps", 0) == *expected);
            }
            let from_b = endpoint(&c.b, ch.t, counts, "larger_tail_steps", 0);
            assert!(from_b == endpoint(&ch.partner, ch.s, counts, "larger_tail_steps", 0));
            rows.push(Large {
                phase: p.name,
                r,
                n_bits: bits(&c.n),
                p_bits: bits(&c.candidates[ix]),
                branch: ch.kind,
                block_length: ch.k,
                full_paths_replayed: false,
            });
        }
    }
    Larger {
        rows,
        scope: "Exact sources and endpoints are materialized. Only the three bridges and selected local meeting tails are replayed; full growing prefixes are not numerically iterated at these exponents.",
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

fn audit_log(root: &Path, source: &str, output: &str) {
    assert!(
        !["warning:", "error:", "sorryAx", "ofReduceBool", "Operation not permitted"]
            .iter()
            .any(|s| output.contains(s))
    );
    let roots = axiom_roots(output);
    if source == SOURCE {
        let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
        let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("MinimumPhaseCover.{t}")).collect();
        assert!(names == expected);
        assert!(roots.len() == THEOREMS.len());
        let source_text = fs::read_to_string(root.join(source)).unwrap();
        assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
        assert!(!has_forbidden_word(&source_text));
        assert!(output.contains("'MinimumPhaseCover.finite_phase_periods' does not depend on any axioms"));
    }
    for (_, axioms) in &roots {
        for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
            assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x));
        }
    }
}

#[derive(Serialize)]
#[serde(untagged)]
enum Build {
    Fresh {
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
    },
    Cached {
        source: String,
        source_sha256: String,
        fresh_build: bool,
        reused_verified_build: bool,
        reused_from_manifest: &'static str,
        cache_path: String,
        prior_compile_command: serde_json::Value,
        prior_elapsed_seconds: serde_json::Value,
        threads: serde_json::Value,
        returncode: i32,
        elapsed_seconds: f64,
        native_computation_used: bool,
        log: String,
        log_sha256: String,
        olean_sha256: String,
    },
}

impl Build {
    fn is_fresh(&self) -> bool {
        matches!(self, Build::Fresh { .. })
    }
}

/// Python's `Path(text)`: repeated separators and `.` components disappear.
fn py_path(text: &str) -> PathBuf {
    let path: PathBuf = Path::new(text).components().filter(|c| *c != Component::CurDir).collect();
    if path.as_os_str().is_empty() { PathBuf::from(".") } else { path }
}

fn text_of(value: &serde_json::Value, key: &str) -> String {
    value[key].as_str().unwrap().to_string()
}

fn build_lean(
    root: &Path, out: &Path, directory: &Path, prior: &serde_json::Value, lean: &str, threads: u64, cache: Option<&str>,
) -> (String, Vec<String>, Vec<Build>) {
    let version = Command::new(lean)
        .arg("--version")
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version == prior["lean_version"].as_str().unwrap());
    assert!(
        version.contains("version 4.33.1,") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"),
        "{version}"
    );
    let mut old: Vec<(String, &serde_json::Value)> = Vec::new();
    for b in prior["builds"].as_array().unwrap() {
        let source = text_of(b, "source");
        match old.iter_mut().find(|(s, _)| *s == source) {
            Some(entry) => entry.1 = b,
            None => old.push((source, b)),
        }
    }
    let mut sources: Vec<String> = old.iter().map(|(s, _)| s.clone()).collect();
    sources.push(SOURCE.to_string());
    assert!(sources.len() == 38 && sources.iter().collect::<BTreeSet<_>>().len() == 38);
    let mut builds = Vec::new();
    for source in &sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let cached = cache.map(|c| py_path(c).join(format!("{stem}.olean")));
        let previous = old.iter().find(|(s, _)| s == source).map(|(_, b)| *b);
        if let (Some(previous), Some(cached)) = (previous, &cached)
            && cached.is_file()
            && digest(cached) == previous["olean_sha256"].as_str().unwrap()
        {
            assert!(digest(root.join(source)) == previous["source_sha256"].as_str().unwrap());
            let prior_log = root.join(previous["log"].as_str().unwrap());
            assert!(digest(&prior_log) == previous["log_sha256"].as_str().unwrap());
            fs::copy(cached, &obj).unwrap();
            assert!(digest(&obj) == previous["olean_sha256"].as_str().unwrap());
            let output = fs::read_to_string(&prior_log).unwrap().replace("\r\n", "\n").replace('\r', "\n");
            fs::write(&log, &output).unwrap();
            audit_log(root, source, &output);
            builds.push(Build::Cached {
                source: source.clone(),
                source_sha256: digest(root.join(source)),
                fresh_build: false,
                reused_verified_build: true,
                reused_from_manifest: PRIOR,
                cache_path: cached.to_str().unwrap().to_string(),
                prior_compile_command: previous.get("command").expect("prior command").clone(),
                prior_elapsed_seconds: previous.get("elapsed_seconds").expect("prior elapsed").clone(),
                threads: previous.get("threads").expect("prior threads").clone(),
                returncode: 0,
                elapsed_seconds: 0.0,
                native_computation_used: false,
                log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
                log_sha256: digest(&log),
                olean_sha256: digest(&obj),
            });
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
        builds.push(Build::Fresh {
            source: source.clone(),
            source_sha256: digest(root.join(source)),
            command,
            threads,
            returncode,
            fresh_build: true,
            reused_verified_build: false,
            native_computation_used: false,
            elapsed_seconds: format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap(),
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, sources, builds)
}

#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    generic_checks: Generic,
    modular_checks: Modular,
    complete_paths: Complete,
    larger_coordinates: Larger,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    lean_threads: u64,
    builds: Vec<Build>,
    fresh_build_count: usize,
    reused_verified_build_count: usize,
    kernel_theorems_audited: usize,
    axiom_free_roots: [&'static str; 1],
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
    let directory = env::temp_dir().join(format!("collatz-phase-cover-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`), `--threads N` (default `min(16, cpu count)`) and
/// `--cache DIR`, as argparse reads them.
fn options() -> (String, i64, Option<String>) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = i64::try_from(cpus.min(16)).unwrap();
    let mut cache = None;
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-phase-cover [--lean LEAN] [--threads THREADS] [--cache CACHE]");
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
            cache = Some(value());
        } else {
            usage();
        }
    }
    (lean, threads, cache)
}

fn run() {
    let (lean, threads, cache) = options();
    assert!(threads > 0);
    let threads = u64::try_from(threads).unwrap();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    println!("Authenticated prior hashes: {}", hashes.len());
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &prior, &lean, threads, cache.as_deref()));
    fs::remove_dir_all(&directory).unwrap();
    let (version, sources, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let generic = generic_checks(&mut counts);
    println!("Independent replay passed: generic_checks");
    let modular = modular_checks(&mut counts);
    println!("Independent replay passed: modular_checks");
    let complete = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let larger = larger_coordinates(&mut counts);
    println!("Independent replay passed: larger_coordinates");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            generic_checks: generic,
            modular_checks: modular,
            complete_paths: complete,
            larger_coordinates: larger,
        },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, NOTE, PRIOR, HELPER, MODULE_PATH].map(String::from));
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
        axiom_free_roots: ["finite_phase_periods"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For every b=3a+2, at least one of a and 2b+1 coalesces with b. The proof covers both even residues and arbitrary odd blocks.",
            "Two smaller original sources reaching those partners exclude N as least whenever N reaches b.",
            "For R>=2,w>0 and X=9^R*w=17 mod256, N=2*8^R*w-5 reaches b=(81X-97)/256; smaller sources 2^(2R+1)*w-1 and 3*8^(R-1)*w-5 reach 2b+1 and (b-2)/3.",
            "For R>=2,w>0 and X=9^R*w=473 mod512, N=4*8^R*w-5 reaches b=(243X-251)/512; smaller sources 2*8^R*w-5 and 2*8^(R-1)*w-5 reach 2b+1 and (b-2)/3.",
            "Both weighted classes are excluded as least; for w=1 the corresponding exponent classes are R=26 mod32 and R=35 mod64.",
        ],
        cache_policy: "A dependency is reused only if its source, prior log, and cached object match the preceding verified manifest hashes and the compiler version matches. The exact authenticated object is copied into an isolated import directory. Missing or mismatched cache entries are freshly rebuilt. The new module is always freshly built.",
        external_dependency: "No external mathematical premise. Lean 4.33.1 and standard libraries; no installation or credential access.",
        finite_scope_limit: "Kernel universality, complete finite meetings, larger short tails, and modular-only examples are distinct. No general family convergence follows from least-source exclusion.",
        not_proved: [
            "Exclusion of every doubled or quadrupled exponent or arbitrary positive weight.",
            "Convergence of all members of either family or of their partner sources.",
            "That every possible least counterexample belongs to a covered class.",
            "Earliest meeting, optimal inverse cost, or a uniform inverse budget.",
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
    fn choose_covers_the_four_branches() {
        let kinds: Vec<&str> = [2u64, 8, 5, 11].iter().map(|b| choose(&int(*b)).kind).collect();
        assert_eq!(kinds, ["double_even", "third_even", "third_odd", "double_odd"]);
    }

    #[test]
    fn complete_word_spends_the_clock() {
        let (word, end) = complete_word(&int(7), 4);
        assert_eq!(word, "OO");
        assert_eq!(end, int(17));
    }

    #[test]
    fn py_path_normalizes() {
        assert_eq!(py_path("./a//b/"), PathBuf::from("a/b"));
    }
}
