//! Audits the complementary ladder exit: fresh Lean builds of the thirty-five files behind it, exact
//! replays of generic weighted and affine paths, modular-only half-period flips, complete positive
//! paths of the complementary and remaining progressions, and large short-tail coordinates, after
//! authenticating the prior record. Kernel proofs, complete paths, short tails and modular-only
//! examples keep separate scopes; Collatz remains unresolved. It reproduces the output of the Python
//! script `verify_minimum_ladder_complement.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, factor, inverse, lift, seed, shortcut};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::{BTreeSet, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-ladder-complement.rs";
const MODULE_PATH: &str = "src/minimum_ladder_block_exit.rs";
const HELPER: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-ladder-complement";
const PRIOR: &str = "results/minimum-ladder-block-exit/verification.json";
const SOURCE: &str = "lean/MinimumLadderComplement.lean";
const NOTE: &str = "docs/MINIMUM-LADDER-COMPLEMENT.md";
const THEOREMS: [&str; 21] = [
    "weighted_step", "weighted_ladder", "smaller_source_bounds",
    "complementary_bridge", "complementary_profile", "complementary_coordinates",
    "complementary_escape", "complementary_not_least", "finite_residue_injection",
    "least_exponent_nine", "outside_nine_not_least", "complementary_first_target",
    "all_long_blocks_have_target", "old_progression_resolved",
    "remaining_progression", "remaining_profile", "remaining_pair",
    "remaining_merge_suffices", "half_period_flip",
    "unbounded_complementary_lifts", "unbounded_complementary_first_targets",
];
const GENERIC_SCOPE: &str = "Every path in these finite ranges is independently replayed with ordinary steps, paired steps, and applicable shortcut and inverse words.";
const MODULAR_SCOPE: &str = "The large lifted exponents are checked modulo powers of two only. Half-period flips are materialized exactly for k=2..8. Existence of arbitrarily large complementary exponents for every k is separately kernel proved. No universal uniqueness claim is made. The classification census is finite; the necessary exponent restriction is separately kernel proved.";
const COMPLETE_SCOPE: &str = "Both positive paths are fully iterated from their starts. Every shortcut parity and inverse guard is checked independently. For k>=3 every ordinary clock after the ladder endpoint is checked for the first residue-20 visit. Repeated cases are reused. No convergence beyond the meeting or optimal inverse cost is inferred.";
const REMAINING_SCOPE: &str = "These complete paths reach the different endpoints b and 4*b-1. A universal merger of these endpoints has not been proved. Convergence of the single R=9 member is an independent Python check only, not a new kernel convergence certificate.";
const LARGER_SCOPE: &str = "The exact source and endpoint coordinates are materialized. Only the two short tails are independently replayed; the full weighted and unweighted growing prefixes rely on the kernel theorems.";
const EXTERNAL: &str = "No external mathematical premise. Lean 4.33.1 and its standard libraries; no installation or credential access.";
const FINITE_SCOPE_LIMIT: &str = "Complete positive paths, larger short tails, and modular-only examples have separate ranges. Finite seed checks are separate from the kernel half-period and unbounded-lift constructions. The R=9 convergence replay is independent Python evidence only.";
const KERNEL_SCOPE: [&str; 7] = [
    "The weighted growing block gives Backtrack(r,2r,9^r*q-5,8^r*q-5) for q>0.",
    "For odd R>=3, k>=2, 3*9^R+5=2^(k+4)*q with q>0 and 3^k*q=1 mod4, P=6*8^(R-1)-5 is positive and smaller than N=8^R-5. It joins N at ordinary clocks 5R+2k+4 and 5R+2k+7. Inverse counts are (R+4,2R+k).",
    "For this complementary case and k>=3, the meeting is the first residue-20 visit at or after clock 5R. Combining the two exit cases gives a useful first later target for every odd factorization with k>=3.",
    "Adding 2^(k+2) to a successful exponent flips the exit condition. For each k, complementary exponents are unbounded; for each k>=3 and source bound, the kernel constructs a larger source with exact first later return delay 2k+7 and the new smaller predecessor.",
    "Every R=512h+5 is excluded as a least counterexample by the complementary path; the first later target is at clock 5R+19.",
    "A least source 8^R-5, R>=3, must have R=9 mod16 and k=1 with q=3 mod4. The remaining progression has this factorization unconditionally.",
    "For R=9 mod16, the two sources reach b=(9*9^R-17)/128 and 4b-1, with b=14 mod27. A merger of these particular endpoints would exclude N; that merger is a hypothesis of the conditional theorem, not an established universal property.",
];
const NOT_PROVED: [&str; 4] = [
    "Convergence of every covered source or its smaller coalescing predecessor.",
    "A merger of b and 4b-1 for every remaining exponent, or exclusion of all R=9 mod16.",
    "A fixed absolute even-inverse bound for the new predecessor, or optimal inverse cost.",
    "A useful later target on every possible least-counterexample orbit, universal cap/residual estimates, nontrivial-cycle exclusion, divergence exclusion, or the Collatz conjecture.",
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

/// `x % 27` for nonnegative `x`.
fn r27(x: &BigInt) -> u64 {
    small(&(x % 27))
}

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: u64, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(BigUint::from(base).modpow(exp.magnitude(), m.magnitude()))
}

fn is_odd(x: &BigInt) -> bool {
    x.magnitude().bit(0)
}

/// Python's `s * n` for a string.
fn rep(s: &str, n: u64) -> String {
    s.repeat(usize::try_from(n).expect("fits"))
}

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

fn last(path: &[BigInt]) -> &BigInt {
    path.last().unwrap()
}

#[derive(Serialize)]
struct Generic {
    weighted_r_interval: [u64; 2],
    weighted_q_interval: [u64; 2],
    affine_u_interval: [u64; 2],
    extra_u: [&'static str; 2],
    profile_k_interval: [u64; 2],
    profile_odd_q_interval: [u64; 2],
    profile_filter: &'static str,
    scope: &'static str,
}

fn generic_paths(counts: &mut Counts) -> Generic {
    for r in 0..25u64 {
        for q in 6..70u64 {
            let n = pow(8, r) * q - 5;
            let b = pow(9, r) * q - 5;
            let t = 5 * r;
            let path = ordinary(&n, t);
            assert!(path == paired(&n, t) && *last(&path) == b);
            assert!(shortcut(&n, &rep("OOE", r), counts) == b);
            assert!(inverse(&b, &rep("EOO", r), counts) == n);
            counts.add("weighted_ladder_paths", 1);
            counts.add("weighted_ladder_ordinary_steps", t);
        }
    }
    let us: Vec<BigInt> = (0..1024u64).map(int).chain([pow(2, 256) + 1, pow(3, 128) + 7]).collect();
    for u in &us {
        for (a, c, t, ba, bc) in [(32u64, 1u64, 8u64, 27u64, 2u64), (384, 196, 9, 27, 14), (256, 129, 9, 108, 55)] {
            let n = int(a) * u + c;
            let b = int(ba) * u + bc;
            let path = ordinary(&n, t);
            assert!(path == paired(&n, t) && *last(&path) == b);
            counts.add("generic_affine_paths", 1);
            counts.add("generic_affine_ordinary_steps", t);
        }
        assert!(inverse(&(int(27) * u + 2), "OEOEO", counts) == int(32) * u + 1);
    }
    for k in 2..33u64 {
        for q in (1..513u64).step_by(2) {
            if modulo(&(shl(k) * q), &int(9)) != int(2) || modulo(&(pow(3, k) * q), &int(4)) != int(1) {
                continue;
            }
            let u: BigInt = (shl(k) * q - 2) / 9;
            let b: BigInt = (pow(3, k) * q - 1) / 4;
            assert!(u >= BigInt::zero() && &b * 4 + 1 == pow(3, k) * q);
            let first = format!("EEOE{}EE", rep("O", k));
            let second = format!("OEOEOEE{}EO", rep("O", k - 2));
            for (n, word, t) in [(int(48) * &u + 4, first, 2 * k + 7), (int(32) * &u + 1, second, 2 * k + 9)] {
                let path = ordinary(&n, t);
                assert!(path == paired(&n, t) && *last(&path) == b);
                assert!(shortcut(&n, &word, counts) == b);
                counts.add("generic_complementary_paths", 1);
                counts.add("generic_complementary_ordinary_steps", t);
            }
            let word = format!("OE{}EEOEOEO", rep("O", k - 2));
            assert!(inverse(&b, &word, counts) == int(32) * &u + 1);
        }
    }
    Generic {
        weighted_r_interval: [0, 24],
        weighted_q_interval: [6, 69],
        affine_u_interval: [0, 1023],
        extra_u: ["2**256+1", "3**128+7"],
        profile_k_interval: [2, 32],
        profile_odd_q_interval: [1, 511],
        profile_filter: "2**k*q=2 mod9 and 3**k*q=1 mod4",
        scope: GENERIC_SCOPE,
    }
}

fn bad_seed(k: u64, counts: &mut Counts) -> BigInt {
    let d = shl(k + 4);
    let eps: u64 = if k % 2 == 0 { 1 } else { 3 };
    let r = lift(k + 3, &int(3), &(int(5) + int(4 - eps) * &d), counts);
    let four_d = &d * 4;
    assert!(modulo(&(modpow(9, &r, &four_d) * 3 + 5), &four_d) == int(eps) * &d);
    assert!(small(&modpow(3, &int(k), &int(4))) * eps % 4 == 1 && is_odd(&r));
    r
}

#[derive(Serialize)]
struct SeedRow {
    k: u64,
    r: u64,
    period: u64,
}

#[derive(Serialize)]
struct Modular {
    complementary_seed_k_interval: [u64; 2],
    seed_rows: Vec<SeedRow>,
    modular_h_interval: [u64; 2],
    #[serde(rename = "classification_R_interval")]
    classification_r_interval: [u64; 2],
    classification_counts: Counts,
    progression_h_interval: [u64; 2],
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    assert!((0..16u64).filter(|r| modpow(9, &int(*r), &int(128)) == int(73)).collect::<Vec<_>>() == [9]);
    counts.set("finite_residue_injection_cases", 16);
    let mut seeds = Vec::new();
    for k in 2..129u64 {
        let r = bad_seed(k, counts);
        let period = shl(k + 3);
        let m = shl(k + 6);
        let expected = shl(k + 4) * if k % 2 == 0 { 1 } else { 3 };
        assert!(modpow(9, &period, &m) == BigInt::one());
        let good_r = seed(k, counts);
        let flipped = &good_r + shl(k + 2);
        assert!(modulo(&flipped, &period) == r);
        assert!(modulo(&(modpow(9, &flipped, &m) * 3 + 5), &m) == expected);
        counts.add("modular_half_period_flips", 1);
        if k <= 8 {
            let (_, good_k, good_q) = factor(&good_r);
            let (_, bad_k, bad_q) = factor(&flipped);
            let odd: BigInt = (pow(9, 1 << (k + 2)) - 1) / shl(k + 5);
            assert!(is_odd(&odd) && good_k == k && bad_k == k);
            let nine_r = BigInt::from(9).pow(u32::try_from(small(&good_r)).expect("fits"));
            assert!(bad_q == &good_q + (nine_r * 3 * &odd) * 2);
            assert!(modulo(&(pow(3, k) * &good_q), &int(4)) == int(3));
            assert!(modulo(&(pow(3, k) * &bad_q), &int(4)) == int(1));
            counts.add("exact_half_period_flips", 1);
        }
        if k <= 10 {
            seeds.push(SeedRow { k, r: small(&r), period: small(&period) });
        }
        for h in 0..32u64 {
            let big_r = &r + &period * (h + 1);
            assert!(big_r >= int(3) && is_odd(&big_r));
            assert!(modulo(&(modpow(9, &big_r, &m) * 3 + 5), &m) == expected);
            counts.add("modular_complementary_examples", 1);
        }
    }
    let mut classes = Counts::default();
    for r in 3..1026u64 {
        if r % 2 == 0 {
            assert!(modulo(&(modpow(8, &int(r), &int(3)) - 5), &int(3)) == int(2));
            classes.add("even_source_restriction", 1);
        } else if r % 4 == 3 {
            assert!(r % 8 == 7 || [3, 11].contains(&(r % 16)));
            classes.add("earlier_odd_exclusions", 1);
        } else {
            let (_, k, q) = factor(&int(r));
            assert!(k > 0);
            if modulo(&(pow(3, k) * &q), &int(4)) == int(3) {
                classes.add("earlier_block_exit", 1);
            } else if k >= 2 {
                classes.add("new_complementary_exit", 1);
            } else {
                assert!(k == 1 && modulo(&q, &int(4)) == int(3) && r % 16 == 9);
                classes.add("remaining_nine_mod_sixteen", 1);
            }
        }
        counts.add("finite_exponent_classification_cases", 1);
    }
    for h in 0..257u64 {
        let r = 512 * h + 5;
        assert!(modulo(&(modpow(9, &int(r), &int(4096)) * 3 + 5), &int(4096)) == int(1024));
        counts.add("old_progression_modular_cases", 1);
        let r = 16 * h + 9;
        assert!(modpow(9, &int(r), &int(128)) == int(73));
        counts.add("remaining_progression_modular_cases", 1);
    }
    Modular {
        complementary_seed_k_interval: [2, 128],
        seed_rows: seeds,
        modular_h_interval: [0, 31],
        classification_r_interval: [3, 1025],
        classification_counts: classes,
        progression_h_interval: [0, 256],
        scope: MODULAR_SCOPE,
    }
}

#[derive(Clone, Serialize)]
struct Row {
    #[serde(rename = "R")]
    r: u64,
    k: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
    even_inverse_count: u64,
    odd_inverse_count: u64,
    first_late_residue20_through_meeting: Option<u64>,
    first_forward_descent_through_meeting: Option<u64>,
}

fn complete_complementary(big_r: u64, counts: &mut Counts) -> Row {
    let (x_pow, k, q) = factor(&int(big_r));
    assert!(k >= 2 && modulo(&(pow(3, k) * &q), &int(4)) == int(1));
    let n: BigInt = shl(3 * big_r) - 5;
    let p: BigInt = shl(3 * (big_r - 1)) * 6 - 5;
    let b: BigInt = (pow(3, k) * &q - 1) / 4;
    let (nt, pt) = (5 * big_r + 2 * k + 7, 5 * big_r + 2 * k + 4);
    let nword = format!("{}EEOE{}EE", rep("OOE", big_r), rep("O", k));
    let pword = format!("{}OEOEOEE{}EO", rep("OOE", big_r - 1), rep("O", k - 2));
    assert!(p > BigInt::zero() && p < n && (&p + 5) * 4 == (&n + 5) * 3);
    let count = |w: &str, c: char| u64::try_from(w.matches(c).count()).unwrap();
    assert!(count(&pword, 'E') == big_r + 4 && count(&pword, 'O') == 2 * big_r + k);
    assert!(u64::try_from(nword.len()).unwrap() + count(&nword, 'O') == nt);
    assert!(u64::try_from(pword.len()).unwrap() + count(&pword, 'O') == pt);
    let mut x = n.clone();
    let mut first_late = None;
    let mut first_descent = None;
    for t in 0..=nt {
        if t <= 5 * big_r {
            assert!(x >= n);
        }
        if t < 5 * big_r {
            assert!((r27(&x) == 20) == (t % 5 == 2 && t / 5 > 0));
            counts.add("complete_growing_prefix_residue_checks", 1);
        }
        if t == 5 * big_r {
            assert!(x == &x_pow - 5);
        }
        if t >= 5 * big_r && r27(&x) == 20 && first_late.is_none() {
            first_late = Some(t);
        }
        if x < n && first_descent.is_none() {
            first_descent = Some(t);
        }
        if t < nt {
            x = step(&x);
        }
    }
    assert!(x == b && shortcut(&n, &nword, counts) == b);
    let mut y = p.clone();
    for t in 0..pt {
        if t == 5 * (big_r - 1) {
            assert!(y == pow(9, big_r - 1) * 6 - 5);
        }
        y = step(&y);
    }
    assert!(y == b && shortcut(&p, &pword, counts) == b);
    assert!(inverse(&b, &reversed(&pword), counts) == p);
    if k >= 3 {
        assert!(first_late == Some(nt) && r27(&b) == 20);
        counts.add("complete_first_late_target_checks", 1);
    }
    counts.add("complete_complementary_pairs", 1);
    counts.add("complete_N_steps", nt);
    counts.add("complete_P_steps", pt);
    Row {
        r: big_r,
        k,
        n_bits: bits(&n),
        p_bits: bits(&p),
        n_clock: nt,
        p_clock: pt,
        even_inverse_count: big_r + 4,
        odd_inverse_count: 2 * big_r + k,
        first_late_residue20_through_meeting: first_late,
        first_forward_descent_through_meeting: first_descent,
    }
}

#[derive(Serialize)]
struct Lifted {
    k: u64,
    r: u64,
    #[serde(rename = "R")]
    big_r: u64,
}

#[derive(Serialize)]
struct Complete {
    #[serde(rename = "small_odd_R_interval")]
    small_odd_r_interval: [u64; 2],
    #[serde(rename = "old_progression_h_interval")]
    old_progression_h_interval: [u64; 2],
    lifted_cases: Vec<Lifted>,
    rows: Vec<Row>,
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut rows: Vec<Row> = Vec::new();
    let mut cache: HashMap<u64, Row> = HashMap::new();
    // Runs a case once; repeated cases are reused, not counted twice.
    fn run(rows: &mut Vec<Row>, cache: &mut HashMap<u64, Row>, big_r: u64, counts: &mut Counts) -> Row {
        if !cache.contains_key(&big_r) {
            let row = complete_complementary(big_r, counts);
            rows.push(row.clone());
            cache.insert(big_r, row);
        }
        cache[&big_r].clone()
    }
    for big_r in (3..514u64).step_by(2) {
        let (_, k, q) = factor(&int(big_r));
        if k >= 2 && modulo(&(pow(3, k) * q), &int(4)) == int(1) {
            run(&mut rows, &mut cache, big_r, counts);
        }
    }
    for h in 0..17u64 {
        let row = run(&mut rows, &mut cache, 512 * h + 5, counts);
        assert!(row.k == 6 && row.n_clock == 5 * row.r + 19);
    }
    let mut lifted = Vec::new();
    for k in 2..11u64 {
        let r = small(&bad_seed(k, counts));
        let big_r = r + (1 << (k + 3));
        let row = run(&mut rows, &mut cache, big_r, counts);
        assert!(row.k == k);
        lifted.push(Lifted { k, r, big_r });
        println!("Complete complementary replay: k={k}, R={big_r}");
    }
    Complete {
        small_odd_r_interval: [3, 513],
        old_progression_h_interval: [0, 16],
        lifted_cases: lifted,
        rows,
        scope: COMPLETE_SCOPE,
    }
}

#[derive(Serialize)]
struct Remaining {
    h: u64,
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
    same_endpoint: bool,
}

#[derive(Serialize)]
struct Member {
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "N")]
    n: u64,
    first_arrival: u64,
}

#[derive(Serialize)]
struct RemainingPaths {
    rows: Vec<Remaining>,
    convergent_member: Member,
    scope: &'static str,
}

fn remaining_paths(counts: &mut Counts) -> RemainingPaths {
    let mut rows = Vec::new();
    for h in (0..17u64).chain([64, 256]) {
        let big_r = 16 * h + 9;
        let n: BigInt = shl(3 * big_r) - 5;
        let p: BigInt = shl(3 * (big_r - 1)) * 6 - 5;
        let x = pow(9, big_r);
        let numerator: BigInt = &x * 9 - 17;
        let b: BigInt = &numerator / 128;
        assert!(BigInt::from(&numerator % 128).is_zero() && modulo(&b, &int(27)) == int(14));
        let (nt, pt) = (5 * big_r + 9, 5 * big_r + 4);
        let first = format!("{}EEOEOEE", rep("OOE", big_r));
        let second = format!("{}OEOEOE", rep("OOE", big_r - 1));
        for (start, t, end, word) in [(&n, nt, b.clone(), first), (&p, pt, &b * 4 - 1, second)] {
            let mut x = start.clone();
            for _ in 0..t {
                x = step(&x);
            }
            assert!(x == end && shortcut(start, &word, counts) == end);
            assert!(inverse(&end, &reversed(&word), counts) == *start);
        }
        counts.add("complete_remaining_pairs", 1);
        counts.add("complete_remaining_N_steps", nt);
        counts.add("complete_remaining_P_steps", pt);
        rows.push(Remaining { h, r: big_r, n_bits: bits(&n), n_clock: nt, p_clock: pt, same_endpoint: false });
    }
    let start = pow(8, 9) - 5;
    let path = ordinary(&start, 309);
    assert!(path == paired(&start, 309) && *last(&path) == BigInt::one() && !path[..path.len() - 1].contains(&BigInt::one()));
    counts.set("remaining_member_convergence_steps", 309);
    RemainingPaths {
        rows,
        convergent_member: Member { r: 9, n: 134217723, first_arrival: 309 },
        scope: REMAINING_SCOPE,
    }
}

#[derive(Serialize)]
struct Large {
    k: u64,
    r: u64,
    #[serde(rename = "R")]
    big_r: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    #[serde(rename = "N_tail_steps")]
    n_tail_steps: u64,
    #[serde(rename = "P_tail_steps")]
    p_tail_steps: u64,
    full_paths_replayed: bool,
}

#[derive(Serialize)]
struct Larger {
    rows: Vec<Large>,
    scope: &'static str,
}

fn larger_coordinates(counts: &mut Counts) -> Larger {
    let mut rows = Vec::new();
    for k in [12u64, 16] {
        let r = small(&bad_seed(k, counts));
        let big_r = r + (1 << (k + 3));
        let (x, actual_k, q) = factor(&int(big_r));
        assert!(actual_k == k && modulo(&(pow(3, k) * &q), &int(4)) == int(1));
        let n: BigInt = shl(3 * big_r) - 5;
        let p: BigInt = shl(3 * (big_r - 1)) * 6 - 5;
        let b: BigInt = (pow(3, k) * &q - 1) / 4;
        let (nt, pt) = (2 * k + 7, 2 * k + 9);
        let a: BigInt = &x - 5;
        let c: BigInt = pow(9, big_r - 1) * 6 - 5;
        let path = ordinary(&a, nt);
        let other = ordinary(&c, pt);
        assert!(path == paired(&a, nt) && other == paired(&c, pt));
        assert!(*last(&path) == b && *last(&other) == b);
        assert!(r27(&b) == 20 && path[..path.len() - 1].iter().all(|v| r27(v) != 20));
        let word = format!("OE{}EEOEOEO", rep("O", k - 2));
        assert!(inverse(&b, &word, counts) == c);
        assert!(p > BigInt::zero() && p < n && (&p + 5) * 4 == (&n + 5) * 3);
        counts.add("large_coordinate_pairs", 1);
        counts.add("large_short_tail_steps", nt + pt);
        rows.push(Large {
            k,
            r,
            big_r,
            n_bits: bits(&n),
            p_bits: bits(&p),
            n_tail_steps: nt,
            p_tail_steps: pt,
            full_paths_replayed: false,
        });
    }
    Larger { rows, scope: LARGER_SCOPE }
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

fn build_lean(root: &Path, out: &Path, directory: &Path, sources: &[String], lean: &str, threads: u64) -> (String, Vec<Build>) {
    let version = Command::new(lean)
        .arg("--version")
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(
        version.contains("version 4.33.1,") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"),
        "{version}"
    );
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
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
        assert!(
            !["warning:", "error:", "sorryAx", "ofReduceBool", "Operation not permitted"]
                .iter()
                .any(|s| text.contains(s))
        );
        let roots = axiom_roots(&text);
        if source == SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let source_text = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&source_text) == THEOREMS.iter().map(|t| t.to_string()).collect::<BTreeSet<_>>());
            assert!(!has_forbidden_word(&source_text));
            assert!(text.contains("'MinimumLadderComplement.finite_residue_injection' does not depend on any axioms"));
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        builds.push(Build {
            source: source.clone(),
            source_sha256: digest(root.join(source)),
            command,
            threads,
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
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    threads: u64,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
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
    let directory = env::temp_dir().join(format!("collatz-ladder-complement-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-ladder-complement [--lean LEAN] [--threads THREADS]");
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
        } else {
            usage();
        }
    }
    (lean, threads)
}


#[derive(Serialize)]
struct Replay {
    status: &'static str,
    counts: Counts,
    generic_paths: Generic,
    modular_checks: Modular,
    complete_paths: Complete,
    remaining_paths: RemainingPaths,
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
    kernel_theorems_audited: usize,
    axiom_free_roots: [&'static str; 1],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 7],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

fn run() {
    let (lean, threads) = options();
    assert!(threads > 0);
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
    let mut sources: Vec<String> = prior["builds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["source"].as_str().unwrap().to_string())
        .collect();
    sources.push(SOURCE.to_string());
    assert!(sources.len() == 35 && sources.iter().collect::<BTreeSet<_>>().len() == 35);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let generic_paths = generic_paths(&mut counts);
    println!("Independent replay passed: generic_paths");
    let modular_checks = modular_checks(&mut counts);
    println!("Independent replay passed: modular_checks");
    let complete_paths = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let remaining_paths = remaining_paths(&mut counts);
    println!("Independent replay passed: remaining_paths");
    let larger_coordinates = larger_coordinates(&mut counts);
    println!("Independent replay passed: larger_coordinates");
    save(
        out.join("replay.json"),
        &Replay { status: "passed", counts: counts.clone(), generic_paths, modular_checks, complete_paths, remaining_paths, larger_coordinates },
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
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        lean_threads: threads,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        axiom_free_roots: ["finite_residue_injection"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: KERNEL_SCOPE,
        external_dependency: EXTERNAL,
        finite_scope_limit: FINITE_SCOPE_LIMIT,
        not_proved: NOT_PROVED,
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(root.join(f)))).collect()),
    };
    save(out.join("verification.json"), &record);
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), threads, counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
