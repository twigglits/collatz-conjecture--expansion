//! Audits the three-source cover and exclusion of pure ladders as least sources: fresh Lean builds
//! of the thirty-six files behind it, exact replays of the generic cover, modular-only weights,
//! complete paths of both sources to their common endpoint, and larger short-tail coordinates, after
//! authenticating the prior record. Kernel proofs, finite convergence, complete paths, short-tail
//! checks and modular-only evidence keep separate scopes; Collatz remains unresolved. It reproduces
//! the output of the Python script `verify_minimum_ladder_cover.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, inverse, shortcut};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::{BTreeSet, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-ladder-cover.rs";
const MODULE_PATH: &str = "src/minimum_ladder_block_exit.rs";
const HELPER: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-ladder-cover";
const PRIOR: &str = "results/minimum-ladder-complement/verification.json";
const SOURCE: &str = "lean/MinimumLadderCover.lean";
const NOTE: &str = "docs/MINIMUM-LADDER-COVER.md";
const THEOREMS: [&str; 17] = [
    "double_partner_even", "ninth_partner_even", "adjacent_odd_block",
    "odd_two_partner_cover", "three_partner_cover", "merger_transport",
    "source_bounds", "weighted_clock", "weighted_mersenne_clock",
    "weighted_coordinates", "partner_profiles", "three_sources",
    "weighted_residual_escape", "weighted_residual_not_least",
    "all_ladder_not_least", "finite_small_ladders", "positive_ladder_not_least",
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

/// Python's `pow(base, exp, m)` for nonnegative arguments.
fn modpow(base: u64, exp: &BigInt, m: &BigInt) -> BigInt {
    BigInt::from(BigUint::from(base).modpow(exp.magnitude(), m.magnitude()))
}

/// Python's `pow(a, -1, m)`.
fn modinv(a: &BigInt, m: &BigInt) -> BigInt {
    let (mut r0, mut r1) = (m.clone(), modulo(a, m));
    let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
    while !r1.is_zero() {
        let q = &r0 / &r1;
        let r2 = &r0 - &q * &r1;
        let t2 = &t0 - &q * &t1;
        (r0, r1, t0, t1) = (r1, r2, t1, t2);
    }
    assert!(r0 == BigInt::one(), "not invertible");
    modulo(&t0, m)
}

fn rep(s: &str, n: u64) -> String {
    s.repeat(usize::try_from(n).expect("fits"))
}

/// `(kind, partner, tail of the partner, tail of b, k)` for the source `b = 9a+5`.
fn choose(b: &BigInt) -> (&'static str, BigInt, u64, u64, u64) {
    let mod4 = small(&(b % 4));
    if mod4 == 2 {
        return ("double_even", b * 2 + 1, 3, 2, 0);
    }
    if mod4 == 0 {
        assert!((b - 5) % 9 == BigInt::zero());
        return ("ninth_even", (b - 5) / 9, 4, 2, 0);
    }
    let up: BigInt = b + 1;
    let k = up.trailing_zeros().expect("nonzero");
    let q = &up >> usize::try_from(k).expect("fits");
    assert!(k > 0 && q.magnitude().bit(0));
    let r = modulo(&(pow(3, k) * &q), &int(4));
    if r == int(3) {
        return ("double_odd", b * 2 + 1, 2 * k + 4, 2 * k + 3, k);
    }
    assert!(r == int(1));
    ("adjacent_odd", b - 1, 2 * k + 2, 2 * k + 2, k)
}

fn check_local(b: &BigInt, counts: &mut Counts, prefix: &str) -> (&'static str, u64) {
    let (kind, p, s, t, k) = choose(b);
    let (left, right) = (ordinary(&p, s), ordinary(b, t));
    assert!(left == paired(&p, s) && right == paired(b, t));
    assert!(left.last() == right.last());
    counts.add(&format!("{prefix}_pairs"), 1);
    counts.add(&format!("{prefix}_ordinary_steps"), s + t);
    (kind, k)
}

#[derive(Serialize)]
struct Convergence {
    #[serde(rename = "R")]
    r: u64,
    #[serde(rename = "N")]
    n: u64,
    steps: u64,
}

#[derive(Serialize)]
struct Generic {
    cover_a_interval: [u64; 2],
    cover_branch_counts: Counts,
    odd_block_k_interval: [u64; 2],
    odd_block_odd_q_interval: [u64; 2],
    bridge_u_interval: [u64; 2],
    larger_u: [&'static str; 2],
    finite_convergence: [Convergence; 2],
    scope: &'static str,
}

fn generic_checks(counts: &mut Counts) -> Generic {
    let mut branches = Counts::default();
    for a in 0..4096u64 {
        let (kind, _) = check_local(&(int(9) * a + 5), counts, "generic_three_partner");
        branches.add(kind, 1);
    }
    for k in 1..65u64 {
        for q in (1..64u64).step_by(2) {
            let (_, actual_k) = check_local(&(shl(k) * q - 1), counts, "generic_odd_block");
            assert!(actual_k == k);
        }
    }
    let us: Vec<BigInt> = (0..512u64).map(int).chain([pow(2, 128) + 17, pow(3, 100) + 5]).collect();
    for u in &us {
        for (a, c, t, ba, bc) in [(128u64, 66u64, 9u64, 54u64, 29u64), (128, 60, 11, 81, 40), (256, 237, 12, 81, 76), (384, 196, 9, 27, 14)] {
            let n = int(a) * u + c;
            let b = int(ba) * u + bc;
            let path = ordinary(&n, t);
            assert!(path == paired(&n, t) && *path.last().unwrap() == b);
            counts.add("generic_bridge_paths", 1);
            counts.add("generic_bridge_ordinary_steps", t);
        }
    }
    for (r, t) in [(1u64, 7u64), (2, 32)] {
        let start: BigInt = pow(8, r) - 5;
        let path = ordinary(&start, t);
        assert!(path == paired(&start, t) && *path.last().unwrap() == BigInt::one() && !path[..path.len() - 1].contains(&BigInt::one()));
        counts.add("small_convergence_cases", 1);
        counts.add("small_convergence_steps", t);
    }
    Generic {
        cover_a_interval: [0, 4095],
        cover_branch_counts: branches,
        odd_block_k_interval: [1, 64],
        odd_block_odd_q_interval: [1, 63],
        bridge_u_interval: [0, 511],
        larger_u: ["2**128+17", "3**100+5"],
        finite_convergence: [Convergence { r: 1, n: 3, steps: 7 }, Convergence { r: 2, n: 59, steps: 32 }],
        scope: "Finite generic paths independently test all four branches, arbitrary-block examples, and the three bridges. The universal cover and the two small convergence certificates are separately kernel proved.",
    }
}

fn weight_seed(r: &BigInt) -> BigInt {
    let m = int(128);
    let q = modulo(&(int(73) * modinv(&modpow(9, r, &m), &m)), &m);
    assert!(q > BigInt::zero() && q < m && q.magnitude().bit(0));
    q
}

fn long_weight(k: u64, exit_residue: u64) -> BigInt {
    let r = 3u64;
    let d = shl(k + 7);
    let modulus: BigInt = &d * 4;
    let inverse_of_three = if k % 2 == 0 { 1 } else { 3 };
    let eps = exit_residue * inverse_of_three % 4;
    let q = modulo(&((&d * eps - 111) * modinv(&pow(9, r + 1), &modulus)), &modulus);
    assert!(q > BigInt::zero() && q.magnitude().bit(0));
    let x = pow(9, r) * &q;
    assert!(x.clone() % 128 == int(73));
    let b: BigInt = (&x * 9 - 17) / 128;
    let up: BigInt = &b + 1;
    let power = up.trailing_zeros().expect("nonzero");
    assert!(power == k && modulo(&(pow(3, k) * (&up >> usize::try_from(k).expect("fits"))), &int(4)) == int(exit_residue));
    q
}

#[derive(Serialize)]
struct WeightRow {
    k: u64,
    exit_residue: u64,
    weight_bits: u64,
}

#[derive(Serialize)]
struct Modular {
    #[serde(rename = "large_R_rule")]
    large_r_rule: &'static str,
    modular_h_interval: [u64; 2],
    long_block_k_interval: [u64; 2],
    additional_k: [u64; 3],
    sample_long_weights: Vec<WeightRow>,
    scope: &'static str,
}

fn modular_checks(counts: &mut Counts) -> Modular {
    for j in 0..129u64 {
        let r = shl(j) + 3;
        let seed = weight_seed(&r);
        for h in 0..32u64 {
            let q = &seed + 128 * h;
            assert!(q > BigInt::zero() && modulo(&(modpow(9, &r, &int(128)) * &q), &int(128)) == int(73));
            counts.add("modular_weight_examples", 1);
        }
    }
    let mut rows = Vec::new();
    for k in (1..129u64).chain([512, 1024, 4096]) {
        for g in [1u64, 3] {
            let q = long_weight(k, g);
            counts.add("long_block_weight_constructions", 1);
            if k <= 5 || k >= 512 {
                rows.push(WeightRow { k, exit_residue: g, weight_bits: bits(&q) });
            }
        }
    }
    Modular {
        large_r_rule: "2**j+3 for j=0..128",
        modular_h_interval: [0, 31],
        long_block_k_interval: [1, 128],
        additional_k: [512, 1024, 4096],
        sample_long_weights: rows,
        scope: "Large R examples are checked only modulo 128; their sources are not materialized. The secondary-block weight construction is independently checked at the listed k values and both exit residues. The kernel theorem covers any positive weight satisfying the residue condition, without assuming this finite construction is exhaustive.",
    }
}

#[derive(Serialize)]
struct Row {
    #[serde(rename = "R")]
    r: u64,
    weight_hex: String,
    kind: &'static str,
    block_k: u64,
    #[serde(rename = "N_bits")]
    n_bits: u64,
    #[serde(rename = "P_bits")]
    p_bits: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
    first_forward_descent_through_meeting: Option<u64>,
}

fn full_pair(r: u64, q: &BigInt, counts: &mut Counts) -> Row {
    assert!(r >= 3 && *q > BigInt::zero());
    let x: BigInt = pow(9, r) * q;
    assert!(x.clone() % 128 == int(73));
    let n: BigInt = shl(3 * r) * q - 5;
    let candidates: [BigInt; 3] = [shl(2 * r - 1) * q - 1, shl(3 * (r - 1)) * q - 5, shl(3 * (r - 2)) * (q * 2) - 5];
    assert!(candidates.iter().all(|p| *p > BigInt::zero() && *p < n));
    assert!(&n + 5 == (&candidates[1] + 5) * 8 && &n + 5 == (&candidates[2] + 5) * 32);
    let numerator: BigInt = &x * 9 - 17;
    assert!(numerator.clone() % 128 == BigInt::zero());
    let b: BigInt = &numerator / 128;
    assert!(b.clone() % 27 == int(14));
    let (kind, partner, tail_p, tail_n, k) = choose(&b);
    let ix = if kind.starts_with("double") { 0 } else if kind == "adjacent_odd" { 1 } else { 2 };
    let p = &candidates[ix];
    let nprefix = 5 * r + 9;
    let pprefix = [4 * r + 7, 5 * r + 6, 5 * r + 2][ix];
    let (nclock, pclock) = (nprefix + tail_n, pprefix + tail_p);
    let nword = rep("OOE", r) + "EEOEOEE";
    let pword = [
        rep("O", 2 * r - 1) + "EOEOEO",
        rep("OOE", r - 1) + "EEOOOOE",
        rep("OOE", r - 2) + "OEEOEOOE",
    ][ix]
        .clone();
    let odd = |w: &String| u64::try_from(w.matches('O').count()).unwrap();
    let len = |w: &String| u64::try_from(w.len()).unwrap();
    assert!(len(&nword) + odd(&nword) == nprefix);
    assert!(len(&pword) + odd(&pword) == pprefix);
    let (nlocal, plocal) = (ordinary(&b, tail_n), ordinary(&partner, tail_p));
    assert!(nlocal == paired(&b, tail_n) && plocal == paired(&partner, tail_p));
    assert!(nlocal.last() == plocal.last());
    let target = nlocal.last().unwrap().clone();
    let mut cur = n.clone();
    let mut first_descent = None;
    for t in 0..=nclock {
        if t <= 5 * r {
            assert!(cur >= n);
            counts.add("observed_growing_prefix_lower_checks", 1);
        }
        if t == 5 * r {
            assert!(cur == &x - 5);
        }
        if t == nprefix {
            assert!(cur == b);
        }
        if cur < n && first_descent.is_none() {
            first_descent = Some(t);
        }
        if t < nclock {
            cur = step(&cur);
        }
    }
    assert!(cur == target && shortcut(&n, &nword, counts) == b);
    let mut y = p.clone();
    for t in 0..=pclock {
        if t == pprefix {
            assert!(y == partner);
        }
        if t < pclock {
            y = step(&y);
        }
    }
    assert!(y == target && shortcut(p, &pword, counts) == partner);
    assert!(inverse(&partner, &pword.chars().rev().collect::<String>(), counts) == *p);
    counts.add("complete_pairs", 1);
    counts.add(&format!("complete_{kind}_pairs"), 1);
    counts.add("complete_N_steps", nclock);
    counts.add("complete_P_steps", pclock);
    counts.add("independent_local_tail_steps", tail_n + tail_p);
    Row {
        r,
        weight_hex: format!("0x{q:x}"),
        kind,
        block_k: k,
        n_bits: bits(&n),
        p_bits: bits(p),
        n_clock: nclock,
        p_clock: pclock,
        first_forward_descent_through_meeting: first_descent,
    }
}

#[derive(Serialize)]
struct Complete {
    #[serde(rename = "small_weighted_R_interval")]
    small_weighted_r_interval: [u64; 2],
    weight_h_interval: [u64; 2],
    pure_ladder_h_interval: [u64; 2],
    extra_pure_h: [u64; 2],
    long_block_k_interval: [u64; 2],
    extra_long_k: [u64; 3],
    rows: Vec<Row>,
    scope: &'static str,
}

/// Runs a case once; repeated cases are reused. Returns the index of its row.
fn run_case(rows: &mut Vec<Row>, cache: &mut HashMap<(u64, BigInt), usize>, r: u64, q: BigInt, counts: &mut Counts) -> usize {
    if let Some(i) = cache.get(&(r, q.clone())) {
        return *i;
    }
    rows.push(full_pair(r, &q, counts));
    cache.insert((r, q), rows.len() - 1);
    rows.len() - 1
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut rows = Vec::new();
    let mut cache = HashMap::new();
    for r in 3..33u64 {
        for h in 0..8u64 {
            run_case(&mut rows, &mut cache, r, weight_seed(&int(r)) + 128 * h, counts);
        }
    }
    for h in (0..129u64).chain([512, 1024]) {
        run_case(&mut rows, &mut cache, 16 * h + 9, BigInt::one(), counts);
    }
    println!("Complete small weighted and pure-ladder paths passed");
    for k in (1..129u64).chain([512, 1024, 4096]) {
        for g in [1u64, 3] {
            let i = run_case(&mut rows, &mut cache, 3, long_weight(k, g), counts);
            assert!(rows[i].block_k == k);
            assert!(rows[i].kind == if g == 1 { "adjacent_odd" } else { "double_odd" });
        }
        if [1, 64, 128, 512, 1024, 4096].contains(&k) {
            println!("Both complete long-block exits passed: k={k}");
        }
    }
    Complete {
        small_weighted_r_interval: [3, 32],
        weight_h_interval: [0, 7],
        pure_ladder_h_interval: [0, 128],
        extra_pure_h: [512, 1024],
        long_block_k_interval: [1, 128],
        extra_long_k: [512, 1024, 4096],
        rows,
        scope: "Both paths are completely iterated from their positive sources to the common endpoint. The prefixes are independently replayed with shortcut parities and inverse guards; local tails are replayed using both ordinary and paired steps, including endpoints after an unpaired odd operation. Repeated source pairs are reused. Prefix lower bounds are finite observations for the weighted examples. Universal convergence and earliest or optimal coalescence are not inferred.",
    }
}

#[derive(Serialize)]
struct Large {
    #[serde(rename = "R")]
    r: u64,
    kind: &'static str,
    block_k: u64,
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
    for r in [65545u64, 1048585] {
        let x = pow(9, r);
        let n: BigInt = shl(3 * r) - 5;
        let b: BigInt = (&x * 9 - 17) / 128;
        let (kind, partner, tp, tn, k) = choose(&b);
        let (p, start, bridge): (BigInt, BigInt, u64) = if kind.starts_with("double") {
            (shl(2 * r - 1) - 1, pow(3, 2 * r - 1) - 1, 9)
        } else if kind == "adjacent_odd" {
            (shl(3 * (r - 1)) - 5, pow(9, r - 1) - 5, 11)
        } else {
            (shl(3 * (r - 2)) * 2 - 5, pow(9, r - 2) * 2 - 5, 12)
        };
        assert!(p > BigInt::zero() && p < n);
        let xs = &x - 5;
        let npath = ordinary(&xs, 9 + tn);
        let ppath = ordinary(&start, bridge + tp);
        assert!(npath == paired(&xs, 9 + tn) && ppath == paired(&start, bridge + tp));
        assert!(npath[9] == b && ppath[usize::try_from(bridge).unwrap()] == partner);
        assert!(npath.last() == ppath.last());
        counts.add("large_coordinate_pairs", 1);
        counts.add("large_short_tail_steps", 9 + tn + bridge + tp);
        rows.push(Large {
            r,
            kind,
            block_k: k,
            n_bits: bits(&n),
            p_bits: bits(&p),
            n_tail_steps: 9 + tn,
            p_tail_steps: bridge + tp,
            full_paths_replayed: false,
        });
    }
    Larger {
        rows,
        scope: "The exact sources and algebraic coordinates are materialized. Only the short tails are replayed; the full prefixes are not numerically iterated at these larger exponents.",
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
            assert!(text.contains("'MinimumLadderCover.finite_small_ladders' does not depend on any axioms"));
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
    kernel_theorems_audited: usize,
    axiom_free_roots: [&'static str; 1],
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: [&'static str; 4],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 5],
    sha256: Ordered<String>,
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
    let directory = env::temp_dir().join(format!("collatz-ladder-cover-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-ladder-cover [--lean LEAN] [--threads THREADS]");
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
    assert!(sources.len() == 36 && sources.iter().collect::<BTreeSet<_>>().len() == 36);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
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
        &Replay { status: "passed", counts: counts.clone(), generic_checks: generic, modular_checks: modular, complete_paths: complete, larger_coordinates: larger },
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
        axiom_free_roots: ["finite_small_ladders"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For b=9a+5, at least one of 2b+1, b-1, and a coalesces with b. The odd case is proved for every block length by odd factorization and the half-source meeting theorem.",
            "For R>=3, q>0, and 9^R*q=73 mod128, the three positive sources 2^(2R-1)*q-1, 8^(R-1)*q-5, and 2*8^(R-2)*q-5 are smaller than N=8^R*q-5 and reach the three partners of b=(9^(R+1)*q-17)/128. At least one coalesces with N.",
            "The whole residual weighted class is excluded as least counterexamples, with no unproved merger hypothesis.",
            "Combining this with the earlier exponent restriction excludes every 8^R-5 with R>=3 as a least counterexample. Kernel convergence certificates for R=1,2 extend the exclusion to every positive R.",
        ],
        external_dependency: "No external mathematical premise. Lean 4.33.1 and standard libraries; no installation or credential access.",
        finite_scope_limit: "Complete paths, larger short tails, and modular-only examples have separate ranges. The cover is kernel proved for all parameters; finite tests do not replace it. Only the two small family members have new convergence certificates.",
        not_proved: [
            "Convergence of every 8^R-5 or of its smaller coalescing sources.",
            "That an arbitrary least counterexample belongs to the pure ladder family or to the weighted residual residue class.",
            "A merger of the previously considered endpoints b and 4b-1 for every remaining exponent.",
            "Universal exclusion of all weights without the residue condition, earliest coalescence, optimal inverse costs, or a new uniform inverse budget.",
            "Universal cap/residual estimates, nontrivial-cycle exclusion, divergence exclusion, or the positive-integer Collatz conjecture.",
        ],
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn choose_branches() {
        assert_eq!(choose(&int(14)), ("double_even", int(29), 3, 2, 0));
        assert_eq!(choose(&int(5)), ("adjacent_odd", int(4), 4, 4, 1));
        assert_eq!(choose(&int(32)), ("ninth_even", int(3), 4, 2, 0));
    }

    #[test]
    fn inverse_mod() {
        assert_eq!(modinv(&int(9), &int(128)) * 9 % 128, BigInt::one());
    }
}
