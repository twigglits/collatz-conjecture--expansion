//! Audits variable post-ladder exits and the first useful later residue-20 target: fresh Lean builds
//! of the thirty-four files behind it, exact replays of generic affine paths, binary lifts, complete
//! paths, large short-tail coordinates and the compatible progression, after authenticating the
//! prior record. Kernel proofs, complete paths, short-tail coordinates and modular-only checks keep
//! separate scopes; Collatz remains unresolved. It reproduces the output of the Python script
//! `verify_minimum_ladder_block_exit.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;
#[path = "../minimum_ladder_block_exit.rs"]
mod minimum_ladder_block_exit;

use minimum_inverse_locality::{digest, ordinary, paired, save, step};
use minimum_ladder_block_exit::{Counts, factor, inverse, lift, seed, shortcut};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-ladder-block-exit.rs";
const HELPER: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-ladder-block-exit";
const PRIOR: &str = "results/minimum-ladder-exit/verification.json";
const SOURCE: &str = "lean/MinimumLadderBlockExit.lean";
const NOTE: &str = "docs/MINIMUM-LADDER-BLOCK-EXIT.md";
const THEOREMS: [&str; 25] = [
    "nine_odd_residue", "bridge_profile", "preceding_profile", "preceding_source_size",
    "preceding_escape", "preceding_not_least", "block_escape", "block_not_least",
    "three_mod_four_not_least", "odd_factorization", "least_exponent_odd",
    "least_exit_constraint", "finite_surviving_period", "surviving_progression",
    "odd_affine_lift", "exit_unit", "block_seed", "block_lift_odd", "unbounded_block_lifts",
    "unbounded_block_escapes", "good_odd_pair", "odd_block_avoids", "bridge_residues",
    "first_late_target", "unbounded_first_late_targets",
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

fn reversed(word: &str) -> String {
    word.chars().rev().collect()
}

#[derive(Serialize)]
struct Generic {
    small_u_interval: [u64; 2],
    larger_u: [&'static str; 2],
    odd_block_k_interval: [u64; 2],
    odd_block_q_interval: [u64; 2],
    scope: &'static str,
}

fn generic_paths(counts: &mut Counts) -> Generic {
    let us: Vec<BigInt> = (0..1024u64).map(int).chain([pow(2, 64) + 1, pow(3, 128) + 7]).collect();
    for u in &us {
        for (a, c, t, ba, bc) in [(16u64, 4u64, 5u64, 3u64, 1u64), (48, 26, 5, 9, 5), (1152, 724, 8, 27, 17), (128, 76, 10, 27, 17)] {
            let n = int(a) * u + c;
            let b = int(ba) * u + bc;
            let path = ordinary(&n, t);
            assert!(path == paired(&n, t) && *path.last().unwrap() == b);
            counts.add("generic_affine_paths", 1);
            counts.add("generic_ordinary_steps", t);
        }
        assert!(inverse(&(int(9) * u + 5), "EEOE", counts) == int(48) * u + 26);
        if r27(&(int(16) * u + 9)) == 0 {
            let residues: Vec<u64> = ordinary(&(int(16) * u + 4), 5).iter().map(r27).collect();
            assert!(residues == [22, 11, 19, 4, 2, 1]);
            counts.add("bridge_residue_profiles", 1);
        }
    }
    let good = [1u64, 2, 17, 26];
    for k in 0..33u64 {
        for q in 1..257u64 {
            let n = shl(k) * q - 1;
            if good.contains(&r27(&n)) {
                let path = ordinary(&n, 2 * k);
                assert!(path == paired(&n, 2 * k));
                assert!(*path.last().unwrap() == pow(3, k) * q - 1 && path.iter().all(|x| r27(x) != 20));
                assert!(path.iter().step_by(2).all(|x| good.contains(&r27(x))));
                counts.add("good_odd_blocks", 1);
                counts.add("good_odd_block_ordinary_steps", 2 * k);
            }
        }
    }
    Generic {
        small_u_interval: [0, 1023],
        larger_u: ["2**64+1", "3**128+7"],
        odd_block_k_interval: [0, 32],
        odd_block_q_interval: [1, 256],
        scope: "Generic affine paths, the inverse bridge, and all qualifying odd-block avoidance paths are independently replayed. These finite checks are separate from the universal kernel proofs.",
    }
}

#[derive(Serialize)]
struct SeedRow {
    k: u64,
    r: u64,
    period: u64,
}

#[derive(Serialize)]
struct Lifts {
    affine_j_interval: [u64; 2],
    #[serde(rename = "affine_A_odd_interval")]
    affine_a_odd_interval: [u64; 2],
    #[serde(rename = "affine_C_rule")]
    affine_c_rule: &'static str,
    seed_k_interval: [u64; 2],
    modular_h_interval: [u64; 2],
    small_seed_rows: Vec<SeedRow>,
    scope: &'static str,
}

fn lift_checks(counts: &mut Counts) -> Lifts {
    for j in 0..11u64 {
        for a in (1..32u64).step_by(2) {
            for c in 0..4u64 {
                let big_c = int((8 - a % 8) % 8 + 8 * c);
                let r = lift(j, &int(a), &big_c, counts);
                let value = int(a) * BigInt::from(9).pow(u32::try_from(small(&r)).expect("fits")) + big_c;
                let m = shl(j + 3);
                assert!(modulo(&value, &m).is_zero() && value / m > BigInt::zero());
                counts.add("exact_affine_lifts", 1);
            }
        }
    }
    let mut rows = Vec::new();
    for k in 0..129u64 {
        let r = seed(k, counts);
        let period = shl(k + 3);
        let m = shl(k + 6);
        let expected = shl(k + 4) * if k % 2 == 0 { 3 } else { 1 };
        assert!(r.magnitude().bit(0));
        assert!(modpow(9, &period, &m) == BigInt::one());
        if k <= 10 {
            let matches: Vec<u64> = (0..small(&period))
                .filter(|a| modulo(&(modpow(9, &int(*a), &m) * 3 + 5), &m) == expected)
                .collect();
            assert!(matches == [small(&r)]);
            counts.add("finite_unique_seed_censuses", 1);
            counts.add("finite_seed_residues_tested", small(&period));
            rows.push(SeedRow { k, r: small(&r), period: small(&period) });
        }
        for h in 0..32u64 {
            let big_r = &r + &period * (h + 1);
            assert!(big_r >= int(3) && big_r.magnitude().bit(0));
            assert!(modulo(&(modpow(9, &big_r, &m) * 3 + 5), &m) == expected);
            counts.add("modular_block_families", 1);
        }
    }
    Lifts {
        affine_j_interval: [0, 10],
        affine_a_odd_interval: [1, 31],
        affine_c_rule: "(-A)%8+8*c for c=0..3",
        seed_k_interval: [0, 128],
        modular_h_interval: [0, 31],
        small_seed_rows: rows,
        scope: "Small affine lifts materialize their exact quotients. Larger seed and family checks use modular exponentiation only. Seed uniqueness is exhaustively checked only for k<=10; the kernel construction needs existence, not uniqueness.",
    }
}

#[derive(Serialize)]
struct Row {
    kind: &'static str,
    #[serde(rename = "R")]
    r: u64,
    k: Option<u64>,
    source_bits: u64,
    predecessor_bits: u64,
    #[serde(rename = "N_clock")]
    n_clock: u64,
    #[serde(rename = "P_clock")]
    p_clock: u64,
    first_post_ladder_residue20_through_meeting: Option<u64>,
    first_forward_descent_through_meeting: Option<u64>,
}

fn complete_pair(big_r: u64, kind: &'static str, counts: &mut Counts) -> Row {
    let n: BigInt = shl(3 * big_r) - 5;
    let x_pow: BigInt = BigInt::from(9).pow(u32::try_from(big_r).expect("fits"));
    let (p, b, k, nword, pword, nclock, pclock): (BigInt, BigInt, Option<u64>, String, String, u64, u64);
    if kind == "block" {
        let (_, kk, q) = factor(&int(big_r));
        assert!(modulo(&(pow(3, kk) * &q), &int(4)) == int(3));
        p = shl(2 * big_r + 1) - 1;
        b = (pow(3, kk + 1) * &q - 1) / 4;
        nword = "OOE".repeat(usize::try_from(big_r).unwrap()) + "EEOE" + &"O".repeat(usize::try_from(kk).unwrap()) + "EO";
        pword = "O".repeat(usize::try_from(2 * big_r + 1).unwrap()) + "EOEE" + &"O".repeat(usize::try_from(kk).unwrap()) + "EE";
        nclock = 5 * big_r + 2 * kk + 8;
        pclock = 4 * big_r + 2 * kk + 9;
        assert!(pword.matches('E').count() == 5 && u64::try_from(pword.matches('O').count()).unwrap() == 2 * big_r + kk + 2);
        assert!({ let s: BigInt = &p + 1; let t: BigInt = &n + 5; s.pow(3) == int(8) * t.pow(2) });
        k = Some(kk);
    } else {
        assert!(kind == "preceding" && big_r % 16 == 3);
        k = None;
        p = shl(3 * (big_r - 1)) - 5;
        assert!(n == int(8) * &p + 35);
        b = (&x_pow * 3 - 11) / 128;
        nword = "OOE".repeat(usize::try_from(big_r).unwrap()) + "EEOEEEE";
        pword = "OOE".repeat(usize::try_from(big_r - 1).unwrap()) + "EEOOEEO";
        nclock = 5 * big_r + 8;
        pclock = 5 * big_r + 5;
    }
    assert!(p > BigInt::zero() && p < n);
    let odd = |w: &String| u64::try_from(w.matches('O').count()).unwrap();
    assert!(nclock == u64::try_from(nword.len()).unwrap() + odd(&nword));
    assert!(pclock == u64::try_from(pword.len()).unwrap() + odd(&pword));
    let mut x = n.clone();
    let mut first_late = None;
    let mut first_descent = None;
    for t in 0..=nclock {
        if t < 5 * big_r {
            assert!((r27(&x) == 20) == (t % 5 == 2 && t / 5 > 0));
            counts.add("growing_prefix_residue_checks", 1);
        }
        if t <= 5 * big_r {
            assert!(x >= n);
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
        if t < nclock {
            x = step(&x);
        }
    }
    assert!(x == b && shortcut(&n, &nword, counts) == b);
    if kind == "block" && k.unwrap() >= 2 {
        assert!(first_late == Some(nclock) && r27(&b) == 20);
        counts.add("complete_first_late_target_checks", 1);
    }
    let mut y = p.clone();
    for _ in 0..pclock {
        y = step(&y);
    }
    assert!(y == b && shortcut(&p, &pword, counts) == b);
    assert!(inverse(&b, &reversed(&pword), counts) == p);
    counts.add("complete_N_steps", nclock);
    counts.add("complete_P_steps", pclock);
    counts.add(&format!("complete_{kind}_pairs"), 1);
    Row {
        kind,
        r: big_r,
        k,
        source_bits: bits(&n),
        predecessor_bits: bits(&p),
        n_clock: nclock,
        p_clock: pclock,
        first_post_ladder_residue20_through_meeting: first_late,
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
    #[serde(rename = "extra_preceding_R")]
    extra_preceding_r: [u64; 3],
    lifted_cases: Vec<Lifted>,
    rows: Vec<Row>,
    scope: &'static str,
}

fn complete_paths(counts: &mut Counts) -> Complete {
    let mut rows: Vec<Row> = Vec::new();
    let mut cache: std::collections::HashMap<(u64, &'static str), usize> = Default::default();
    // Runs a case once; repeated cases are reused, not counted twice.
    fn run(rows: &mut Vec<Row>, cache: &mut std::collections::HashMap<(u64, &'static str), usize>, big_r: u64, kind: &'static str, counts: &mut Counts) -> usize {
        *cache.entry((big_r, kind)).or_insert_with(|| {
            rows.push(complete_pair(big_r, kind, counts));
            rows.len() - 1
        })
    }
    for big_r in (3..258u64).step_by(2) {
        let (_, k, q) = factor(&int(big_r));
        if modulo(&(pow(3, k) * q), &int(4)) == int(3) {
            run(&mut rows, &mut cache, big_r, "block", counts);
        }
        if big_r % 16 == 3 {
            run(&mut rows, &mut cache, big_r, "preceding", counts);
        }
    }
    for big_r in [515u64, 1027, 2051] {
        run(&mut rows, &mut cache, big_r, "preceding", counts);
    }
    let mut lifted = Vec::new();
    for k in 0..11u64 {
        let r = small(&seed(k, counts));
        let big_r = r + (1 << (k + 3));
        let i = run(&mut rows, &mut cache, big_r, "block", counts);
        assert!(rows[i].k == Some(k));
        lifted.push(Lifted { k, r, big_r });
        println!("Complete lifted block replay: k={k}, R={big_r}");
    }
    Complete {
        small_odd_r_interval: [3, 257],
        extra_preceding_r: [515, 1027, 2051],
        lifted_cases: lifted,
        rows,
        scope: "Every listed N and P is actually iterated from its start to the common meeting. Shortcut parities and every inverse guard are independently checked. For k>=2, every clock from the ladder endpoint to the meeting is checked for the exact first later residue-20 visit. Repeated cases are reused, not counted twice. No later convergence or optimal inverse cost is inferred.",
    }
}

#[derive(Serialize)]
struct Large {
    k: u64,
    r: u64,
    #[serde(rename = "R")]
    big_r: u64,
    source_bits: u64,
    predecessor_bits: u64,
    #[serde(rename = "short_N_tail")]
    short_n_tail: u64,
    #[serde(rename = "short_P_tail")]
    short_p_tail: u64,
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
        let r = small(&seed(k, counts));
        let big_r = r + (1 << (k + 3));
        let (x, actual_k, q) = factor(&int(big_r));
        assert!(actual_k == k && modulo(&(pow(3, k) * &q), &int(4)) == int(3));
        let n: BigInt = shl(3 * big_r) - 5;
        let p = shl(2 * big_r + 1) - 1;
        let b = (pow(3, k + 1) * &q - 1) / 4;
        let (ntail, ptail) = (2 * k + 8, 2 * k + 7);
        let path = ordinary(&(&x - 5), ntail);
        assert!(path == paired(&(&x - 5), ntail) && *path.last().unwrap() == b);
        assert!(path[..path.len() - 1].iter().all(|v| r27(v) != 20) && r27(&b) == 20);
        let y = pow(3, 2 * big_r + 1) - 1;
        let other = ordinary(&y, ptail);
        assert!(other == paired(&y, ptail) && *other.last().unwrap() == b);
        let word = format!("EE{}EEOE", "O".repeat(usize::try_from(k).unwrap()));
        assert!(inverse(&b, &word, counts) == y);
        assert!(p > BigInt::zero() && p < n && { let s: BigInt = &p + 1; let t: BigInt = &n + 5; s.pow(3) == int(8) * t.pow(2) });
        counts.add("large_coordinate_cases", 1);
        counts.add("large_short_tail_steps", ntail + ptail);
        rows.push(Large {
            k,
            r,
            big_r,
            source_bits: bits(&n),
            predecessor_bits: bits(&p),
            short_n_tail: ntail,
            short_p_tail: ptail,
            full_paths_replayed: false,
        });
    }
    Larger {
        rows,
        scope: "The large integers are materialized for exact coordinates and short tails only. The full growing prefix and full pure odd Mersenne block rely on their kernel theorems and are not numerically replayed here.",
    }
}

#[derive(Serialize)]
struct Surviving {
    h: u64,
    #[serde(rename = "R")]
    r: u64,
    k: u64,
    q_mod4: u64,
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
struct Progression {
    h_interval: [u64; 2],
    exact_rows: Vec<Surviving>,
    convergent_member: Member,
    scope: &'static str,
}

fn surviving(counts: &mut Counts) -> Progression {
    let mut rows = Vec::new();
    for h in 0..129u64 {
        let r = 512 * h + 5;
        assert!(r % 4 == 1 && h < r);
        assert!(modulo(&(modpow(9, &int(r), &int(4096)) * 3 + 5), &int(4096)) == int(1024));
        counts.add("compatible_progression_modular_cases", 1);
        if h < 3 {
            let (_, k, q) = factor(&int(r));
            assert!(k == 6 && modulo(&q, &int(4)) == int(1) && modulo(&(pow(3, k) * &q), &int(4)) == int(1));
            rows.push(Surviving { h, r, k, q_mod4: small(&modulo(&q, &int(4))) });
            counts.add("compatible_exact_factorizations", 1);
        }
    }
    let start = pow(8, 5) - 5;
    let path = ordinary(&start, 160);
    assert!(path == paired(&start, 160) && *path.last().unwrap() == BigInt::one() && !path[..path.len() - 1].contains(&BigInt::one()));
    counts.set("compatible_convergent_witness_steps", 160);
    Progression {
        h_interval: [0, 128],
        exact_rows: rows,
        convergent_member: Member { r: 5, n: 32763, first_arrival: 160 },
        scope: "This progression satisfies the new necessary arithmetic conditions. No member is asserted to be a counterexample or to resist every other method. The first member is already kernel certified to converge in the preceding ladder module and is independently replayed here.",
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
            assert!(text.contains("'MinimumLadderBlockExit.finite_surviving_period' does not depend on any axioms"));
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
    generic_paths: Generic,
    binary_lifts: Lifts,
    complete_paths: Complete,
    larger_coordinates: Larger,
    compatible_progression: Progression,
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
    kernel_scope: [&'static str; 6],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 4],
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
    let directory = env::temp_dir().join(format!("collatz-ladder-exit-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-ladder-block-exit [--lean LEAN] [--threads THREADS]");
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
    assert!(sources.len() == 34 && sources.iter().collect::<BTreeSet<_>>().len() == 34);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let generic_paths = generic_paths(&mut counts);
    println!("Independent replay passed: generic_paths");
    let binary_lifts = lift_checks(&mut counts);
    println!("Independent replay passed: binary_lifts");
    let complete_paths = complete_paths(&mut counts);
    println!("Independent replay passed: complete_paths");
    let larger_coordinates = larger_coordinates(&mut counts);
    println!("Independent replay passed: larger_coordinates");
    let compatible_progression = surviving(&mut counts);
    println!("Independent replay passed: compatible_progression");
    save(
        out.join("replay.json"),
        &Replay { status: "passed", counts: counts.clone(), generic_paths, binary_lifts, complete_paths, larger_coordinates, compatible_progression },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, HELPER, NOTE, PRIOR].map(String::from));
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
        axiom_free_roots: ["finite_surviving_period"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "For R>=3, R=3 mod16, N=8^R-5 coalesces with P=8^(R-1)-5 at ordinary clocks 5R+8 and 5R+5. N=8P+35 and P is positive.",
            "For odd R>=3, 3*9^R+5=2^(k+4)*q, q>0, and 3^k*q=3 mod4, P=2^(2R+1)-1 is smaller than N and coalesces at clocks 4R+2k+9 and 5R+2k+8, with inverse counts (5,2R+k+2).",
            "For k>=2 the meeting is the first residue-20 visit at or after clock 5R; every intervening ordinary clock is excluded.",
            "Odd affine binary lifting constructs a seed for every k and arbitrarily large exponents and sources satisfying the sufficient exit condition. For every k>=2 and source bound, the first useful later residue-20 visit has delay exactly 2k+8 from the end of the growing prefix.",
            "A least source 8^R-5 with R>=3 must have R=1 mod4 and a positive factorization with k>0, q odd, and 3^k*q=1 mod4.",
            "The unbounded progression R=512h+5 satisfies those necessary conditions with k=6 and q=1 mod4. This is arithmetic compatibility, not existence of a counterexample.",
        ],
        external_dependency: "No external mathematical premise. Lean 4.33.1 and its standard libraries; no installation or credential access in this continuation.",
        finite_scope_limit: "Complete positive paths, larger short-tail coordinates, and modular-only exponents have separate ranges. Finite seed uniqueness does not replace the parameterized kernel existence construction. No universal convergence follows from these tests.",
        not_proved: [
            "Convergence of every covered source or coalescing predecessor.",
            "A useful first later target for all exponents, every previous whole-window obstruction progression, or an arbitrary least-counterexample orbit.",
            "Failure of every other descent or coalescence method on the compatible progression.",
            "Optimal inverse costs, earliest coalescence by any method, cap/residual bounds, or the Collatz conjecture.",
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
