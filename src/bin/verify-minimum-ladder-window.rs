//! Audits the simultaneous failure of a fixed extra inverse budget on a ladder prefix: fresh Lean
//! builds of the thirty-two files behind it, exact replays of the shadow bounds, the small-path
//! certificate, the reference box with its lifts, the odd-count splits, the streamed ladder prefixes
//! and the modular family checks, after authenticating the prior record. Kernel proofs, finite
//! integer trees and modular-only checks keep separate scopes. It reproduces the output of the
//! Python script `verify_minimum_ladder_window.py`.

#[path = "../minimum_inverse_locality.rs"]
mod minimum_inverse_locality;

use minimum_inverse_locality::{digest, inverse_tree, ordinary, paired, save};
use num_bigint::{BigInt, BigUint};
use num_traits::ToPrimitive;
use serde::{Serialize, Serializer, ser::SerializeMap};
use std::collections::{BTreeSet, HashSet};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-ladder-window.rs";
const MODULE_PATH: &str = "src/minimum_inverse_locality.rs";
const OUT_DIR: &str = "results/minimum-ladder-window";
const PRIOR: &str = "results/minimum-inverse-locality/verification.json";
const SOURCE: &str = "lean/MinimumLadderWindow.lean";
const NOTE: &str = "docs/MINIMUM-LADDER-WINDOW.md";
const THEOREMS: [&str; 16] = [
    "shadow_bounds", "shadow_not_eight", "frontier_shadow_bound",
    "sharp_shadow_attained", "backtrack_split_odd", "cycle_closed",
    "finite_small_paths", "reference_bounds", "reference_predecessor",
    "frontier_suffix_lower", "all_target_lower", "window_exponent",
    "window_lift", "window_exact_minimum", "window_prefix",
    "unbounded_whole_window",
];

type Tree = HashSet<(BigInt, u64, u64)>;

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

/// A `collections.Counter`: keys appear in the order they were first used.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, key: &'static str, n: u64) {
        let i = self.0.iter().position(|(k, _)| *k == key).unwrap_or_else(|| {
            self.0.push((key, 0));
            self.0.len() - 1
        });
        self.0[i].1 = self.0[i].1.checked_add(n).expect("no overflow");
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

fn len(n: usize) -> u64 {
    u64::try_from(n).expect("fits")
}

fn int(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    int(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn shl(x: BigInt, n: u64) -> BigInt {
    x << usize::try_from(n).expect("shift fits")
}

/// The last entry of the ordinary path of `n` after `t` steps.
fn last(n: &BigInt, t: u64) -> BigInt {
    ordinary(n, t).pop().unwrap()
}

/// Python's `(3*m-1)//2 if m % 2 else m//2`; the magnitudes here are positive.
fn negative_step(m: u128) -> u128 {
    if m % 2 == 1 { (m.checked_mul(3).expect("no overflow") - 1) / 2 } else { m / 2 }
}

#[derive(Serialize)]
struct Shadows {
    complete_even_budget: u64,
    maximum_odd_count: u64,
    attainment_i_interval: [u64; 2],
    attainment_f_interval: [u64; 2],
    scope: &'static str,
}

fn shadow_replay(counts: &mut Counts) -> Shadows {
    let mut stack = vec![(7u64, 0u64, 0u64)];
    let mut seen = HashSet::new();
    let mut max_odd = 0;
    while let Some((m, e, o)) = stack.pop() {
        if !seen.insert((m, e, o)) {
            continue;
        }
        assert!(m >= 5 && m != 8 && o <= 2 * e + 1);
        let bound = (if o % 2 == 1 { 5u64 } else { 7 }) * 2u64.checked_pow(u32::try_from(e - o / 2).unwrap()).unwrap();
        assert!(m <= bound);
        max_odd = max_odd.max(o);
        if e < 22 {
            stack.push((2 * m, e + 1, o));
        }
        if m % 3 == 1 {
            let parent = (2 * m + 1) / 3;
            assert!((5..m).contains(&parent));
            stack.push((parent, e, o + 1));
        }
    }
    counts.add("complete_shadow_states", len(seen.len()));
    for i in 0..33u64 {
        for f in 0..33u64 {
            let mut word = String::from("O");
            word.push_str(&"EOO".repeat(usize::try_from(i).unwrap()));
            word.push_str(&"E".repeat(usize::try_from(f).unwrap()));
            let mut m = 7u128;
            for letter in word.chars() {
                if letter == 'E' {
                    m = m.checked_mul(2).expect("no overflow");
                } else {
                    assert!(m % 3 == 1);
                    m = (2 * m + 1) / 3;
                }
                counts.add("attaining_shadow_inverse_steps", 1);
            }
            assert!(m == 5 * 2u128.pow(u32::try_from(f).unwrap()));
            let (es, os) = (len(word.matches('E').count()), len(word.matches('O').count()));
            assert!(es == i + f && os == 2 * i + 1);
            let mut odd = 0;
            for _ in word.chars() {
                odd += m % 2;
                m = negative_step(m);
                counts.add("attaining_shadow_forward_steps", 1);
            }
            assert!(m == 7 && odd == u128::from(2 * i + 1));
            counts.add("attaining_shadow_paths", 1);
        }
    }
    Shadows {
        complete_even_budget: 22,
        maximum_odd_count: max_odd,
        attainment_i_interval: [0, 32],
        attainment_f_interval: [0, 32],
        scope: "The complete finite negative companion tree checks the sharper bound at every state. Attaining paths are independently reversed under the deterministic magnitude map. No negative orbit conjecture is assumed.",
    }
}

#[derive(Serialize)]
struct CertRow {
    p: u64,
    t: u64,
    x: u64,
    f: u64,
    o: u64,
}

#[derive(Serialize)]
struct Excluded {
    f: u64,
    m: u64,
    reference_target: u64,
    predecessor: u64,
    even: u64,
    odd: u64,
}

#[derive(Serialize)]
struct SmallCertificate {
    positive_source_interval: [u64; 2],
    zero_source_also_checked: bool,
    nonvacuous_rows: Vec<CertRow>,
    excluded_case: Excluded,
    scope: &'static str,
}

fn small_paths_replay(counts: &mut Counts) -> SmallCertificate {
    let mut table = Vec::new();
    for p in 0..7u64 {
        let path = ordinary(&int(p), 8);
        assert!(path == paired(&int(p), 8));
        if p != 0 {
            assert!([1u64, 2, 4].iter().any(|&v| path[8] == int(v)));
        }
        assert!(path[..8].iter().all(|v| *v <= int(16)));
        for (t, x) in path[..8].iter().enumerate() {
            let (t, x) = (len(t), x.to_u64().expect("small"));
            for f in 0..3u64 {
                for o in 0..4u64 {
                    counts.add("small_certificate_tuples", 1);
                    let top = 2u64.pow(u32::try_from(f + 3).unwrap());
                    if 2 * o <= t && 3 * 2u64.pow(u32::try_from(f).unwrap()) <= x && x + 5 <= top && x + 8 != top {
                        assert!(pow(3, o) <= pow(2, f + t - o));
                        counts.add("nonvacuous_small_certificate_tuples", 1);
                        table.push(CertRow { p, t, x, f, o });
                    }
                }
            }
        }
        counts.add("small_ordinary_steps", 8);
    }
    // This failure explains the explicit exclusion of companion magnitude 8.
    assert!(inverse_tree(&int(8), 0).contains(&(int(3), 0, 2)));
    assert!(pow(2, 3) < pow(3, 2));
    SmallCertificate {
        positive_source_interval: [1, 6],
        zero_source_also_checked: true,
        nonvacuous_rows: table,
        excluded_case: Excluded { f: 1, m: 8, reference_target: 8, predecessor: 3, even: 0, odd: 2 },
        scope: "All tuples of the axiom-free kernel certificate are replayed. Magnitude 8 is impossible in the negative companion tree; allowing it would invalidate the reference multiplier inequality.",
    }
}

#[derive(Serialize)]
struct Reference {
    extra_budget_interval: [u64; 2],
    reference_box: &'static str,
    lifted_q_values: [u64; 3],
    scope: &'static str,
}

fn reference_replay(counts: &mut Counts) -> Reference {
    for s in 0..11u64 {
        let k = 2 * (s + 3);
        for f in 0..=s {
            let top = 5 * 2u64.pow(u32::try_from(f).unwrap());
            for m in 5..=top {
                if m == 8 {
                    continue;
                }
                let x = pow(2, f + 3) - m;
                let base = inverse_tree(&x, s - f);
                for (p, e, o) in &base {
                    assert!(*p >= int(3) && pow(3, *o) <= pow(2, f + e + o));
                    assert!(*o < k);
                }
                counts.add("reference_complete_trees", 1);
                counts.add("reference_tree_states", len(base.len()));
            }
            // Lift endpoints, a midpoint, and the smallest legal magnitude.
            let magnitudes: BTreeSet<u64> = [5, top, 5.max(top / 2)].into_iter().filter(|&m| m != 8).collect();
            for m in magnitudes {
                let x = pow(2, f + 3) - m;
                let base = inverse_tree(&x, s - f);
                for q in [1u64, 5, 17] {
                    let big_x = int(8) + pow(3, k) * q;
                    let b = pow(2, f) * &big_x - m;
                    let actual = inverse_tree(&b, s - f);
                    let lifted: Tree = base
                        .iter()
                        .map(|(p, e, o)| (p + pow(2, e + o) * pow(3, k - o) * (pow(2, f) * q), *e, *o))
                        .collect();
                    assert!(actual == lifted);
                    for (big_p, e, o) in &actual {
                        assert!(*big_p >= &big_x - 5);
                        assert!(last(big_p, e + 2 * o) == b);
                        counts.add("frontier_forward_steps", e + 2 * o);
                    }
                    counts.add("frontier_lifted_trees", 1);
                    counts.add("frontier_lifted_states", len(actual.len()));
                }
            }
        }
    }
    Reference {
        extra_budget_interval: [0, 10],
        reference_box: "Every f=0..s and m=5..5*2^f except m=8; even budget s-f.",
        lifted_q_values: [1, 5, 17],
        scope: "The reference inequality is checked over its entire stated finite box, including magnitudes not known to be negative companions. Lifted trees at selected magnitudes are complete, with forward replay of every state. Generic X=8+3^K*q here need not be a pure power of eight.",
    }
}

#[derive(Serialize)]
struct Splits {
    target_interval: [u64; 2],
    even_budget: u64,
    scope: &'static str,
}

fn split_replay(counts: &mut Counts) -> Splits {
    // Distinct words are retained here to test every chosen odd-count split.
    for b in 1..65i64 {
        let mut stack = vec![(b, String::new())];
        while let Some((p, word)) = stack.pop() {
            let (e, o) = (len(word.matches('E').count()), len(word.matches('O').count()));
            for l in 0..=o {
                let mut cut = 0;
                if l != 0 {
                    let mut seen = 0;
                    cut = word
                        .char_indices()
                        .find(|(_, c)| {
                            seen += i32::from(*c == 'O');
                            u64::try_from(seen).unwrap() == l
                        })
                        .map(|(j, _)| j + 1)
                        .unwrap();
                }
                let mut x = b;
                for letter in word[..cut].chars() {
                    x = if letter == 'E' { 2 * x } else { (2 * x - 1).div_euclid(3) };
                }
                let suffix = &word[cut..];
                let (a, c) = (len(word[..cut].matches('E').count()), len(suffix.matches('E').count()));
                assert!(a + c == e && len(suffix.matches('O').count()) == o - l);
                let x = BigInt::from(x);
                assert!(last(&BigInt::from(p), c + 2 * (o - l)) == x);
                assert!(last(&x, a + 2 * l) == BigInt::from(b));
                counts.add("word_split_checks", 1);
            }
            counts.add("split_inverse_words", 1);
            if e < 5 {
                stack.push((2 * p, format!("{word}E")));
            }
            if p % 3 == 2 {
                stack.push(((2 * p - 1).div_euclid(3), format!("{word}O")));
            }
        }
    }
    Splits {
        target_interval: [1, 64],
        even_budget: 5,
        scope: "Every finite inverse word in this range is split at every possible odd count. Both ordinary path segments are replayed independently.",
    }
}

#[derive(Serialize)]
struct LadderRow {
    s: u64,
    h: u64,
    #[serde(rename = "K")]
    k: u64,
    #[serde(rename = "R")]
    r: u64,
    source_bits: u64,
    prefix_clock: u64,
    target_visits: u64,
    complete_growing_prefix: bool,
    complete_inverse_i_interval: [u64; 2],
}

#[derive(Serialize)]
struct Ladders {
    rows: Vec<LadderRow>,
    scope: &'static str,
}

fn actual_ladder_replay(counts: &mut Counts) -> Ladders {
    let mut rows = Vec::new();
    let cases = [(0u64, 0u64, 12u64, None), (0, 1, 12, None), (1, 0, 10, None), (2, 0, 6, None), (3, 0, 4, Some(8u64)), (4, 0, 1, Some(3))];
    for (s, h, max_i, partial_blocks) in cases {
        let k = 2 * (s + 3);
        let big_r = 1 + 2 * 3u64.pow(u32::try_from(k).unwrap()) * (h + 1);
        let big_x = shl(int(1), 3 * big_r);
        let n: BigInt = &big_x - 5;
        assert!(((&big_x - 8) % pow(3, k)) == int(0));
        let mut x = n.clone();
        let mut visited = 0u64;
        let blocks = partial_blocks.unwrap_or(big_r);
        for i in 0..blocks {
            // Stream the complete ordinary prefix without retaining large paths.
            let path = ordinary(&x, 5);
            assert!(path == paired(&x, 5));
            assert!(path.iter().all(|v| *v >= n));
            for (j, value) in path[..5].iter().enumerate() {
                assert!((value % 27 == int(20)) == (i > 0 && j == 2));
                counts.add("actual_prefix_residue_checks", 1);
            }
            let mut u = x.clone();
            let mut word = String::new();
            for _ in 0..3 {
                if u.bit(0) {
                    word.push('O');
                    u = (&u * 3 + 1) / 2;
                } else {
                    word.push('E');
                    u = &u / 2;
                }
            }
            assert!(word == "OOE" && u == path[5]);
            assert!((&x + 5) % 8 == int(0));
            assert!(u == int(9) * ((&x + 5) / 8) - 5);
            if i != 0 {
                visited += 1;
            }
            if i <= max_i {
                let b = path[2].clone();
                assert!(b == shl(pow(3, 2 * i + 1), 3 * (big_r - i) - 1) - 7);
                let tree = inverse_tree(&b, i + s);
                assert!(tree.iter().map(|(p, _, _)| p).min().unwrap() == &n);
                assert!(tree.contains(&(n.clone(), i, 2 * i + 1)));
                for (p, e, o) in &tree {
                    assert!(last(p, e + 2 * o) == b);
                    counts.add("actual_tree_forward_steps", e + 2 * o);
                }
                counts.add("actual_complete_inverse_queries", 1);
                counts.add("actual_inverse_states", len(tree.len()));
            }
            counts.add("actual_ordinary_prefix_steps", 5);
            counts.add("actual_shortcut_prefix_steps", 3);
            x = u;
        }
        assert!(x == shl(int(9).pow(u32::try_from(blocks).unwrap()), 3 * (big_r - blocks)) - 5 && visited == blocks - 1);
        counts.add("actual_target_visits", visited);
        counts.add(if partial_blocks.is_none() { "actual_full_prefixes" } else { "actual_partial_prefixes" }, 1);
        rows.push(LadderRow {
            s,
            h,
            k,
            r: big_r,
            source_bits: n.magnitude().bits(),
            prefix_clock: 5 * blocks,
            target_visits: visited,
            complete_growing_prefix: partial_blocks.is_none(),
            complete_inverse_i_interval: [0, max_i],
        });
        println!("Streamed positive prefix: s={s}, R={big_r}, blocks={blocks}");
    }
    Ladders {
        rows,
        scope: "Every state of each listed ordinary prefix is replayed. The first four examples cover the entire growing ladder; the last two cover only the stated initial blocks. Complete inverse optimization is restricted to the explicitly listed early indices; the theorem for all visits is a separate kernel proof. No eventual convergence of these sources is inferred.",
    }
}

#[derive(Serialize)]
struct Modular {
    s_interval: [u64; 2],
    h_interval: [u64; 2],
    scope: &'static str,
}

fn modular_replay(counts: &mut Counts) -> Modular {
    let eight = BigUint::from(8u32);
    for s in 0..129u64 {
        let k = 2 * (s + 3);
        let m = pow(3, k).magnitude().clone();
        for h in 0..32u32 {
            let r: BigUint = &m * 2u32 * (h + 1) + 1u32;
            assert!(r >= BigUint::from(3u32) && r.bit(0) && BigUint::from(h) < r);
            assert!(eight.modpow(&r, &m) == eight);
            counts.add("modular_window_checks", 1);
        }
    }
    Modular {
        s_interval: [0, 128],
        h_interval: [0, 31],
        scope: "Only exponents and congruences are computed here. Except for the six separately listed streamed examples, no source 8**R-5 is materialized in this section.",
    }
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

/// The regex `^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)` with `re.M`.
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

/// The names matched by `^theorem (\w+)` with `re.M`.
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
            assert!(text.contains("'MinimumLadderWindow.finite_small_paths' does not depend on any axioms"));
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
struct Replay {
    status: &'static str,
    counts: Counts,
    shadows: Shadows,
    small_certificate: SmallCertificate,
    reference_and_lift: Reference,
    word_splits: Splits,
    actual_ladders: Ladders,
    modular_families: Modular,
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
    let directory = env::temp_dir().join(format!("collatz-ladder-window-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

/// The options `--lean PATH` (default `lean`) and `--threads N` (default `min(16, cpu count)`), as argparse reads them.
fn options() -> (String, u64) {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut lean = "lean".to_string();
    let mut threads = u64::try_from(cpus.min(16)).unwrap();
    let usage = || -> ! {
        eprintln!("usage: verify-minimum-ladder-window [--lean LEAN] [--threads THREADS]");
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
    assert!(sources.len() == 32 && sources.iter().collect::<BTreeSet<_>>().len() == 32);
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources, &lean, threads));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let shadows = shadow_replay(&mut counts);
    println!("Independent replay passed: shadows");
    let small_certificate = small_paths_replay(&mut counts);
    println!("Independent replay passed: small_certificate");
    let reference_and_lift = reference_replay(&mut counts);
    println!("Independent replay passed: reference_and_lift");
    let word_splits = split_replay(&mut counts);
    println!("Independent replay passed: word_splits");
    let actual_ladders = actual_ladder_replay(&mut counts);
    println!("Independent replay passed: actual_ladders");
    let modular_families = modular_replay(&mut counts);
    println!("Independent replay passed: modular_families");
    save(
        out.join("replay.json"),
        &Replay {
            status: "passed",
            counts: counts.clone(),
            shadows,
            small_certificate,
            reference_and_lift,
            word_splits,
            actual_ladders,
            modular_families,
        },
    );
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, MODULE_PATH, NOTE, PRIOR].map(String::from));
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
        axiom_free_roots: ["finite_small_paths"],
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: [
            "Shadow(e,o,m) has m>=5, o<=2e+1, and m<=7*2^(e-floor(o/2)) for even o, or 5*2^(e-floor(o/2)) for odd o. At e=i+f,o=2i+1 the latter bound is sharp. Magnitude 8 is excluded.",
            "Every inverse word splits at any prescribed odd count not exceeding its total.",
            "For 5<=m<=5*2^f, m!=8, and x+m=2^(f+3), every positive inverse predecessor p of x has p>=3 and multiplier 2^(e+o)/3^o>=2^(-f).",
            "For odd R>=3, 8^R=8+3^K*q and K>=2*(s+3), every target b_i, i<R, has exact inverse minimum 8^R-5 at even budget i+s.",
            "The explicit family K=2*(s+3), R=1+2*3^K*(h+1) satisfies those hypotheses. The ordinary prefix minimum through clock 5R is the source, with exactly R-1 residue-20 visits before that clock.",
            "For every fixed extra budget, visit-count bound and source bound, one source exceeds the bound and has a longer complete growing prefix where all of its targets resist that extra budget simultaneously.",
        ],
        external_dependency: "No external mathematical premise. Lean 4.33.1 and its standard libraries; no installation or credential access in this continuation.",
        finite_scope_limit: "Full ordinary prefixes and bounded inverse-tree queries have separate explicit ranges. Large family exponents are also checked modularly. Numerical queries do not establish the parameterized all-visit statement; that statement is kernel proved.",
        not_proved: [
            "A fixed extra budget fails at every later target after the growing prefix ends.",
            "A single source has infinitely many obstructed visits or diverges.",
            "Universal convergence of the constructed family, a least-counterexample occurrence theorem, or the cap/residual bounds.",
            "Exclusion of all nontrivial cycles or divergent orbits, or the Collatz conjecture.",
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
