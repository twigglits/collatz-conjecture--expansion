//! Kernel audit and independent forward/inverse checks of mixed ancestry: the Lean builds of the
//! 26 files behind it, the complete forward and inverse census of minimum predecessors among words
//! with at most one even-input shortcut step, the modular lifting family with exact prefixes and
//! four convergence replays.
//!
//! The finite censuses never instantiate a least counterexample. Unknown infinite minima are never
//! assigned from finite paths. It reproduces the output of the Python script
//! `verify_minimum_mixed_ancestry.py`.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-mixed-ancestry.rs";
const PRIORS: [&str; 3] = [
    "results/minimum-root-predecessors/verification.json",
    "results/minimum-critical-clock-lift/verification.json",
    "results/marked-preimage-audit/verification.json",
];
const NEW_SOURCE: &str = "lean/MinimumMixedAncestry.lean";
const THEOREMS: &[&str] = &[
    "word_minimum_transport",
    "least_word_predecessor",
    "least_word_affine_lower",
    "two_binary_below_ternary",
    "one_even_block",
    "one_even_global_transport",
    "one_even_root_predecessor",
    "least_one_even_predecessor",
    "doubled_nonterminal_has_no_odd_parent",
    "doubling_inverse_improves_iff",
    "maximal_doubling_inverse_residue",
    "least_not_four_mod_nine",
    "shortcut_append",
    "shortcut_odd_block",
    "one_even_shortcut_count",
    "mixed_lift_spec",
    "first_length_bounds",
    "mixed_family_congruence",
    "mixed_family_path",
    "mixed_family_one_even",
    "mixed_source_scale",
    "mixed_source_growth",
    "mixed_target_scale",
    "mixed_target_height",
    "linear_three_two",
    "mixed_family_height_factor",
    "one_even_beats_all_odd",
    "unbounded_mixed_improvement",
    "finite_mixed_witness",
    "finite_height_witness",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn is_odd(x: &BigUint) -> bool {
    x.bit(0)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// An exact integer written as a JSON number.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// A map whose entries keep the order they were inserted in, like a Python dict.
struct Ordered<K, V>(Vec<(K, V)>);

impl<K: Serialize, V: Serialize> Serialize for Ordered<K, V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

/// Python's `Counter` as `dict(counts)` shows it: keys in the order of their first increment.
#[derive(Clone, Default)]
struct Counts(Vec<(&'static str, u64)>);

impl Counts {
    fn add(&mut self, name: &'static str, amount: u64) {
        match self.0.iter_mut().find(|(k, _)| *k == name) {
            Some((_, v)) => *v = v.checked_add(amount).expect("no overflow"),
            None => self.0.push((name, amount)),
        }
    }
}

impl Serialize for Counts {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

fn direct_path(n: &BigUint, clock: u64) -> Vec<BigUint> {
    let mut values = vec![n.clone()];
    for _ in 0..clock {
        let x = values.last().unwrap();
        let next = if is_odd(x) { x * 3u32 + 1u32 } else { x >> 1usize };
        values.push(next);
    }
    values
}

/// The values after each shortcut step, the ordinary path they abbreviate, and the parities.
fn shortcut_path(n: &BigUint, clock: u64) -> (Vec<BigUint>, Vec<BigUint>, Vec<u8>) {
    let mut values = vec![n.clone()];
    let mut ordinary = vec![n.clone()];
    let mut parities = Vec::new();
    for _ in 0..clock {
        let x = values.last().unwrap().clone();
        parities.push(u8::from(is_odd(&x)));
        if is_odd(&x) {
            let t = &x * 3u32 + 1u32;
            let h = &t >> 1usize;
            ordinary.push(t);
            ordinary.push(h.clone());
            values.push(h);
        } else {
            let h = &x >> 1usize;
            ordinary.push(h.clone());
            values.push(h);
        }
    }
    (values, ordinary, parities)
}

fn valuation3(mut n: BigUint) -> (u64, BigUint) {
    assert!(!n.is_zero());
    let three = big(3);
    let mut k = 0;
    while (&n % &three).is_zero() {
        n /= &three;
        k += 1;
    }
    (k, n)
}

/// `valuation3` for the small integers of the census (all below 2^20).
fn valuation3_small(mut n: u64) -> (u32, u64) {
    assert!(n > 0);
    let mut k = 0;
    while n % 3 == 0 {
        n /= 3;
        k += 1;
    }
    (k, n)
}

#[derive(Serialize)]
struct CensusRow {
    target: u64,
    all_odd_minimum: u64,
    one_even_minimum: u64,
    first_odd_block: u32,
    last_odd_block: u32,
    ordinary_clock: u32,
}

#[derive(Serialize)]
struct Progression {
    cutoff: u64,
    strict_improvements: u64,
}

#[derive(Serialize)]
struct Census {
    complete_target_interval: [u64; 2],
    complete_forward_source_interval: [u64; 2],
    maximum_even_input_shortcut_steps: u64,
    rows: Vec<CensusRow>,
    progression_counts: Vec<Progression>,
    scope: &'static str,
}

fn inverse_census(counts: &mut Counts) -> Census {
    // Every quantity here is at most 2*(cutoff+1) times a few powers of three on paths, which the
    // BigUint path functions carry; the u64 values are below 2^20.
    let cutoff: u64 = 65536;
    let size = usize::try_from(cutoff).unwrap() + 1;
    let mut pure = vec![0u64; size];
    let mut mixed = vec![0u64; size];
    let mut rows = Vec::new();
    for b in 1..=cutoff {
        let (s, v) = valuation3_small(b + 1);
        let bi = usize::try_from(b).unwrap();
        pure[bi] = (1u64 << s) * v - 1;
        let mut best = pure[bi];
        let mut best_word = None;
        for j in 0..=s {
            let vj = (b + 1) / 3u64.pow(j);
            let (k, q) = valuation3_small((1u64 << (j + 1)) * vj - 1);
            let p = (1u64 << k) * q - 1;
            counts.add("one_even_inverse_branches", 1);
            if p < best {
                best = p;
                best_word = Some((k, j, q));
            }
        }
        mixed[bi] = best;
        counts.add("inverse_targets", 1);
        assert!((best < pure[bi]) == (pure[bi] % 9 == 4));
        counts.add("reduced_residue_criterion_comparisons", 1);
        if best < pure[bi] {
            counts.add("strict_one_even_improvements", 1);
            let (k, j, q) = best_word.unwrap();
            assert!(k >= 2 && q % 2 == 1 && best >= 1);
            let clock = 2 * k + 1 + 2 * j;
            let values = direct_path(&big(best), u64::from(clock));
            let (quick, paired, parities) = shortcut_path(&big(best), u64::from(k + 1 + j));
            assert!(values == paired && *values.last().unwrap() == big(b) && quick.last() == values.last());
            let mut expected = vec![1u8; usize::try_from(k).unwrap()];
            expected.push(0);
            expected.extend(vec![1u8; usize::try_from(j).unwrap()]);
            assert!(parities == expected);
            assert!(values.iter().min().unwrap() == &big(best));
            counts.add("strict_branch_ordinary_steps", u64::from(clock));
            if rows.len() < 12 || b == 152 {
                rows.push(CensusRow {
                    target: b,
                    all_odd_minimum: pure[bi],
                    one_even_minimum: best,
                    first_odd_block: k,
                    last_odd_block: j,
                    ordinary_clock: clock,
                });
            }
        }
    }
    // Independent FORWARD census: every source that could be a minimum predecessor of b<=cutoff
    // is itself <=cutoff. Stop before a second even-input shortcut step, and include every
    // preceding endpoint.
    let mut pure_forward: Vec<u64> = (0..=cutoff).collect();
    let mut mixed_forward: Vec<u64> = (0..=cutoff).collect();
    let guard = 4 * u64::from(u64::BITS - cutoff.leading_zeros()) + 8;
    for n in 1..=cutoff {
        let (mut x, mut evens, mut steps) = (n, 0, 0u64);
        loop {
            if x <= cutoff {
                let xi = usize::try_from(x).unwrap();
                mixed_forward[xi] = mixed_forward[xi].min(n);
                if evens == 0 {
                    pure_forward[xi] = pure_forward[xi].min(n);
                }
                counts.add("forward_in_range_endpoints", 1);
            }
            if x % 2 == 0 {
                if evens == 1 {
                    break;
                }
                evens += 1;
                x /= 2;
            } else {
                x = x.checked_mul(3).and_then(|t| t.checked_add(1)).expect("no overflow") / 2;
            }
            steps += 1;
            // Explicit diagnostic guard. A failure is not convergence.
            assert!(steps < guard);
        }
        counts.add("forward_sources", 1);
        counts.add("forward_shortcut_steps", steps);
    }
    assert!(pure == pure_forward && mixed == mixed_forward);
    counts.add("independent_minimum_comparisons", 2 * cutoff);
    let mut residue_counts = Vec::new();
    for exponent in 0..(u64::BITS - cutoff.leading_zeros()) {
        let bound = 1u64 << exponent;
        let mut total = 0u64;
        let mut scale = 1u64;
        let mut inverse_power = 1u64; // 2^-s modulo 9
        while scale <= bound + 1 {
            let q0 = (5 * inverse_power) % 9;
            let residue = scale * q0 - 1;
            let modulus = 9 * scale;
            if residue <= bound {
                total += (bound - residue) / modulus + 1;
            }
            scale *= 3;
            inverse_power = inverse_power * 5 % 9;
        }
        let direct = (1..=bound)
            .filter(|&b| mixed[usize::try_from(b).unwrap()] < pure[usize::try_from(b).unwrap()])
            .count() as u64;
        assert!(total == direct);
        counts.add("progression_union_counts", 1);
        residue_counts.push(Progression { cutoff: bound, strict_improvements: total });
    }
    Census {
        complete_target_interval: [1, cutoff],
        complete_forward_source_interval: [1, cutoff],
        maximum_even_input_shortcut_steps: 1,
        rows,
        progression_counts: residue_counts,
        scope: "Exact minimum among finite predecessor words with zero or at most one even-input shortcut step. These are not global orbit minima or a convergence census.",
    }
}

#[derive(Serialize)]
struct LiftRow {
    lift_index: u64,
    first_odd_block: u64,
    last_odd_block: u64,
    source_bits: u64,
    target_bits: u64,
    ordinary_clock: u64,
    source_is_prefix_minimum: bool,
    integer_height_factor: Big,
    all_odd_ancestors_exceed_source_plus_one: bool,
}

#[derive(Serialize)]
struct Lifts {
    modular_indices: [u64; 2],
    complete_exponent_period_indices: [u64; 2],
    exact_source_prefix_indices: [u64; 2],
    rows: Vec<LiftRow>,
    scope: &'static str,
}

fn lifting_checks(counts: &mut Counts) -> Lifts {
    let mut a = BigUint::zero();
    let mut rows = Vec::new();
    for j in 0..129u64 {
        let modulus = pow(2, j + 3);
        let nine_a = big(9).modpow(&a, &modulus);
        assert!(a < pow(2, j) && ((15u32 * &nine_a + 1u32) % &modulus).is_zero());
        counts.add("modular_lift_levels", 1);
        if j <= 12 {
            // Enumerate the whole exponent period independently of the lift.
            let mut residues = Vec::new();
            let mut nine = BigUint::one();
            for e in 0..(1u64 << j) {
                if ((15u32 * &nine + 1u32) % &modulus).is_zero() {
                    residues.push(big(e));
                }
                nine = nine * 9u32 % &modulus;
                counts.add("complete_exponent_residues", 1);
            }
            assert!(residues == [a.clone()]);
            counts.add("unique_lift_periods", 1);
        }
        let k_big = (&a + pow(2, j)) * 2u32 + 1u32;
        assert!(pow(2, j + 1) + 1u32 <= k_big && k_big < pow(2, j + 2) + 1u32);
        assert!(((5u32 * big(3).modpow(&k_big, &modulus) + 1u32) % &modulus).is_zero());
        if j <= 10 {
            let k = u64::try_from(&k_big).expect("k fits");
            let n = 5u32 * pow(2, k) - 1u32;
            let v = (5u32 * pow(3, k) + 1u32) / &modulus;
            let b = pow(3, j + 2) * &v - 1u32;
            let clock = 2 * k + 1 + 2 * (j + 2);
            let values = direct_path(&n, clock);
            let (quick, paired, parities) = shortcut_path(&n, k + 1 + j + 2);
            assert!(values == paired && *values.last().unwrap() == b && quick.last() == values.last());
            let mut expected = vec![1u8; usize::try_from(k).unwrap()];
            expected.push(0);
            expected.extend(vec![1u8; usize::try_from(j + 2).unwrap()]);
            assert!(parities == expected);
            assert!(values.iter().min().unwrap() == &n && &n + 2u32 < pow(2, k + 3));
            assert!(&modulus * (&b + 1u32) == pow(3, j + 2) * (5u32 * pow(3, k) + 1u32));
            assert!(24u32 * (&b + 1u32) * pow(2, j) >= 5u32 * pow(3, j) * pow(3, k + 3));
            for h in 0..=(j / 10) {
                assert!(big(h) * pow(3, k + 3) <= &b + 1u32);
                counts.add("family_height_factor_comparisons", 1);
            }
            let (depth, v3part) = valuation3(&b + 1u32);
            let minimum_all_odd = pow(2, depth) * &v3part - 1u32;
            if &b + 1u32 >= pow(3, k + 3) {
                assert!(minimum_all_odd >= &n + 2u32);
                counts.add("family_past_all_odd_barrier", 1);
            }
            counts.add("exact_family_prefixes", 1);
            counts.add("family_ordinary_steps", clock);
            counts.add("family_shortcut_steps", u64::try_from(parities.len()).unwrap());
            rows.push(LiftRow {
                lift_index: j,
                first_odd_block: k,
                last_odd_block: j + 2,
                source_bits: n.bits(),
                target_bits: b.bits(),
                ordinary_clock: clock,
                source_is_prefix_minimum: true,
                integer_height_factor: Big((&b + 1u32) / pow(3, k + 3)),
                all_odd_ancestors_exceed_source_plus_one: minimum_all_odd >= &n + 2u32,
            });
        }
        let next_modulus = &modulus * 2u32;
        let top_bit = ((15u32 * big(9).modpow(&a, &next_modulus) + 1u32) % &next_modulus) / &modulus;
        if !top_bit.is_zero() {
            a += pow(2, j);
        }
    }
    let indices = (0..513u64).chain([1024, 2048, 4096]);
    for j in indices {
        assert!(big(j + 2) * pow(2, j) <= 2u32 * pow(3, j));
        for h in [0, 1, j / 10] {
            if 10 * h <= j {
                assert!(24u32 * big(h) * pow(2, j) <= 5u32 * pow(3, j));
                counts.add("large_index_height_arithmetic", 1);
            }
        }
    }
    Lifts {
        modular_indices: [0, 128],
        complete_exponent_period_indices: [0, 12],
        exact_source_prefix_indices: [0, 10],
        rows,
        scope: "The modular checks at large indices do not construct or traverse sources of exponentially large bit length. All displayed source paths are finite prefixes; no global-minimum claim is inferred.",
    }
}

#[derive(Serialize)]
struct Witness {
    source: Big,
    first_arrival_at_one: u64,
}

#[derive(Serialize)]
struct Witnesses {
    rows: Vec<Witness>,
    scope: &'static str,
}

fn witness_checks(counts: &mut Counts) -> Witnesses {
    let mut rows = Vec::new();
    let cases = [("39", 34u64), ("152", 23), ("45035996273704959", 751), ("551968206708544316592375437", 632)];
    for (text, t) in cases {
        let n = BigUint::from_str(text).unwrap();
        let values = direct_path(&n, t);
        let one = BigUint::one();
        assert!(*values.last().unwrap() == one && !values[..values.len() - 1].contains(&one));
        // Independent backwards edge check, then shortcut traversal to first 1.
        for i in (0..values.len() - 1).rev() {
            let (x, y) = (&values[i], &values[i + 1]);
            assert!((*x == y * 2u32 && !is_odd(x)) || (x * 3u32 + 1u32 == *y && is_odd(x)));
        }
        let mut x = n.clone();
        let mut reconstructed = vec![n.clone()];
        while x != one {
            if is_odd(&x) {
                let t3 = &x * 3u32 + 1u32;
                let h = &t3 >> 1usize;
                reconstructed.push(t3);
                reconstructed.push(h.clone());
                x = h;
            } else {
                x >>= 1usize;
                reconstructed.push(x.clone());
            }
        }
        assert!(values == reconstructed);
        counts.add("kernel_convergence_witnesses_replayed", 1);
        counts.add("kernel_witness_ordinary_steps", t);
        rows.push(Witness { source: Big(n), first_arrival_at_one: t });
    }
    Witnesses {
        rows,
        scope: "These four arrivals are kernel proved; first-arrival minimality is separately checked in Python.",
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

/// The `'name' depends on axioms: [..]` or `'name' does not depend on any axioms` lines
/// of the Lean output, as the regex with the multiline flag found them.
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

/// The names in `^theorem (\w+)` matches of the source text.
fn theorem_names(text: &str) -> BTreeSet<String> {
    text.split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect()
}

fn build_lean(root: &Path, out: &Path, directory: &Path, sources: &[String]) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    let mut builds = Vec::new();
    for source in sources {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source.as_str()].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        if source == NEW_SOURCE {
            let names: BTreeSet<String> = roots.iter().map(|(n, _)| n.clone()).collect();
            let expected: BTreeSet<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            let written = fs::read_to_string(root.join(source)).unwrap();
            assert!(theorem_names(&written) == THEOREMS.iter().map(|t| t.to_string()).collect());
            assert!(text.contains("'MinimumMixedAncestry.finite_mixed_witness' does not depend on any axioms"));
            assert!(text.contains("'MinimumMixedAncestry.finite_height_witness' does not depend on any axioms"));
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.clone(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: elapsed,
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
    bounded_even_ancestry: Census,
    lift_family: Lifts,
    convergence_witnesses: Witnesses,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<&'static str, usize>,
    finite_replay_counts: Counts,
    kernel_scope: &'static str,
    written_scope: [&'static str; 2],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 2],
    sha256: Ordered<String, String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = i64::try_from(now.as_secs()).expect("time fits");
    let micros = now.subsec_micros();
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

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

/// A fresh private directory named like `tempfile.TemporaryDirectory(prefix=...)` makes one.
fn temp_directory() -> PathBuf {
    let alphabet: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789_".chars().collect();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut seed = nanos ^ (u128::from(std::process::id()) << 64);
    let mut suffix = String::new();
    for _ in 0..8 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let index = usize::try_from((seed >> 64) % alphabet.len() as u128).unwrap();
        suffix.push(alphabet[index]);
    }
    let directory = env::temp_dir().join(format!("collatz-mixed-ancestry-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-mixed-ancestry");
    fs::create_dir_all(&out).unwrap();
    let mut sources: Vec<String> = Vec::new();
    let mut authenticated: Vec<(&'static str, usize)> = Vec::new();
    for name in PRIORS {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(name)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(digest(&root.join(filename)) == expected.as_str().unwrap(), "{filename}");
        }
        authenticated.push((name, hashes.len()));
        for entry in record["builds"].as_array().unwrap() {
            let source = entry["source"].as_str().unwrap().to_string();
            if !sources.contains(&source) {
                sources.push(source);
            }
        }
    }
    sources.push(NEW_SOURCE.to_string());
    assert!(sources.len() == 26);
    let shown: Vec<String> = authenticated.iter().map(|(n, c)| format!("'{n}': {c}")).collect();
    println!("Prior hashes authenticated: {{{}}}", shown.join(", "));
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory, &sources));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let census = inverse_census(&mut counts);
    println!("Independent complete forward/inverse census passed.");
    let lifts = lifting_checks(&mut counts);
    println!("Modular lift and exact family prefixes passed.");
    let witnesses = witness_checks(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        bounded_even_ancestry: census,
        lift_family: lifts,
        convergence_witnesses: witnesses,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources.clone();
    files.extend([SELF_PATH, "docs/MINIMUM-MIXED-ANCESTRY.md"].map(String::from));
    files.extend(PRIORS.map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-mixed-ancestry/{n}")));
    // A Python dict keeps the first position of a repeated key.
    let mut entries: Vec<(String, String)> = Vec::new();
    for f in &files {
        if !entries.iter().any(|(k, _)| k == f) {
            entries.push((f.clone(), digest(&root.join(f))));
        }
    }
    let verification = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(authenticated),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Admissible mixed valuation words inherit the least-component lower bound. Two odd blocks separated by one even-input shortcut step have exact ordinary endpoint, prefix minimum, and parity count. The reduced-target arithmetic characterizes strict improvement and excludes least sources congruent to four modulo nine. Binary lifting constructs an unbounded family whose smaller mixed predecessor beats all all-odd ancestors beyond arbitrarily large multiples of their height barrier. Two axiom-free examples and four convergence arrivals are included.",
        written_scope: [
            "The exact finite optimization over one-even predecessor words, its reduced-residue criterion, and natural density one sixth of the improved target set.",
            "A bounded-extra-even height envelope, and its distinction from the nonuniform family.",
        ],
        external_dependency: "None. The Monks et al. sufficient-set paper is reviewed only to distinguish congruence reachability from a useful predecessor height bound.",
        finite_scope_limit: "Forward/inverse census minima are over words with at most one even-input shortcut step, not global Collatz minima. Large-index modular tests are not source censuses. The least-counterexample hypotheses remain uninstantiated.",
        not_proved: [
            "That any hypothetical least-counterexample orbit encounters an admissible mixed target with predecessor below that least source.",
            "A universal cap budget, exclusion of nontrivial cycles or divergence, or full Collatz.",
        ],
        sha256: Ordered(entries),
    };
    fs::write(out.join("verification.json"), json_text(&verification)).unwrap();
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
