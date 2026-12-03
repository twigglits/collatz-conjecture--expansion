//! Checks a sparse altered Collatz map (not a counterexample to the actual map): fresh Lean builds
//! of two files with an axiom audit, exact finite replays (structure, inverse branches, safe
//! ancestors, finite classification, prefix coupling), and revalidation of the prior external
//! predecessor-density artifacts. It reproduces the output of the Python script
//! `verify_sparse_collatz_perturbation.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-sparse-collatz-perturbation.rs";
const OUT_DIR: &str = "results/sparse-collatz-perturbation";
const SOURCE: &str = "lean/SparseCollatzPerturbation.lean";
const THEOREMS: [&str; 20] = [
    "spine_power", "partner_between", "swap_involutive", "swap_parity",
    "unchanged_below", "step_spine", "step_partner", "escape_even",
    "escape_odd", "escape_never_one", "differs_from_collatz", "known_cycle",
    "hits_spine_never_one", "unchanged_prefix", "predecessor_iff",
    "multiple_three_fibre", "old_trap_closed", "unchanged_safe_basin",
    "safe_ancestor", "inherited_unit_basin",
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root_path(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

// ---------------------------------------------------------------- arbitrary-size integers

/// An integer of any size as a JSON number.
struct J(BigUint);

impl Serialize for J {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn is_odd(n: &BigUint) -> bool {
    n.bit(0)
}

fn original(n: &BigUint) -> BigUint {
    if is_odd(n) { n * 3u32 + 1u32 } else { n >> 1u32 }
}

fn spine(j: u64) -> BigUint {
    ((BigUint::one() << (6 * j + 16)) - 1u32) / 3u32
}

fn partner(j: u64) -> BigUint {
    (spine(j + 1) * 2u32 - 1u32) / 3u32
}

/// Finite search through increasing pairs, independent of Lean choice.
fn swap(t: u64, n: &BigUint) -> BigUint {
    let mut a = spine(t);
    while &a <= n {
        let next_a = &a * 64u32 + 21u32;
        let b = (&next_a * 2u32 - 1u32) / 3u32;
        if *n == a {
            return b;
        }
        if *n == b {
            return a;
        }
        a = next_a;
    }
    n.clone()
}

fn altered(t: u64, n: &BigUint) -> BigUint {
    original(&swap(t, n))
}

fn modifications(t: u64, bound: &BigUint) -> Vec<BigUint> {
    let mut rows = Vec::new();
    let mut j = t;
    while &spine(j) <= bound {
        rows.push(spine(j));
        if &partner(j) <= bound {
            rows.push(partner(j));
        }
        j += 1;
    }
    rows
}

// ---------------------------------------------------------------- machine-size integers

fn original_u(n: u128) -> u128 {
    if n & 1 == 1 { n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") } else { n / 2 }
}

fn original_shortcut_u(n: u128) -> u128 {
    if n & 1 == 1 {
        n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2
    } else {
        n / 2
    }
}

fn spine_u(j: u32) -> u128 {
    assert!(6 * j + 16 < 127);
    ((1u128 << (6 * j + 16)) - 1) / 3
}

fn partner_u(j: u32) -> u128 {
    (2 * spine_u(j + 1) - 1) / 3
}

fn swap_u(t: u32, n: u128) -> u128 {
    let mut a = spine_u(t);
    while a <= n {
        let next_a = a.checked_mul(64).and_then(|v| v.checked_add(21)).expect("no overflow");
        let b = (2 * next_a - 1) / 3;
        if n == a {
            return b;
        }
        if n == b {
            return a;
        }
        a = next_a;
    }
    n
}

fn altered_u(n: u128) -> u128 {
    original_u(swap_u(0, n))
}

fn altered_shortcut_u(n: u128) -> u128 {
    original_shortcut_u(swap_u(0, n))
}

fn spine_index(n: u128) -> Option<u32> {
    let q = n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow");
    if q > 0 && q & (q - 1) == 0 {
        let e = 127 - q.leading_zeros();
        if e >= 16 && (e - 16) % 6 == 0 {
            return Some((e - 16) / 6);
        }
    }
    None
}

/// The number of entries of `modifications(0, bound)`, and the entries themselves.
fn modifications_u(bound: u128) -> Vec<u128> {
    let mut rows = Vec::new();
    let mut j = 0;
    while spine_u(j) <= bound {
        rows.push(spine_u(j));
        if partner_u(j) <= bound {
            rows.push(partner_u(j));
        }
        j += 1;
    }
    rows
}

// ---------------------------------------------------------------- replays

#[derive(Serialize)]
struct Structure {
    counts: Counter,
    base_maximum_state: u64,
    base_direct_steps: u64,
    first_spine: Vec<J>,
    first_partners: Vec<J>,
}

fn structural_checks() -> Structure {
    let mut counts = Counter::new();
    for j in 0..128u64 {
        let (a, b, nxt) = (spine(j), partner(j), spine(j + 1));
        let power = BigUint::one() << (6 * j + 16);
        assert!(nxt == &a * 64u32 + 21u32 && &a * 3u32 + 1u32 == power);
        assert!(&a % 12u32 == big(5) && &b % 4u32 == big(3) && a < b && b < nxt);
        assert!(original(&a) == power);
        assert!(original(&b) == &nxt * 2u32);
        for t in [0, j, j + 1] {
            assert!(swap(t, &swap(t, &a)) == a);
            assert!(swap(t, &swap(t, &b)) == b);
            assert!(altered(t, &a) == if j >= t { &nxt * 2u32 } else { original(&a) });
            assert!(altered(t, &b) == if j >= t { power.clone() } else { original(&b) });
            counts.add("large_index_swap_cases", 1);
        }
    }
    for t in [0u64, 1, 4] {
        for bits in 1..=1024u64 {
            let bound = (BigUint::one() << bits) - 1u32;
            let support = modifications(t, &bound);
            let distinct: HashSet<&BigUint> = support.iter().collect();
            assert!(support.len() == distinct.len());
            assert!(u64::try_from(support.len()).unwrap() <= 2 * (1 + (bits - 1) / 6));
            assert!(support.iter().all(|n| altered(t, n) != original(n)));
            counts.add("sparse_support_cutoffs", 1);
        }
        let mut x = spine(t);
        for k in 0..256u64 {
            let expected = if k % 2 == 0 { spine(t + k / 2) } else { spine(t + k / 2 + 1) * 2u32 };
            assert!(x == expected && x > BigUint::one());
            x = altered(t, &x);
            counts.add("escaping_path_states", 1);
        }
    }
    let (mut maximum, mut steps) = (0u128, 0u64);
    let base = spine_u(0);
    for n in 1..=64u128 {
        let mut x = n;
        while x != 1 {
            assert!(x < base && altered_u(x) == original_u(x));
            maximum = maximum.max(x);
            steps += 1;
            x = original_u(x);
        }
        counts.add("unchanged_base_sources", 1);
    }
    assert!(maximum == 9232);
    Structure {
        counts,
        base_maximum_state: u64::try_from(maximum).unwrap(),
        base_direct_steps: steps,
        first_spine: (0..4).map(|j| J(spine(j))).collect(),
        first_partners: (0..4).map(|j| J(partner(j))).collect(),
    }
}

#[derive(Serialize)]
struct Inverse {
    enumerated_sources: u64,
    ordinary_targets: u64,
    shortcut_targets: u64,
    changed_sources_in_enumeration: Vec<u64>,
    scope: &'static str,
}

fn index(n: u128) -> usize {
    usize::try_from(n).unwrap()
}

fn inverse_checks() -> Inverse {
    let (raw_cutoff, shortcut_cutoff) = (65536u128, 32768u128);
    let source_cutoff = 16 * raw_cutoff + 16;
    let mut raw_seen: Vec<Vec<u128>> = vec![Vec::new(); index(raw_cutoff) + 1];
    let mut shortcut_seen: Vec<Vec<u128>> = vec![Vec::new(); index(shortcut_cutoff) + 1];
    let mut changed = Vec::new();
    for n in 1..=source_cutoff {
        let s = swap_u(0, n);
        assert!(swap_u(0, s) == n && s % 2 == n % 2);
        if s != n {
            changed.push(n);
        }
        let a = original_u(s);
        if a <= raw_cutoff {
            raw_seen[index(a)].push(n);
        }
        let u = if n & 1 == 1 { a / 2 } else { a };
        if u <= shortcut_cutoff {
            shortcut_seen[index(u)].push(n);
        }
    }
    assert!(changed == modifications_u(source_cutoff));
    for a in 1..=raw_cutoff {
        let mut expected = vec![2 * a];
        if a % 6 == 4 {
            expected.push(swap_u(0, (a - 1) / 3));
        }
        assert!(expected.iter().all(|&n| n <= source_cutoff));
        expected.sort();
        assert!(expected == raw_seen[index(a)], "{a}");
        if a % 3 == 0 {
            assert!(raw_seen[index(a)] == vec![2 * a]);
        }
    }
    for a in 1..=shortcut_cutoff {
        let mut expected = vec![2 * a];
        if a % 3 == 2 {
            expected.push(swap_u(0, (2 * a - 1) / 3));
        }
        assert!(expected.iter().all(|&n| n <= source_cutoff));
        expected.sort();
        assert!(expected == shortcut_seen[index(a)], "{a}");
    }
    Inverse {
        enumerated_sources: u64::try_from(source_cutoff).unwrap(),
        ordinary_targets: u64::try_from(raw_cutoff).unwrap(),
        shortcut_targets: u64::try_from(shortcut_cutoff).unwrap(),
        changed_sources_in_enumeration: changed.iter().map(|&n| u64::try_from(n).unwrap()).collect(),
        scope: "Forward enumeration agrees with both exact inverse formulas over these cutoffs; the universal formulas are kernel results.",
    }
}

fn safe_ancestor_checks() -> Counter {
    let mut counts = Counter::new();
    let mut roots: Vec<BigUint> = (1..=8192u64).map(big).collect();
    for k in [64u32, 128, 256] {
        for d in [0u32, 1, 5] {
            roots.push((BigUint::one() << k) + d);
        }
    }
    for a in &roots {
        if (a % 3u32).is_zero() {
            continue;
        }
        let e = (6..12u32)
            .find(|e| ((BigUint::one() << *e) * a % 9u32) == big(4))
            .expect("exponent exists");
        let product = (BigUint::one() << e) * a;
        let c = (&product - 1u32) / 3u32;
        assert!(c > BigUint::one() && &c % 12u32 == BigUint::one() && &c * 3u32 + 1u32 == product);
        for t in [0u64, 1, 4] {
            let mut x = c.clone();
            for _ in 0..=e {
                x = altered(t, &x);
            }
            assert!(x == *a, "{t} {a}");
            counts.add("safe_ancestor_paths", 1);
        }
    }
    for n in 1..=4096u128 {
        let mut path = vec![n];
        let mut x = n;
        while x != 1 {
            x = original_u(x);
            path.push(x);
            assert!(path.len() < 10000);
        }
        let good: Vec<usize> = path.iter().enumerate().filter(|&(_, &c)| c > 1 && c % 12 == 1).map(|(i, _)| i).collect();
        counts.add("safe_target_occurrences", u64::try_from(good.len()).unwrap());
        if let Some(&last) = good.iter().max() {
            let mut x = n;
            for item in path.iter().take(last + 1) {
                assert!(x == *item, "{n}");
                x = altered_u(x);
                counts.add("unchanged_safe_prefix_states", 1);
            }
        }
    }
    counts
}

#[derive(Serialize)]
struct Population {
    cutoff: u64,
    proved_escape_sources: u64,
    proved_one_sources: u64,
}

#[derive(Serialize)]
struct Classification {
    source_cutoff: u64,
    checked_state_rows: u64,
    direct_sources: u64,
    direct_steps: u64,
    populations: Vec<Population>,
    scope: &'static str,
}

fn classify_finite() -> Classification {
    let cutoff = 1u128 << 18;
    // label 0 reaches one; label 1 enters the kernel-proved escaping family.
    let mut rows: HashMap<u128, (u8, u64)> = HashMap::new();
    rows.insert(1, (0, 0));
    for n in 1..=cutoff {
        let (mut x, mut path, mut seen) = (n, Vec::new(), HashSet::new());
        while !rows.contains_key(&x) {
            if spine_index(x).is_some() {
                rows.insert(x, (1, 0));
                break;
            }
            assert!(!seen.contains(&x), "unclassified cycle {n} {x}");
            assert!(path.len() < 10000, "unresolved path {n}");
            seen.insert(x);
            path.push(x);
            x = altered_u(x);
        }
        let (label, mut time_to_mark) = rows[&x];
        for &y in path.iter().rev() {
            time_to_mark += 1;
            rows.insert(y, (label, time_to_mark));
        }
    }
    for (&n, &(label, t)) in &rows {
        if t == 0 {
            assert!((n == 1 && label == 0) || (spine_index(n).is_some() && label == 1));
        } else {
            let (next_label, next_time) = rows[&altered_u(n)];
            assert!(label == next_label && t == next_time + 1);
        }
    }
    let mut direct_steps = 0u64;
    for n in 1..=4096u128 {
        let (mut x, mut t) = (n, 0u64);
        while x != 1 && spine_index(x).is_none() {
            x = altered_u(x);
            t += 1;
            assert!(t < 10000);
        }
        assert!(rows[&n] == (u8::from(x != 1), t));
        direct_steps += t;
    }
    let mut populations = Vec::new();
    for bits in [6u32, 10, 14, 16, 18] {
        let limit = 1u128 << bits;
        let escape: u64 = (1..=limit).map(|n| u64::from(rows[&n].0)).sum();
        let limit = u64::try_from(limit).unwrap();
        populations.push(Population { cutoff: limit, proved_escape_sources: escape, proved_one_sources: limit - escape });
    }
    Classification {
        source_cutoff: u64::try_from(cutoff).unwrap(),
        checked_state_rows: u64::try_from(rows.len()).unwrap(),
        direct_sources: 4096,
        direct_steps,
        populations,
        scope: "Finite exact classification using a proved infinite tail; no density value is inferred.",
    }
}

#[derive(Serialize)]
struct PrefixRow {
    depth: u32,
    sources_with_old_prefix_modification: u64,
    histogram_l1_count: u64,
    inverse_fibre_union_bound: u64,
    modified_inputs_below_envelope: u64,
}

#[derive(Serialize)]
struct PrefixCoupling {
    source_cutoff: u64,
    depth: u32,
    checked_source_steps: u64,
    rows: Vec<PrefixRow>,
    scope: &'static str,
}

fn prefix_coupling_checks() -> PrefixCoupling {
    let (x_count, depth) = (65536u64, 12u32);
    let size = usize::try_from(x_count).unwrap();
    let mut raw: Vec<u128> = (1..=u128::from(x_count)).collect();
    let mut modified = raw.clone();
    let (mut word_raw, mut word_mod) = (vec![0u32; size], vec![0u32; size]);
    let mut bad = vec![false; size];
    let mut rows = Vec::new();
    for k in 1..=depth {
        for i in 0..size {
            word_raw[i] |= u32::try_from(raw[i] & 1).unwrap() << (k - 1);
            word_mod[i] |= u32::try_from(modified[i] & 1).unwrap() << (k - 1);
            bad[i] |= swap_u(0, raw[i]) != raw[i];
            raw[i] = original_shortcut_u(raw[i]);
            modified[i] = altered_shortcut_u(modified[i]);
            if !bad[i] {
                assert!(raw[i] == modified[i] && word_raw[i] == word_mod[i]);
            }
            if modified[i] % 3 == 0 {
                assert!(u128::try_from(i + 1).unwrap() == (1u128 << k) * modified[i]);
            }
        }
        let words = 1usize << k;
        let (mut histogram_raw, mut histogram_mod) = (vec![0u64; words], vec![0u64; words]);
        for i in 0..size {
            histogram_raw[usize::try_from(word_raw[i]).unwrap()] += 1;
            histogram_mod[usize::try_from(word_mod[i]).unwrap()] += 1;
        }
        let fibre = x_count >> k;
        assert!(histogram_raw.iter().any(|&c| c > 0) && histogram_raw.iter().all(|&c| c == 0 || c == fibre));
        let discrepancy_twice: u64 = histogram_raw.iter().zip(&histogram_mod).map(|(&r, &m)| r.abs_diff(m)).sum();
        let bad_count = u64::try_from(bad.iter().filter(|&&b| b).count()).unwrap();
        let support = u64::try_from(modifications_u((1u128 << k) * u128::from(x_count)).len()).unwrap();
        let upper = support * ((1u64 << k) - 1);
        assert!(discrepancy_twice <= 2 * bad_count && bad_count <= upper);
        rows.push(PrefixRow {
            depth: k,
            sources_with_old_prefix_modification: bad_count,
            histogram_l1_count: discrepancy_twice,
            inverse_fibre_union_bound: upper,
            modified_inputs_below_envelope: support,
        });
    }
    PrefixCoupling {
        source_cutoff: x_count,
        depth,
        checked_source_steps: x_count * u64::from(depth),
        rows,
        scope: "Exact finite prefix coupling; the growing-floor asymptotic and fixed-depth limits are written arguments.",
    }
}

// ---------------------------------------------------------------- Lean builds

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-sparse-perturbation-')`.
fn temp_dir() -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-sparse-perturbation-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if i > 0 && text.as_bytes()[i - 1] != b'\n' {
            match text[i..].find('\n') {
                Some(k) => i += k + 1,
                None => break,
            }
            continue;
        }
        let step = text[i..].chars().next().unwrap().len_utf8();
        if text.as_bytes()[i] == b'\'' {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(r) = rest.strip_prefix(" depends on axioms:") {
                    let r2 = r.trim_start();
                    if let Some(inner) = r2.strip_prefix('[') {
                        if let Some(k) = inner.find(']') {
                            blocks.push((name.to_owned(), inner[..k].to_owned()));
                            i = text.len() - (inner.len() - k - 1);
                            continue;
                        }
                    }
                } else if rest.starts_with(" does not depend on any axioms") {
                    blocks.push((name.to_owned(), String::new()));
                    i = end + 1 + " does not depend on any axioms".len();
                    continue;
                }
            }
        }
        i += step;
    }
    blocks
}

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(t.as_secs()).unwrap(), t.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00",
        rem / 3600, rem / 60 % 60, rem % 60
    )
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: PyFloat,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn stem(source: &str) -> &str {
    Path::new(source).file_stem().unwrap().to_str().unwrap()
}

fn build_lean() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n").trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in ["CollatzContradiction.lean", SOURCE] {
        let obj = directory.0.join(format!("{}.olean", stem(source)));
        let log = root_path(OUT_DIR).join(format!("{}.log", stem(source)));
        let command: Vec<String> =
            ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()].to_vec();
        let start = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let reports = axiom_blocks(&text);
        assert!(!reports.is_empty());
        for (name, axioms) in &reports {
            assert!(
                axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)),
                "{name}"
            );
        }
        if source == SOURCE {
            assert!(reports.len() == THEOREMS.len());
            let names: BTreeSet<&str> = reports.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("SparseCollatzPerturbation.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
        }
        // `round(seconds, 3)`.
        let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root_path(source)),
            command,
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: PyFloat(elapsed),
            log: format!("{OUT_DIR}/{}.log", stem(source)),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct External {
    record: &'static str,
    record_sha256: String,
    status: String,
    finished_at_utc: String,
    revalidated_module_artifact_triples: usize,
    recompiled: bool,
    axiom_lines: Vec<String>,
}

fn read_json(name: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(root_path(name)).unwrap()).unwrap()
}

fn external_evidence() -> External {
    let name = "results/predecessor-density-review/verification.json";
    let record = read_json(name);
    assert!(record["status"] == "passed" && record["density_one_convergence_proved"] == false);
    // Revalidate the local artifacts from the completed replay, without rebuilding it.
    let assembled = PathBuf::from(record["assembled"].as_str().unwrap());
    let builds = record["builds"].as_array().unwrap();
    for b in builds {
        let source = assembled.join(format!("{}.lean", b["module"].as_str().unwrap().replace('.', "/")));
        let command = b["command"].as_array().unwrap();
        let position = command.iter().position(|c| c == "-o").unwrap();
        let obj = PathBuf::from(command[position + 1].as_str().unwrap());
        assert!(digest(&source) == b["source_sha256"].as_str().unwrap(), "{}", source.display());
        assert!(digest(&root_path(b["log"].as_str().unwrap())) == b["log_sha256"].as_str().unwrap(), "{}", b["log"]);
        assert!(digest(&obj) == b["olean_sha256"].as_str().unwrap(), "{}", obj.display());
    }
    External {
        record: name,
        record_sha256: digest(&root_path(name)),
        status: record["status"].as_str().unwrap().to_owned(),
        finished_at_utc: record["finished_at_utc"].as_str().unwrap().to_owned(),
        revalidated_module_artifact_triples: builds.len(),
        recompiled: false,
        axiom_lines: record["axiom_lines"].as_array().unwrap().iter().map(|l| l.as_str().unwrap().to_owned()).collect(),
    }
}

// ---------------------------------------------------------------- records

#[derive(Serialize)]
struct Replay {
    structure: Structure,
    inverse: Inverse,
    safe_ancestors: Counter,
    classification: Classification,
    prefix_coupling: PrefixCoupling,
}

#[derive(Serialize, Clone)]
struct FiniteScope<'a> {
    structure: &'a Counter,
    inverse: &'a Inverse,
    safe_ancestors: &'a Counter,
    classification: &'a Classification,
    prefix_source_steps: u64,
}

#[derive(Serialize)]
struct Verification<'a> {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    audited_kernel_theorems: [&'static str; 20],
    external_predecessor_input: External,
    prior_artifact_hashes_revalidated: usize,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 5],
    finite_scope: FiniteScope<'a>,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_theorem_roots: usize,
    finite_scope: FiniteScope<'a>,
    collatz_status: &'static str,
}

fn main() {
    let out = root_path(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior = "results/prefix-coalescence/verification.json";
    let prior_data = read_json(prior);
    let prior_hashes = prior_data["sha256"].as_object().unwrap();
    for (p, h) in prior_hashes {
        assert!(digest(&root_path(p)) == h.as_str().unwrap(), "{p}");
    }
    let external = external_evidence();
    println!("Prior external replay artifacts revalidated: {}", external.revalidated_module_artifact_triples);
    let (version, builds) = build_lean();
    let replay = {
        let structure = structural_checks();
        println!("Exact replay passed: structure");
        let inverse = inverse_checks();
        println!("Exact replay passed: inverse");
        let safe_ancestors = safe_ancestor_checks();
        println!("Exact replay passed: safe_ancestors");
        let classification = classify_finite();
        println!("Exact replay passed: classification");
        let prefix_coupling = prefix_coupling_checks();
        println!("Exact replay passed: prefix_coupling");
        Replay { structure, inverse, safe_ancestors, classification, prefix_coupling }
    };
    let replay_name = format!("{OUT_DIR}/replay.json");
    fs::write(root_path(&replay_name), pretty(&replay) + "\n").unwrap();
    let mut dependencies: Vec<String> = [
        SOURCE, "CollatzContradiction.lean", SELF_PATH, "docs/SPARSE-COLLATZ-PERTURBATION.md",
        "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/PREDECESSOR-DENSITY-REVIEW.md",
        "docs/FINITE-PATH-PACKING.md", prior,
    ]
    .map(str::to_owned)
    .to_vec();
    dependencies.push(external.record.to_owned());
    dependencies.push(replay_name);
    dependencies.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for p in &dependencies {
        sha256.insert(p, digest(&root_path(p)));
    }
    let finite_scope = FiniteScope {
        structure: &replay.structure.counts,
        inverse: &replay.inverse,
        safe_ancestors: &replay.safe_ancestors,
        classification: &replay.classification,
        prefix_source_steps: replay.prefix_coupling.checked_source_steps,
    };
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        audited_kernel_theorems: THEOREMS,
        external_predecessor_input: external,
        prior_artifact_hashes_revalidated: prior_hashes.len(),
        kernel_scope: [
            "An explicitly altered map with an all-depth escaping path and the unchanged known cycle.",
            "An involution of odd inputs, exact inverse branches, and pure-doubling fibres at multiples of three.",
            "Agreement below an arbitrarily large threshold and exact transport of safe original basins.",
            "Every unit target of the altered map contains a whole original unit-target predecessor basin.",
        ],
        written_scope: [
            "Positive predecessor lower density at every altered-map unit target, inherited from external PLD.",
            "Positive lower density of both convergence and escape for the altered map.",
            "A logarithmically sparse set of changed inputs; zero predecessor density at multiples of three.",
            "Conditional stability of the large-floor first-passage estimates under the sparse changes.",
            "Fixed-depth parity frequencies and finite-path packing persist, with the stated scopes.",
        ],
        finite_scope: finite_scope.clone(),
        not_proved: [
            "A positive-integer counterexample or complete proof for the ACTUAL Collatz map.",
            "Density one of actual Collatz convergence, or an estimate excluding its divergent components.",
            "An unconditional or kernel-checked natural-density first-passage theorem.",
            "An exact asymptotic convergence or escape fraction for the altered map.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: "passed",
            kernel_theorem_roots: THEOREMS.len(),
            finite_scope,
            collatz_status: "unresolved",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spine_and_partner_start_as_in_the_script() {
        assert_eq!(spine(0), big(21845));
        assert_eq!(spine_u(0), 21845);
        assert_eq!(partner(0), big(partner_u(0).try_into().unwrap()));
        assert_eq!(swap(0, &big(21845)), partner(0));
        assert_eq!(swap_u(0, 21845), partner_u(0));
        assert_eq!(spine_index(21845), Some(0));
    }

    #[test]
    fn axiom_blocks_read_both_forms() {
        let text = "'A.b' depends on axioms: [propext]\n'A.c' does not depend on any axioms\n";
        assert_eq!(axiom_blocks(text), vec![("A.b".into(), "propext".into()), ("A.c".into(), String::new())]);
    }
}
