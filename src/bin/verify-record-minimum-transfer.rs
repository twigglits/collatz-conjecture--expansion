//! Finite checks supporting the written record-minimum descent argument: a fresh Lean build and
//! axiom audit of `lean/RecordMinimumTransfer.lean`, then exact replays of the suffix-contracting
//! words and their fibres, the record minima of actual Collatz trajectories (all sources up to a
//! height and selected large ones), the stage inequalities, the binomial tails, the first passages
//! and the scale and geometric-tail arithmetic. The real probability assembly and asymptotic
//! conclusion remain written; no finite enumeration proves Collatz or the full analytic theorem.
//!
//! Reproduces the output of the Python script `verify_record_minimum_transfer.py`, which it replaces.

use collatz_search::python_float::{PyFloat, quotient, round};
use collatz_search::python_random::PyRandom;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-minimum-transfer";
const SOURCE: &str = "lean/RecordMinimumTransfer.lean";
const SELF_PATH: &str = "src/bin/verify-record-minimum-transfer.rs";
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn sha(path: &Path) -> String {
    hex(&fs::read(path).unwrap())
}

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

/// An exact fraction like Python's `Fraction`, except that it is reduced only when printed or
/// asked for its parts. The denominator is always positive. Comparisons cross-multiply.
#[derive(Clone)]
struct Frac {
    n: BigInt,
    d: BigInt,
}

impl Frac {
    fn new(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Frac {
        let (n, d) = (n.into(), d.into());
        assert!(!d.is_zero(), "zero denominator");
        if d < BigInt::zero() { Frac { n: -n, d: -d } } else { Frac { n, d } }
    }

    fn int(n: impl Into<BigInt>) -> Frac {
        Frac { n: n.into(), d: BigInt::one() }
    }

    fn add(&self, o: &Frac) -> Frac {
        Frac { n: &self.n * &o.d + &o.n * &self.d, d: &self.d * &o.d }
    }

    fn sub(&self, o: &Frac) -> Frac {
        Frac { n: &self.n * &o.d - &o.n * &self.d, d: &self.d * &o.d }
    }

    fn mul(&self, o: &Frac) -> Frac {
        Frac { n: &self.n * &o.n, d: &self.d * &o.d }
    }

    fn div(&self, o: &Frac) -> Frac {
        Frac::new(&self.n * &o.d, &self.d * &o.n)
    }

    /// The reduced numerator and denominator (non-negative values only are reduced here).
    fn parts(&self) -> (BigUint, BigUint) {
        assert!(self.n >= BigInt::zero(), "negative fraction");
        let (mut a, mut b) = (self.n.magnitude().clone(), self.d.magnitude().clone());
        if a.is_zero() {
            return (a, BigUint::one());
        }
        let shift = a.trailing_zeros().unwrap().min(b.trailing_zeros().unwrap());
        a >>= shift;
        b >>= shift;
        let (mut x, mut y) = (a.clone(), b.clone());
        while !y.is_zero() {
            let r = &x % &y;
            x = y;
            y = r;
        }
        a /= &x;
        b /= &x;
        (a, b)
    }

    fn to_f64(&self) -> f64 {
        quotient(&self.n, &self.d)
    }
}

impl PartialEq for Frac {
    fn eq(&self, o: &Frac) -> bool {
        &self.n * &o.d == &o.n * &self.d
    }
}

impl PartialOrd for Frac {
    fn partial_cmp(&self, o: &Frac) -> Option<Ordering> {
        Some((&self.n * &o.d).cmp(&(&o.n * &self.d)))
    }
}

/// Python's `str(Fraction)`: `n/d`, or `n` when the denominator is 1.
impl std::fmt::Display for Frac {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let (n, d) = self.parts();
        if d.is_one() { write!(f, "{n}") } else { write!(f, "{n}/{d}") }
    }
}

fn fr(n: u64, d: u64) -> Frac {
    Frac::new(n, d)
}

fn two_pow(e: u64) -> BigUint {
    BigUint::one() << e
}

fn pow3(e: u64) -> BigUint {
    BigUint::from(3u8).pow(u32::try_from(e).unwrap())
}

/// The text with the line ends that Python's text mode gives.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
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
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem / 60 % 60, rem % 60)
}

/// A temporary directory removed again when dropped, like `tempfile.TemporaryDirectory`.
struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> TempDir {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let path = env::temp_dir().join(format!("{prefix}{}_{nanos}", std::process::id()));
        fs::create_dir(&path).expect("could not create the temporary directory");
        TempDir(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Python's `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s, re.M)`.
fn axiom_roots(output: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < output.len() {
        let line = &output[at..];
        let mut next = line.find('\n').map_or(output.len(), |i| at + i + 1);
        if let Some(rest) = line.strip_prefix('\'')
            && let Some(end) = rest.find('\'')
            && end > 0
            && let Some(tail) = rest[end + 1..].strip_prefix(' ')
        {
            let name = rest[..end].to_string();
            if let Some(after) = tail.strip_prefix("depends on axioms:") {
                let after = after.trim_start();
                if let Some(inner) = after.strip_prefix('[')
                    && let Some(close) = inner.find(']')
                {
                    found.push((name, inner[..close].to_string()));
                    // The match ends at the closing bracket; scanning goes on from the next line start.
                    let end_of_match = output.len() - inner.len() + close + 1;
                    next = output[end_of_match..].find('\n').map_or(output.len(), |i| end_of_match + i + 1).max(next);
                }
            } else if tail.starts_with("does not depend on any axioms") {
                found.push((name, String::new()));
            }
        }
        at = next;
    }
    found
}

/// The two parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<usize> {
    let mut counts = Vec::new();
    for name in ["power-saving-descent", "central-moment-barrier"] {
        let p: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(root(&format!("results/{name}/verification.json"))).unwrap())
                .unwrap();
        assert!(p["status"] == "passed");
        let pinned = p["sha256"].as_object().expect("sha256 is a map");
        for (path, digest) in pinned {
            assert!(sha(&root(path)) == digest.as_str().unwrap(), "{path}");
        }
        counts.push((name.to_string(), pinned.len()));
    }
    Ordered(counts)
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 21);
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-minimum-transfer-");
        for module in ["SyracuseEnergy", "RecordMinimumTransfer"] {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{module}.olean")))
                .arg(root(&format!("lean/{module}.lean")))
                .current_dir(ROOT)
                .env("LEAN_PATH", &tmp.0)
                .output()
                .expect("could not start lean");
            let both = text([build.stdout.clone(), build.stderr.clone()].concat());
            assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        }
        let body: String = roots.iter().map(|name| format!("#print axioms RecordMinimumTransfer.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordMinimumTransfer\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap().to_string();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == short) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((short, used)),
        }
    }
    let names: BTreeSet<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    assert!(names == roots.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: roots.len(),
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// The shortcut map on an integer.
fn syracuse(x: &BigUint) -> BigUint {
    if x.bit(0) { (x * 3u8 + 1u8) >> 1u32 } else { x >> 1u32 }
}

/// The shortcut map on a machine integer.
fn syracuse_small(x: u64) -> u64 {
    if x & 1 == 1 { x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { x / 2 }
}

/// All compositions of `total` into `n` positive parts, in Python's generator order.
fn compositions(total: u64, n: u64) -> Vec<Vec<u64>> {
    if n == 1 {
        return vec![vec![total]];
    }
    let mut all = Vec::new();
    for a in 1..=total - n + 1 {
        for rest in compositions(total - a, n - 1) {
            all.push([vec![a], rest].concat());
        }
    }
    all
}

fn numerator(word: &[u64]) -> BigUint {
    let (mut value, mut partial) = (BigUint::zero(), 0u64);
    for &a in word {
        value = value * 3u8 + two_pow(partial);
        partial = partial.checked_add(a).expect("no overflow");
    }
    value
}

fn suffix_contracting(word: &[u64]) -> bool {
    let (mut total, mut power3) = (0u64, BigUint::one());
    for &a in word.iter().rev() {
        total = total.checked_add(a).expect("no overflow");
        power3 *= 3u8;
        if power3 > two_pow(total) {
            return false;
        }
    }
    true
}

/// The ranked fibre caps: sort the sizes down and bound each initial segment of targets.
fn ranked_caps(sizes: Vec<usize>, q: &BigUint, n: u64, p: &BigUint) -> u64 {
    let (mut sizes, q3) = (sizes, q * 3u8);
    sizes.sort_by(|a, b| b.cmp(a));
    let (mut hits, mut sets) = (BigUint::zero(), 0u64);
    for (k, size) in sizes.iter().enumerate() {
        hits += *size;
        assert!(&q3 * &hits <= (&q3 + p * n) * (k + 1));
        sets += 1;
    }
    sets
}

#[derive(Serialize)]
struct WordRow {
    total: u64,
    suffix_contracting_words: u64,
}

#[derive(Serialize)]
struct Words {
    max_total: i64,
    all_positive_words: u64,
    suffix_contracting_words: u64,
    nonempty_fibres: u64,
    extremal_target_sets: u64,
    worst_cap_ratio: String,
    rows: Vec<WordRow>,
}

fn word_checks(max_total: i64) -> Words {
    let (mut all_words, mut selected, mut fibres, mut target_sets) = (0u64, 0u64, 0u64, 0u64);
    let mut rows = Vec::new();
    let mut worst = Frac::int(0);
    for t in 1..=u64::try_from(max_total.max(0)).unwrap() {
        let mut depth_selected = 0u64;
        for n in 1..=t {
            let (p, q) = (two_pow(t), pow3(n));
            let mut by_residue: BTreeMap<BigUint, Vec<BigUint>> = BTreeMap::new();
            for word in compositions(t, n) {
                all_words += 1;
                if !suffix_contracting(&word) {
                    continue;
                }
                let g = numerator(&word);
                assert!(&g * 3u8 <= &p * n);
                // Check the sum in reversed order independently: it is G / 2^t exactly.
                let (mut partial, mut offset) = (0u64, BigUint::zero());
                for (j, &a) in word.iter().rev().enumerate() {
                    partial += a;
                    // term = 3^j / 2^partial, as a multiple of 1 / 2^t
                    assert!(pow3(u64::try_from(j).unwrap()) * 3u8 <= two_pow(partial));
                    offset += pow3(u64::try_from(j).unwrap()) << (t - partial);
                }
                assert!(offset == g);
                by_residue.entry(&g % &q).or_default().push(g);
                selected += 1;
                depth_selected += 1;
            }
            for values in by_residue.values_mut() {
                values.sort();
                assert!(values.windows(2).all(|w| w[0] != w[1]));
                assert!(values.iter().enumerate().all(|(j, v)| &q * j <= *v));
                assert!(&q * 3u8 * values.len() <= &q * 3u8 + &p * n);
                let ratio = Frac::new(BigInt::from(&q * 3u8 * values.len()), BigInt::from(&q * 3u8 + &p * n));
                if ratio > worst {
                    worst = ratio;
                }
                fibres += 1;
            }
            target_sets += ranked_caps(by_residue.values().map(Vec::len).collect(), &q, n, &p);
        }
        rows.push(WordRow { total: t, suffix_contracting_words: depth_selected });
    }
    Words {
        max_total,
        all_positive_words: all_words,
        suffix_contracting_words: selected,
        nonempty_fibres: fibres,
        extremal_target_sets: target_sets,
        worst_cap_ratio: worst.to_string(),
        rows,
    }
}

/// A strict odd record: (n, t, z, G, sigma).
struct Record {
    n: u64,
    t: u64,
    z: BigUint,
    g: BigUint,
    sigma: u64,
}

/// The strict odd records of the first `s` shortcut steps from the odd `x`, and whether the
/// orbit is "good" (few odd steps, short final run).
fn odd_prefix(x: &BigUint, s: u64) -> (Vec<Record>, bool) {
    let mut orbit = vec![x.clone()];
    for _ in 0..s {
        let next = syracuse(orbit.last().unwrap());
        orbit.push(next);
    }
    let odd: Vec<(u64, BigUint)> = orbit[..usize::try_from(s).unwrap()]
        .iter()
        .enumerate()
        .filter(|(_, z)| z.bit(0))
        .map(|(t, z)| (u64::try_from(t).unwrap(), z.clone()))
        .collect();
    assert!(!odd.is_empty() && odd[0].0 == 0 && odd[0].1 == *x);
    let (mut word, mut records, mut best) = (Vec::new(), Vec::new(), x.clone());
    for n in 1..odd.len() {
        let (t, z) = &odd[n];
        word.push(t - odd[n - 1].0);
        if *z < best {
            let n = u64::try_from(n).unwrap();
            let g = numerator(&word);
            let (p, q) = (two_pow(*t), pow3(n));
            assert!(&p * z == &q * x + &g);
            assert!(odd[..usize::try_from(n).unwrap()].iter().all(|(_, earlier)| z < earlier));
            assert!(suffix_contracting(&word));
            assert!(&g * 3u8 <= &p * n && q < p);
            let b = &q << (s - t);
            let y = &b + n;
            let sigma = (&y - 1u8).bits();
            assert!(b <= z * 2u8 && *z < y && y <= two_pow(sigma));
            assert!(two_pow(sigma) < &y * 2u8);
            assert!(b < two_pow(s));
            // Exact coefficient in the annular transfer bound.
            assert!(two_pow(sigma + 1) * (&q * 3u8 + &p * n) <= &q * 3u8 * two_pow(s) * (BigUint::from(s) * s * 4u8));
            records.push(Record { n, t: *t, z: z.clone(), g, sigma });
            best = z.clone();
        }
    }
    let (n_last, t_last) = (u64::try_from(odd.len() - 1).unwrap(), odd.last().unwrap().0);
    let d_last = s - t_last;
    assert!(odd.last().unwrap().1 < pow3(n_last) * two_pow(d_last));
    let good = n_last <= 11 * s / 20 && d_last <= (s + 19) / 20;
    if good && s > 64 {
        assert!(!records.is_empty());
        assert!(records.last().unwrap().sigma <= 15 * s / 16 + 4);
    }
    (records, good)
}

#[derive(Serialize)]
struct AnnularRow {
    source_height: u64,
    record_entries: u64,
    record_marks: usize,
}

#[derive(Serialize)]
struct Annular {
    max_height: i64,
    odd_annular_sources: u64,
    shortcut_steps: u64,
    strict_odd_records: u64,
    sources_with_a_record: u64,
    image_fibres: u64,
    extremal_target_sets: u64,
    rows: Vec<AnnularRow>,
}

fn annular_records(max_height: i64) -> Annular {
    let (mut starts, mut steps, mut record_count, mut fibres, mut target_sets, mut selected_count) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut rows = Vec::new();
    for s in 2..=u64::try_from(max_height.max(0)).unwrap() {
        let mut by_mark: BTreeMap<(u64, u64), BTreeMap<BigUint, Vec<BigUint>>> = BTreeMap::new();
        let mut at_depth = 0u64;
        let mut x = two_pow(s - 1) + 1u8;
        while x < two_pow(s) {
            let (records, good) = odd_prefix(&x, s);
            starts += 1;
            steps += s;
            record_count += u64::try_from(records.len()).unwrap();
            at_depth += u64::try_from(records.len()).unwrap();
            if !records.is_empty() {
                selected_count += 1;
                if good {
                    assert!(records.last().unwrap().sigma <= 15 * s / 16 + 4);
                }
            }
            for r in records {
                by_mark.entry((r.n, r.t)).or_default().entry(r.z).or_default().push(r.g);
            }
            x += 2u8;
        }
        for (&(n, t), images) in by_mark.iter_mut() {
            let (p, q) = (two_pow(t), pow3(n));
            for corrections in images.values_mut() {
                corrections.sort();
                assert!(corrections.windows(2).all(|w| w[0] != w[1]));
                assert!(corrections.iter().map(|g| g % &q).collect::<BTreeSet<_>>().len() == 1);
                assert!(corrections.iter().enumerate().all(|(k, g)| &q * k <= *g));
                assert!(&q * 3u8 * corrections.len() <= &q * 3u8 + &p * n);
                fibres += 1;
            }
            target_sets += ranked_caps(images.values().map(Vec::len).collect(), &q, n, &p);
        }
        rows.push(AnnularRow { source_height: s, record_entries: at_depth, record_marks: by_mark.len() });
    }
    Annular {
        max_height,
        odd_annular_sources: starts,
        shortcut_steps: steps,
        strict_odd_records: record_count,
        sources_with_a_record: selected_count,
        image_fibres: fibres,
        extremal_target_sets: target_sets,
        rows,
    }
}

#[derive(Serialize)]
struct LargeRow {
    source_bits: u64,
    sources: usize,
    good_sources: u64,
}

#[derive(Serialize)]
struct Larger {
    scope: &'static str,
    sources: u64,
    shortcut_steps: u64,
    good_sources: u64,
    strict_odd_records: u64,
    rows: Vec<LargeRow>,
}

fn larger_sources() -> Larger {
    let mut rng = PyRandom::new(&BigInt::from(20261121));
    let (mut sources, mut steps, mut good_count, mut records_count) = (0u64, 0u64, 0u64, 0u64);
    let mut rows = Vec::new();
    for s in [65u64, 80, 128, 256, 512, 1024] {
        let (lo, hi) = (two_pow(s - 1), two_pow(s));
        let mut values: BTreeSet<BigUint> =
            [&lo + 1u8, &lo + 3u8, &lo + 5u8, &hi - 1u8, &hi - 3u8, &hi - 5u8].into_iter().collect();
        for _ in 0..256 {
            values.insert(&lo | rng.getrandbits(s - 1) | BigUint::one());
        }
        let mut good_at_s = 0u64;
        for x in &values {
            let (records, good) = odd_prefix(x, s);
            sources += 1;
            steps += s;
            records_count += u64::try_from(records.len()).unwrap();
            if good {
                good_count += 1;
                good_at_s += 1;
                assert!(!records.is_empty() && records.last().unwrap().sigma < s);
                assert!(records.last().unwrap().sigma <= 15 * s / 16 + 4);
            }
        }
        rows.push(LargeRow { source_bits: s, sources: values.len(), good_sources: good_at_s });
    }
    Larger {
        scope: "Selected large ordinary integer sources, not interval verification",
        sources,
        shortcut_steps: steps,
        good_sources: good_count,
        strict_odd_records: records_count,
        rows,
    }
}

#[derive(Serialize)]
struct Stages {
    max_height: u64,
    horizons: Vec<u64>,
    per_mark_transfer_bounds: u64,
    proper_nonempty_targets: u64,
    record_clock_comparisons: u64,
    summed_stage_bounds: u64,
    scope: &'static str,
}

fn stage_checks(max_height: u64) -> Stages {
    let horizons = [0u64, 3, 9, 27];
    let mut needed: BTreeSet<u64> = horizons.into_iter().collect();
    needed.extend(horizons.iter().flat_map(|k| (2..=max_height).map(move |s| k + s)));
    let needed: Vec<u64> = needed.into_iter().collect();
    let column = |k: u64| needed.iter().position(|&v| v == k).expect("a needed horizon");
    // Strict records have B<X and n<=s, hence sigma<=s+1 here.
    let limit = 1u64 << (max_height + 1);
    let mut minima: Vec<Vec<u64>> = vec![Vec::new(); usize::try_from(limit).unwrap()];
    for x in (1..limit).step_by(2) {
        let (mut z, mut low, mut row) = (x, x, Vec::new());
        for i in 0..=*needed.last().unwrap() {
            if needed.contains(&i) {
                row.push(low);
            }
            z = syracuse_small(z);
            low = low.min(z);
        }
        minima[usize::try_from(x).unwrap()] = row;
    }
    let at = |x: u64, k: u64| minima[usize::try_from(x).unwrap()][column(k)];
    let (mut per_mark, mut full, mut dynamic, mut proper) = (0u64, 0u64, 0u64, 0u64);
    for s in 2..=max_height {
        let den = 1u64 << (s - 2);
        let mut data: Vec<(u64, Option<Record>)> = Vec::new();
        for x in ((1u64 << (s - 1)) + 1..1u64 << s).step_by(2) {
            let (mut records, good) = odd_prefix(&BigUint::from(x), s);
            // At small heights, no-record sources are kept in the error.
            // The written s>64 argument removes this extra condition.
            data.push((x, if good { records.pop() } else { None }));
        }
        for k in horizons {
            let ys: BTreeSet<u64> = [0, 1, 2, 1 << (s / 2), 1 << (s - 2), 1 << (s - 1)].into_iter().collect();
            for y in ys {
                let mut targets: BTreeMap<u64, u64> = BTreeMap::new();
                for sigma in 1..=s + 1 {
                    let count = (1..1u64 << sigma).step_by(2).filter(|&z| at(z, k) > y).count();
                    targets.insert(sigma, u64::try_from(count).unwrap());
                }
                let bad = u64::try_from(data.iter().filter(|(_, r)| r.is_none()).count()).unwrap();
                let mut hits: BTreeMap<(u64, u64), u64> = BTreeMap::new();
                let mut marks: BTreeMap<(u64, u64), u64> = BTreeMap::new();
                for (x, record) in &data {
                    let Some(r) = record else { continue };
                    let z = u64::try_from(r.z.clone()).expect("fits");
                    assert!(at(*x, k + s) <= at(z, k));
                    dynamic += 1;
                    *hits.entry((r.n, r.t)).or_insert(0) += u64::from(at(z, k) > y);
                    marks.insert((r.n, r.t), r.sigma);
                }
                let mut rhs = Frac::new(bad, den);
                for (&(n, t), &sigma) in &marks {
                    let (q, p) = (pow3(n), two_pow(t));
                    let target_count = targets[&sigma];
                    let hit = hits[&(n, t)];
                    assert!(&q * 3u8 * hit <= (&q * 3u8 + &p * n) * target_count);
                    rhs = rhs.add(&Frac::new(
                        BigInt::from((&q * 3u8 + &p * n) * target_count),
                        BigInt::from(&q * 3u8 * den),
                    ));
                    per_mark += 1;
                    proper += u64::from(0 < hit && target_count < 1u64 << (sigma - 1));
                }
                let survivors = data.iter().filter(|(x, _)| at(*x, k + s) > y).count();
                assert!(Frac::new(u64::try_from(survivors).unwrap(), den) <= rhs);
                let mut max_density = Frac::int(0);
                for sigma in 1..=(s + 1).min(15 * s / 16 + 4) {
                    let density = Frac::new(targets[&sigma], 1u64 << (sigma - 1));
                    if density > max_density {
                        max_density = density;
                    }
                }
                assert!(rhs <= Frac::new(bad, den).add(&Frac::int(4 * s.pow(4)).mul(&max_density)));
                full += 1;
            }
        }
    }
    Stages {
        max_height,
        horizons: horizons.to_vec(),
        per_mark_transfer_bounds: per_mark,
        proper_nonempty_targets: proper,
        record_clock_comparisons: dynamic,
        summed_stage_bounds: full,
        scope: "Exact finite stage inequalities; no-record sources enter the finite error at these heights below the asymptotic theorem's range.",
    }
}

#[derive(Serialize)]
struct Tails {
    max_height: u64,
    binomial_tail_comparisons: u64,
    scope: &'static str,
}

fn tails(max_height: u64) -> Tails {
    let mut comparisons = 0u64;
    let mut row = vec![BigUint::one()];
    for s in 2..=max_height {
        let mut next = vec![BigUint::one()];
        next.extend((1..row.len()).map(|k| &row[k - 1] + &row[k]));
        next.push(BigUint::one());
        row = next;
        let h = usize::try_from(11 * s / 20).unwrap();
        let mass: BigUint = row[(h + 1).min(row.len())..].iter().sum();
        assert!(BigUint::from(11u8).pow(u32::try_from(s).unwrap()) * mass.pow(20)
            <= BigUint::from(10u8).pow(u32::try_from(s).unwrap()) * two_pow(20 * (s - 1)));
        comparisons += 1;
    }
    assert!(BigUint::from(11u8) * BigUint::from(10u8).pow(20) < BigUint::from(10u8) * BigUint::from(9u8).pow(9) * BigUint::from(11u8).pow(11));
    assert!(3u32.pow(5) < 2u32.pow(8) && 93 * 16 < 15 * 100);
    Tails {
        max_height,
        binomial_tail_comparisons: comparisons,
        scope: "Exact rational comparison after raising to power20; conversion to an exponential uses the written logarithm inequality.",
    }
}

#[derive(Serialize)]
struct PassageRow {
    source_height: u64,
    start_threshold_pairs: u64,
}

#[derive(Serialize)]
struct Passages {
    max_height: u64,
    start_threshold_pairs: u64,
    shortcut_steps: u64,
    distinct_odd_inputs: u64,
    fixed_time_count_target_classes: u64,
    fixed_time_target_bounds: u64,
    extremal_target_sets: u64,
    target_sets_with_horizon_above_threshold: u64,
    horizons: Vec<u64>,
    rows: Vec<PassageRow>,
}

fn first_passages(max_height: u64) -> Passages {
    let (mut pairs, mut steps, mut distinct_values, mut fixed_classes, mut time_targets) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut target_sets, mut unrestricted_cases) = (0u64, 0u64);
    let selected_horizons = [1u64, 2, 4, 8, 16, 32, 64, 128, 256];
    let mut rows = Vec::new();
    for s in 3..=max_height {
        let big_x = 1u64 << s;
        let mut depth_pairs = 0u64;
        for mu in 1..s {
            let h = 1u64 << mu;
            let mut classes: BTreeMap<(u64, u64, u64), u64> = BTreeMap::new();
            let mut by_time: BTreeMap<u64, BTreeMap<u64, u64>> = BTreeMap::new();
            for x in big_x / 2..big_x {
                let (mut z, mut u) = (x, 0u64);
                let (mut odd_values, mut seen) = (Vec::new(), BTreeSet::new());
                let (mut top, mut bottom) = (BigUint::one(), BigUint::one());
                while z >= h {
                    assert!(u < 2048, "{s} {mu} {x}");
                    assert!(seen.insert(z));
                    if z & 1 == 1 {
                        odd_values.push(z);
                        let three_z = z.checked_mul(3).expect("no overflow");
                        top *= three_z + 1;
                        bottom *= three_z;
                    }
                    z = syracuse_small(z);
                    u += 1;
                }
                let (y, k) = (z, u64::try_from(odd_values.len()).unwrap());
                assert!(h <= 2 * y && 2 * y < 2 * h);
                odd_values.sort();
                assert!(odd_values.iter().zip(h..).all(|(&v, bound)| bound <= v));
                assert!(&top * (3 * h) <= &bottom * (3 * h + k));
                let (power_u, power_k) = (two_pow(u), pow3(k));
                assert!(&bottom * &power_u * y == &top * &power_k * x);
                assert!(&power_k * x <= &power_u * y);
                assert!(&power_u * y * (3 * h) <= &power_k * x * (3 * h + k));
                *classes.entry((u, k, y)).or_insert(0) += 1;
                *by_time.entry(u).or_default().entry(y).or_insert(0) += 1;
                pairs += 1;
                depth_pairs += 1;
                steps += u;
                distinct_values += k;
            }
            for (&(u, k, y), &count) in &classes {
                // Common interval [X_k/(1+u/(3h)), X_k] for this count.
                assert!(pow3(k) * (3 * h + u) * (count - 1) <= two_pow(u) * y * u);
                fixed_classes += 1;
            }
            for (&u, counts) in &by_time {
                for &count in counts.values() {
                    assert!(BigUint::from(2 * h) * count <= BigUint::from(3 * u) * big_x);
                    time_targets += 1;
                }
            }
            for n in selected_horizons {
                let mut counts: BTreeMap<u64, u64> = BTreeMap::new();
                for (_, values) in by_time.iter().filter(|&(&u, _)| u <= n) {
                    for (&y, &c) in values {
                        *counts.entry(y).or_insert(0) += c;
                    }
                }
                let mut sizes: Vec<u64> = counts.values().copied().collect();
                sizes.sort_by(|a, b| b.cmp(a));
                let mut hits = 0u64;
                for (size, count) in (1u64..).zip(sizes) {
                    hits += count;
                    assert!(BigUint::from(h) * hits <= BigUint::from(2 * n * n) * big_x * size);
                    target_sets += 1;
                    unrestricted_cases += u64::from(n > h);
                }
            }
        }
        rows.push(PassageRow { source_height: s, start_threshold_pairs: depth_pairs });
    }
    Passages {
        max_height,
        start_threshold_pairs: pairs,
        shortcut_steps: steps,
        distinct_odd_inputs: distinct_values,
        fixed_time_count_target_classes: fixed_classes,
        fixed_time_target_bounds: time_targets,
        extremal_target_sets: target_sets,
        target_sets_with_horizon_above_threshold: unrestricted_cases,
        horizons: selected_horizons.to_vec(),
        rows,
    }
}

#[derive(Serialize)]
struct SumRow {
    s: u64,
    m: u64,
    zeta: String,
    stages: usize,
    rho: String,
    actual_horizon: u64,
    horizon_upper: u64,
    sum_to_bound_sha256: String,
    sum_to_bound_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct StageSums {
    exact_chain_sums: usize,
    rows: Vec<SumRow>,
    scope: &'static str,
}

/// The sum of rho^v for rho = a/b over the exponents, as one fraction over b^(largest exponent).
fn geometric_sum(a: u64, b: u64, exponents: &[u64], weight: &BigUint) -> Frac {
    let top = *exponents.iter().max().unwrap();
    let total: BigUint = exponents.iter().map(|&v| BigUint::from(a).pow(u32::try_from(v).unwrap()) * BigUint::from(b).pow(u32::try_from(top - v).unwrap())).sum();
    Frac::new(BigInt::from(total * weight), BigInt::from(BigUint::from(b).pow(u32::try_from(top).unwrap())))
}

fn stage_sum_checks() -> StageSums {
    let mut rows = Vec::new();
    for (zn, zd) in [(1u64, 20u64), (1, 10)] {
        let zeta = fr(zn, zd);
        let half_plus = fr(1, 2).add(&zeta);
        let a_upper = fr(8, 5).mul(&half_plus);
        let one_minus = Frac::int(1).sub(&a_upper);
        let minimum_m = Frac::int(1).add(&Frac::int(3).div(&one_minus));
        for s in [128u64, 256, 1024, 4096] {
            for m in [32u64, 80, 128, 512] {
                if m >= s || Frac::int(m) < minimum_m {
                    continue;
                }
                let mut scales = vec![s];
                while *scales.last().unwrap() > m {
                    let v = half_plus.mul(&Frac::int(scales.last().unwrap() - 1));
                    let k = u64::try_from(v.n.magnitude() / v.d.magnitude()).expect("fits");
                    let next = (pow3(k) - 1u8).bits() + 2;
                    assert!(next < *scales.last().unwrap());
                    scales.push(next);
                }
                let exponents: Vec<u64> = scales[..scales.len() - 1].iter().map(|size| size - 1).collect();
                let horizon: u64 = exponents.iter().sum();
                let cap = Frac::int(3 * s).div(&one_minus);
                let n_s = (cap.n.magnitude() + cap.d.magnitude() - 1u8) / cap.d.magnitude();
                assert!(BigUint::from(horizon) <= n_s);
                assert!(exponents.iter().collect::<BTreeSet<_>>().len() == exponents.len() && *exponents.iter().min().unwrap() >= m);
                // The geometric-tail algebra holds for every 0<rho<1.
                // These rational choices are not substituted for e^(-2*zeta^2).
                for (a, b) in [(9u64, 10u64), (10, 11)] {
                    let one = BigUint::one();
                    let tail = geometric_sum(a, b, &exponents, &one);
                    // rho^m / (1 - rho) = a^m b / (b^m (b - a))
                    let geometric = |weight: &BigUint| {
                        Frac::new(
                            BigInt::from(BigUint::from(a).pow(u32::try_from(m).unwrap()) * b * weight),
                            BigInt::from(BigUint::from(b).pow(u32::try_from(m).unwrap()) * (b - a)),
                        )
                    };
                    assert!(tail <= geometric(&one));
                    let first = geometric_sum(a, b, &exponents[..1], &one);
                    let rest = geometric_sum(a, b, &exponents[1..], &(BigUint::from(horizon).pow(2) * 2u8));
                    let actual = first.add(&rest);
                    let bound = geometric(&(&n_s * &n_s * 2u8));
                    assert!(actual <= bound);
                    let ratio = actual.div(&bound);
                    let (num, den) = ratio.parts();
                    let encoded = [num.to_bytes_be(), b"/".to_vec(), den.to_bytes_be()].concat();
                    rows.push(SumRow {
                        s,
                        m,
                        zeta: zeta.to_string(),
                        stages: scales.len() - 1,
                        rho: fr(a, b).to_string(),
                        actual_horizon: horizon,
                        horizon_upper: u64::try_from(n_s.clone()).expect("fits"),
                        sum_to_bound_sha256: hex(&encoded),
                        sum_to_bound_decimal_illustration: PyFloat(ratio.to_f64()),
                    });
                }
            }
        }
    }
    StageSums {
        exact_chain_sums: rows.len(),
        rows,
        scope: "Exact scale arithmetic and generic rational geometric-tail algebra. Analytic probabilities and asymptotics remain written.",
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    kernel: Kernel,
    authenticated_context_records: Ordered<usize>,
    words: Words,
    annular_records: Annular,
    larger_sources: Larger,
    stages: Stages,
    tails: Tails,
    stage_sums: StageSums,
    first_passages: Passages,
    verified_at_utc: String,
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    selected_words: u64,
    annular_sources: u64,
    strict_records: u64,
    large_sources: u64,
    summed_stages: u64,
    exact_chain_sums: usize,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads, mut max_total, mut max_height) = (None, 16i64, 18i64, 18i64);
    let mut args = env::args().skip(1);
    let number = |v: String, name: &str| -> i64 { v.parse().unwrap_or_else(|_| panic!("{name} needs an integer")) };
    while let Some(arg) = args.next() {
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| panic!("{name} needs a value"));
        match name.as_str() {
            "--lean" => lean = Some(value()),
            "--threads" => threads = number(value(), "--threads"),
            "--max-total" => max_total = number(value(), "--max-total"),
            "--max-height" => max_height = number(value(), "--max-height"),
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let authenticated = authenticate();
    let build = kernel(&lean, threads);
    println!("Twenty-one kernel roots passed without native evaluation.");
    let words = word_checks(max_total);
    println!("Complete finite word and fibre checks passed.");
    let records = annular_records(max_height);
    let selected = larger_sources();
    println!("Actual record-minimum trajectories passed.");
    let stages = stage_checks(13);
    let passages = first_passages(15);
    println!("First passages, including horizons above the threshold, passed.");
    let tail = tails(2048);
    let stage_sums = stage_sum_checks();
    let paths = [
        "lean/RecordMinimumTransfer.lean", SELF_PATH, "docs/RECORD-MINIMUM-DESCENT.md",
        "results/record-minimum-transfer/axioms.txt", "lean/SyracuseEnergy.lean", "lean/ProfiniteErgodicity.lean",
        "lean/PowerSavingDescent.lean", "results/power-saving-descent/verification.json",
        "results/central-moment-barrier/verification.json",
    ];
    let summary = Summary {
        status: "passed",
        kernel_roots: build.roots,
        selected_words: words.suffix_contracting_words,
        annular_sources: records.odd_annular_sources,
        strict_records: records.strict_odd_records,
        large_sources: selected.sources,
        summed_stages: stages.summed_stage_bounds,
        exact_chain_sums: stage_sums.exact_chain_sums,
    };
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel arithmetic and exact finite checks supporting the written record-minimum transfer and descent argument. The real probability and asymptotic theorem are not formalized and have no independent review.",
        kernel: build,
        authenticated_context_records: authenticated,
        words,
        annular_records: records,
        larger_sources: selected,
        stages,
        tails: tail,
        stage_sums,
        first_passages: passages,
        verified_at_utc: utc_now(),
        sha256: Ordered(paths.iter().map(|p| (p.to_string(), sha(&root(p)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!("{}", pretty(&summary));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compositions_and_contraction() {
        assert_eq!(compositions(5, 3).len(), 6);
        assert_eq!(compositions(3, 2), vec![vec![1, 2], vec![2, 1]]);
        assert!(suffix_contracting(&[2, 2]) && !suffix_contracting(&[1, 1]));
        assert_eq!(numerator(&[1, 2]), BigUint::from(5u8));
    }

    #[test]
    fn fractions_print_like_python() {
        assert_eq!(Frac::new(6, 8).to_string(), "3/4");
        assert_eq!(Frac::new(8, 4).to_string(), "2");
        assert_eq!(Frac::new(0, 5).to_string(), "0");
        assert_eq!(Frac::new(96, 36).parts(), (BigUint::from(8u8), BigUint::from(3u8)));
        assert!(Frac::new(1, 3) == Frac::new(2, 6) && Frac::new(1, 3) < Frac::new(1, 2));
    }

    #[test]
    fn shortcut_map_and_odd_prefix() {
        assert_eq!(syracuse_small(7), 11);
        assert_eq!(syracuse(&BigUint::from(10u8)), BigUint::from(5u8));
        let (records, _) = odd_prefix(&BigUint::from(3u8), 2);
        assert!(records.len() <= 1);
    }

    #[test]
    fn geometric_sums() {
        let s = geometric_sum(1, 2, &[1, 3], &BigUint::one());
        assert!(s == fr(5, 8));
    }
}
