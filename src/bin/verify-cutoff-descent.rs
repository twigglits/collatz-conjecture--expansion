//! Finite support for the written minimum-log-moment deduction: bounded actual ordinary-prefix
//! survival checks, first-odd-record minimum transfer, exact cutoff arithmetic and an auxiliary
//! cutoff chain (forward integer tree weights against a backward rational recursion), plus fresh
//! Lean builds. Neither finite checks nor manifest authentication certify analytic mixing. It
//! reproduces the output of the Python script `verify_cutoff_descent.py`.

use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-cutoff-descent.rs";
const OUT_DIR: &str = "results/cutoff-descent";
const SOURCES: [&str; 2] = ["lean/CensoredProgressionTransport.lean", "lean/CutoffDescent.lean"];
const THEOREMS: [&str; 16] = [
    "never_below_even", "never_below_odd", "below_floor_zero", "odd_cell_upper",
    "population_odd_upper", "population_even_upper", "fair_mean_bound", "cutoff_product_bound",
    "reciprocal_cross_bound", "boundary_overshoot", "finite_unroll", "finite_potential_budget",
    "terminal_upper", "terminal_mono", "stopped_comparison", "tangent_drift",
];
const PRIORS: [&str; 2] = [
    "results/clocked-progression-mixing/verification.json",
    "results/censored-progression-transport/verification.json",
];

/// An ordered map, like a Python dict.
#[derive(Clone, Default)]
struct Ordered<T>(Vec<(String, T)>);

impl<T: Serialize> Serialize for Ordered<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

impl Ordered<u64> {
    /// Counts in the order of their first increment, like a Python `Counter`.
    fn add(&mut self, key: &str) {
        self.add_n(key, 1);
    }
    fn add_n(&mut self, key: &str, n: u64) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 = entry.1.checked_add(n).expect("no overflow"),
            None => self.0.push((key.to_owned(), n)),
        }
    }
    fn get(&self, key: &str) -> u64 {
        self.0.iter().find(|(k, _)| k == key).map_or(0, |e| e.1)
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

/// An exact rational, reduced with a positive denominator, like `Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Fr {
    n: BigInt,
    d: BigInt,
}

fn gcd(a: BigUint, b: BigUint) -> BigUint {
    let (mut a, mut b) = (a, b);
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Fr {
    fn new(n: BigInt, d: BigInt) -> Fr {
        assert!(!d.is_zero());
        let g = BigInt::from(gcd(n.magnitude().clone(), d.magnitude().clone()));
        let (mut n, mut d) = if g.is_zero() { (n, d) } else { (n / &g, d / &g) };
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Fr { n, d }
    }
    fn ratio(n: u64, d: u64) -> Fr {
        Fr::new(BigInt::from(n), BigInt::from(d))
    }
    fn zero() -> Fr {
        Fr::ratio(0, 1)
    }
    fn add(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn half(&self) -> Fr {
        self.mul(&Fr::ratio(1, 2))
    }
    fn abs(&self) -> Fr {
        Fr { n: self.n.abs(), d: self.d.clone() }
    }
    fn le(&self, o: &Fr) -> bool {
        &self.n * &o.d <= &o.n * &self.d
    }
    fn positive_part(&self) -> Fr {
        if self.n.is_negative() { Fr::zero() } else { self.clone() }
    }
}

fn number(v: &BigInt) -> serde_json::Number {
    serde_json::Number::from_str(&v.to_string()).unwrap()
}

/// `[numerator, denominator]` as JSON numbers of any size.
struct Ratio(Fr);

impl Serialize for Ratio {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        [number(&self.0.n), number(&self.0.d)].serialize(serializer)
    }
}

/// Large exact fractions are recorded by size and digests of their big-endian bytes.
#[derive(Serialize)]
#[serde(untagged)]
enum FractionRecord {
    Small { fraction: Ratio },
    Big {
        sign: i32,
        numerator_denominator_bits: [u64; 2],
        numerator_sha256: String,
        denominator_sha256: String,
    },
}

fn fraction_record(value: &Fr) -> FractionRecord {
    let sizes = [value.n.magnitude().bits(), value.d.magnitude().bits()];
    if sizes[0].max(sizes[1]) <= 1024 {
        return FractionRecord::Small { fraction: Ratio(value.clone()) };
    }
    let bytes = |n: &BigInt| hex(&Sha256::digest(n.magnitude().to_bytes_be()));
    FractionRecord::Big {
        sign: if value.n.is_positive() { 1 } else if value.n.is_negative() { -1 } else { 0 },
        numerator_denominator_bits: sizes,
        numerator_sha256: bytes(&value.n),
        denominator_sha256: bytes(&value.d),
    }
}

fn cm(a: u64, b: u64) -> u64 {
    a.checked_mul(b).expect("no overflow")
}

fn ca(a: u64, b: u64) -> u64 {
    a.checked_add(b).expect("no overflow")
}

fn ordinary(n: u64) -> u64 {
    if n & 1 == 1 { ca(cm(3, n), 1) } else { n / 2 }
}

#[derive(Serialize)]
struct Witness {
    floor: u64,
    tail_horizon: usize,
    source: u64,
    child: u64,
}

#[derive(Serialize)]
struct LiveRow {
    floor: u64,
    ordinary_horizon: usize,
    sources: usize,
    finite_live_prefixes: usize,
}

#[derive(Serialize)]
struct Prefixes {
    extent: usize,
    maximum_source: usize,
    maximum_clock: usize,
    floors: Vec<u64>,
    finite_live_counts: Vec<LiveRow>,
    killed_boundary_examples: Vec<Witness>,
    population_clock_convention: &'static str,
    limitation: &'static str,
}

/// Every source prefix is generated directly, without tail memoization.
fn finite_prefixes(counts: &mut Ordered<u64>) -> Prefixes {
    let (extent, horizon) = (2048usize, 128usize);
    let maximum = 3 * extent + 2;
    let mut minima = vec![vec![0u64; maximum + 1]; horizon + 3];
    for source in 1..=maximum {
        let source_value = u64::try_from(source).unwrap();
        let (mut state, mut minimum) = (source_value, source_value);
        minima[0][source] = source_value;
        for row in minima.iter_mut().skip(1) {
            state = ordinary(state);
            minimum = minimum.min(state);
            row[source] = minimum;
        }
        counts.add("direct_ordinary_prefixes");
        counts.add_n("direct_ordinary_steps", u64::try_from(horizon + 2).unwrap());
    }

    let floors: Vec<u64> = vec![1, 2, 3, 4, 8, 16, 64, 256, 1024];
    let cutoffs = [3usize, 4, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 511, 512, 1023,
        1024, 2047, 2048];
    let sample_times = [0usize, 1, 2, 4, 8, 16, 32, 64, 96, 128];
    let (mut live_rows, mut killed_witnesses) = (Vec::new(), Vec::new());
    for &h in &floors {
        for t in 0..=horizon {
            for n in 1..=extent {
                assert!((minima[t + 1][2 * n] > h) == (minima[t][n] > h));
                let odd_source = u64::try_from(2 * n + 1).unwrap();
                assert!(
                    (minima[t + 2][2 * n + 1] > h) == (odd_source > h && minima[t][3 * n + 2] > h)
                );
                counts.add("finite_even_survival_identities");
                counts.add("finite_killed_odd_survival_identities");
                if odd_source <= h && h < minima[t][3 * n + 2] {
                    counts.add("nontrivial_killed_boundary_cases");
                    if killed_witnesses.len() < 12 {
                        killed_witnesses.push(Witness {
                            floor: h,
                            tail_horizon: t,
                            source: odd_source,
                            child: u64::try_from(3 * n + 2).unwrap(),
                        });
                    }
                }
            }
            if !sample_times.contains(&t) {
                continue;
            }
            let indicators: Vec<Vec<usize>> = (0..3)
                .map(|shift| minima[t + shift].iter().map(|&v| usize::from(v > h)).collect())
                .collect();
            let sums: Vec<Vec<usize>> = indicators
                .iter()
                .map(|values| {
                    let mut cumulative = vec![0usize];
                    for &value in &values[1..] {
                        cumulative.push(cumulative[cumulative.len() - 1] + value);
                    }
                    cumulative
                })
                .collect();
            for &n in &cutoffs {
                let (a, ell) = (n / 2, (n - 1) / 2);
                let b = 3 * ell + 2;
                let odd: usize = (1..=ell).map(|j| indicators[0][3 * j + 2]).sum();
                let killed_odd: usize = (1..=ell)
                    .filter(|&j| u64::try_from(2 * j + 1).unwrap() > h)
                    .map(|j| indicators[0][3 * j + 2])
                    .sum();
                assert!(sums[2][n] == sums[1][a] + killed_odd);
                assert!(sums[2][n] <= sums[0][a] + odd);
                let q = |x: usize, y: usize| Fr::ratio(u64::try_from(x).unwrap(), u64::try_from(y).unwrap());
                let delta = q(odd, ell).sub(&q(sums[0][b], b));
                let right = q(sums[0][a], a).add(&q(sums[0][b], b)).add(&delta.abs()).half();
                assert!(q(sums[2][n], n).le(&right));
                counts.add("shifted_population_splits_and_bounds");
            }
        }
        let live = (1..=maximum).filter(|&n| minima[horizon][n] > h).count();
        live_rows.push(LiveRow { floor: h, ordinary_horizon: horizon, sources: maximum, finite_live_prefixes: live });
    }
    assert!(counts.get("nontrivial_killed_boundary_cases") > 0);
    assert!(0 < live_rows[0].finite_live_prefixes && live_rows[0].finite_live_prefixes < maximum);
    Prefixes {
        extent,
        maximum_source: maximum,
        maximum_clock: horizon + 2,
        floors,
        finite_live_counts: live_rows,
        killed_boundary_examples: killed_witnesses,
        population_clock_convention: "Left clock t+2; even right clock t+1; killed odd right clock t. The upper bound uses right clock t for both.",
        limitation: "A live finite prefix is not an infinite-survival instance. No future arrival decision is used.",
    }
}

#[derive(Serialize)]
struct RecordRow {
    floor: u64,
    odd_sources: u64,
    longest_checked_passage_clock: usize,
    tail_horizon: u64,
    thresholds_include_above_passage_floor: bool,
}

fn minimum_record_replay(counts: &mut Ordered<u64>) -> Vec<RecordRow> {
    let mut rows = Vec::new();
    for floor in [8u64, 16, 64, 256] {
        let (mut passages, mut longest) = (0u64, 0usize);
        for source in (floor + 1..4 * floor).step_by(2) {
            let (mut state, mut prefix) = (source, Vec::new());
            let mut found = false;
            for _ in 0..1024 {
                if state <= floor && state & 1 == 1 {
                    found = true;
                    break;
                }
                prefix.push(state);
                state = ordinary(state);
            }
            assert!(found, "bounded first passage not found: {source} {floor}");
            let landing = state;
            assert!(!prefix.is_empty() && landing < *prefix.iter().min().unwrap());
            counts.add("first_odd_strict_records");
            longest = longest.max(prefix.len());
            passages += 1;
            // Compute the source prefix anew; this checks the record transfer
            // without using an assumption about the unknown infinite tail.
            let (mut state, mut source_minimum) = (source, source);
            for _ in &prefix {
                state = ordinary(state);
                source_minimum = source_minimum.min(state);
            }
            assert!(state == landing);
            let (mut tail, mut tail_minimum) = (landing, landing);
            let thresholds: BTreeSet<u64> = [1, floor / 2, floor, source, 4 * floor].into();
            for t in 0..=64 {
                assert!(source_minimum == tail_minimum);
                for &h in &thresholds {
                    assert!((source_minimum > h) == (tail_minimum > h));
                    counts.add("record_threshold_transfer_checks");
                }
                counts.add("record_finite_minimum_equalities");
                if t < 64 {
                    state = ordinary(state);
                    tail = ordinary(tail);
                    source_minimum = source_minimum.min(state);
                    tail_minimum = tail_minimum.min(tail);
                }
            }
        }
        rows.push(RecordRow {
            floor,
            odd_sources: passages,
            longest_checked_passage_clock: longest,
            tail_horizon: 64,
            thresholds_include_above_passage_floor: true,
        });
    }
    rows
}

fn children(n: u64) -> (u64, u64) {
    (n / 2, ca(cm(3, (n - 1) / 2), 2))
}

fn cutoff_arithmetic(counts: &mut Ordered<u64>) {
    for n in 3u64..100_001 {
        let (a, b) = children(n);
        let correction = ca(cm(2, n), n % 2);
        assert!(ca(cm(cm(4, a), b), correction) == cm(cm(3, n), n));
        assert!(cm(cm(4, a), b) < cm(cm(3, n), n));
        assert!(cm(cm(8, a), b) <= cm(cm(3, n), ca(a, b)));
        let lhs = Fr::ratio(1, a).add(&Fr::ratio(1, b)).half().sub(&Fr::ratio(1, n));
        assert!(Fr::ratio(1, cm(3, n)).le(&lhs));
        counts.add("cutoff_product_and_reciprocal_checks");
        for h in [3u64, 4, 8, 17, 64, 257, 1024] {
            if h < n {
                assert!(h <= 2 * a && h <= 2 * b && n < b);
                counts.add("cutoff_boundary_overshoot_checks");
            }
        }
    }
}

#[derive(Serialize)]
struct ChainRow {
    floor: u64,
    start_cutoff: u64,
    depth: usize,
    terminal_states: usize,
    survival_probability: Ratio,
    reciprocal_occupation: FractionRecord,
    reciprocal_upper_bound: Ratio,
    all_exact_checks_passed: bool,
}

type Five = [Fr; 5];

struct Chain {
    h: u64,
    cap: Fr,
    memo: HashMap<(usize, u64), Five>,
}

impl Chain {
    fn f(&self, n: u64) -> Fr {
        Fr::ratio(n.saturating_sub(self.h), ca(n, self.h))
    }
    fn v(&self, n: u64) -> Fr {
        let reciprocal = Fr::ratio(1, n);
        if reciprocal.le(&self.cap) { reciprocal } else { self.cap.clone() }
    }
    fn recursive_children(n: u64) -> (u64, u64) {
        if n % 2 == 1 {
            ((n - 1) / 2, ca(cm(3, n), 1) / 2)
        } else {
            (n / 2, cm(3, n) / 2 - 1)
        }
    }
    fn backward(&mut self, k: usize, n: u64) -> Five {
        if let Some(hit) = self.memo.get(&(k, n)) {
            return hit.clone();
        }
        let result = if k == 0 || n <= self.h {
            [self.f(n), self.v(n), Fr::zero(), Fr::zero(), Fr::zero()]
        } else {
            let (a, b) = Self::recursive_children(n);
            let lower = self.backward(k - 1, a);
            let upper = self.backward(k - 1, b);
            let average: Vec<Fr> = lower.iter().zip(&upper).map(|(x, y)| x.add(y).half()).collect();
            let residual = self.f(n).sub(&self.f(a).add(&self.f(b)).half());
            [
                average[0].clone(),
                average[1].clone(),
                Fr::ratio(1, n).add(&average[2]),
                residual.add(&average[3]),
                residual.positive_part().add(&average[4]),
            ]
        };
        self.memo.insert((k, n), result.clone());
        result
    }
}

/// Forward integer tree weights versus backward rational recursion.
fn auxiliary_chain(counts: &mut Ordered<u64>) -> Vec<ChainRow> {
    let mut rows = Vec::new();
    let depth = 12usize;
    for h in [3u64, 8, 17, 64, 257] {
        let mut chain = Chain { h, cap: Fr::ratio(2, h), memo: HashMap::new() };
        for start in [h + 1, 3 * h + 1, 31 * h + 7] {
            let mut distribution: BTreeMap<u64, u64> = BTreeMap::from([(start, 1)]);
            let (mut reciprocal_cost, mut residual_cost, mut positive_cost) =
                (Fr::zero(), Fr::zero(), Fr::zero());
            for k in 0..=depth {
                let denominator = 1u64 << k;
                assert!(distribution.values().sum::<u64>() == denominator);
                assert!(distribution.keys().all(|&n| 2 * n >= h));
                let mut terminal_f = Fr::zero();
                let mut terminal_v = Fr::zero();
                for (&n, &w) in &distribution {
                    terminal_f = terminal_f.add(&Fr::ratio(w, denominator).mul(&chain.f(n)));
                    terminal_v = terminal_v.add(&Fr::ratio(w, denominator).mul(&chain.v(n)));
                }
                let survival = Fr::ratio(
                    distribution.iter().filter(|&(&n, _)| n > h).map(|(_, &w)| w).sum(),
                    denominator,
                );
                let expected = chain.backward(k, start);
                assert!(
                    [&terminal_f, &terminal_v, &reciprocal_cost, &residual_cost, &positive_cost]
                        .iter()
                        .zip(expected.iter())
                        .all(|(x, y)| *x == y)
                );
                let fs = chain.f(start);
                assert!(fs == terminal_f.add(&residual_cost));
                assert!(fs.le(&terminal_f.add(&positive_cost)));
                assert!(terminal_f.le(&survival));
                let drift = terminal_v.sub(&chain.v(start));
                assert!(reciprocal_cost.mul(&Fr::ratio(1, 3)).le(&drift));
                assert!(drift.le(&chain.cap.sub(&chain.v(start))));
                assert!(reciprocal_cost.le(&Fr::ratio(6, h)));
                counts.add("auxiliary_distribution_recursion_agreements");
                counts.add("exact_finite_unroll_and_budget_checks");
                if k == depth {
                    rows.push(ChainRow {
                        floor: h,
                        start_cutoff: start,
                        depth,
                        terminal_states: distribution.len(),
                        survival_probability: Ratio(survival),
                        reciprocal_occupation: fraction_record(&reciprocal_cost),
                        reciprocal_upper_bound: Ratio(Fr::ratio(6, h)),
                        all_exact_checks_passed: true,
                    });
                    break;
                }
                let mut following: BTreeMap<u64, u64> = BTreeMap::new();
                for (&n, &w) in &distribution {
                    if n <= h {
                        *following.entry(n).or_insert(0) += 2 * w;
                    } else {
                        let (a, b) = children(n);
                        let residual = chain.f(n).sub(&chain.f(a).add(&chain.f(b)).half());
                        let weight = Fr::ratio(w, denominator);
                        reciprocal_cost = reciprocal_cost.add(&Fr::ratio(w, cm(denominator, n)));
                        residual_cost = residual_cost.add(&weight.mul(&residual));
                        positive_cost = positive_cost.add(&weight.mul(&residual.positive_part()));
                        *following.entry(a).or_insert(0) += w;
                        *following.entry(b).or_insert(0) += w;
                        counts.add("auxiliary_active_state_expansions");
                    }
                }
                distribution = following;
            }
        }
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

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
    let path = env::temp_dir().join(format!("collatz-cutoff-descent-{suffix}"));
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

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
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
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_blocks(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (_, axioms) in &roots {
                assert!(axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: (start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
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
struct Replay<'a> {
    status: &'static str,
    counts: &'a Ordered<u64>,
    bounded_actual_prefixes: &'a Prefixes,
    record_minimum_transfer: &'a Vec<RecordRow>,
    auxiliary_cutoff_chains: &'a Vec<ChainRow>,
}

#[derive(Serialize)]
struct AnalyticDependencies {
    tail_and_moments: &'static str,
    moment_limit_identification_only: &'static str,
    external_predecessor_density_used: bool,
    new_external_theorem_claimed: bool,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Ordered<u64>,
    kernel_scope: &'static str,
    written_scope: [&'static str; 4],
    analytic_dependencies: AnalyticDependencies,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 5],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Ordered<u64>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut prior_counts = Ordered::<usize>::default();
    for path in PRIORS {
        let prior: Value = serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap();
        assert!(prior["status"] == "passed");
        let hashes = prior["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(*expected == digest(&root(filename)).as_str(), "{filename}");
        }
        prior_counts.0.push((path.to_owned(), hashes.len()));
    }
    // Python prints the dict with its repr.
    let shown: Vec<String> = prior_counts.0.iter().map(|(k, v)| format!("'{k}': {v}")).collect();
    println!("Authenticated prior manifests: {{{}}}", shown.join(", "));
    let (version, builds) = build();
    let mut counts = Ordered::default();
    let prefixes = finite_prefixes(&mut counts);
    println!("Bounded ordinary-prefix survival checks passed.");
    let records = minimum_record_replay(&mut counts);
    cutoff_arithmetic(&mut counts);
    let chains = auxiliary_chain(&mut counts);
    let replay = Replay {
        status: "passed",
        counts: &counts,
        bounded_actual_prefixes: &prefixes,
        record_minimum_transfer: &records,
        auxiliary_cutoff_chains: &chains,
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([
        SELF_PATH, "docs/MINIMUM-LOG-MOMENTS.md", "docs/CLOCKED-PROGRESSION-MIXING.md",
        "docs/CLOCKED-MINIMUM.md", "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md",
    ].map(str::to_owned));
    files.extend(PRIORS.map(str::to_owned));
    let mut written: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    written.sort();
    files.extend(written);
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: prior_counts,
        finite_replay_counts: counts.clone(),
        kernel_scope: "Actual noncomputable floor-survival predicate, even/odd implications and finite population bounds; exact cutoff product, reciprocal drift cross-multiplication and overshoot; finite rational stopping, potential and tangent-drift inequalities. No infinite survival instance is asserted.",
        written_scope: [
            "The preceding same-scale marked coupling compares global-minimum laws, with every fixed inverse-logarithmic power and constants uniform in the minimum threshold.",
            "The auxiliary fair cutoff chain has negative logarithmic drift and finite expected absorption time, independently of actual orbit termination.",
            "Convex logarithmic potentials give sup_N Pr_(n<=N)(minimum(n)>H) <= C_r (log H)^(-r) for every fixed r>0.",
            "Every fixed logarithmic power of the global minimum is uniformly integrable; using the earlier written minimum law, its source moments converge.",
        ],
        analytic_dependencies: AnalyticDependencies {
            tail_and_moments: "The local WRITTEN same-scale progression-mixing extension using Tao's published Fourier/collision and valuation inputs; exact first-odd-record property; written real convexity, probability telescoping and limit arguments.",
            moment_limit_identification_only: "Earlier WRITTEN existence of the global-minimum limiting law.",
            external_predecessor_density_used: false,
            new_external_theorem_claimed: false,
        },
        finite_scope_limit: "Exact bounded-prefix and auxiliary-chain checks only. No floating-point proof decisions, infinite-orbit decisions, effective analytic constants, fresh external Lean replay, or asymptotic mixing certification.",
        not_proved: [
            "The analytic mixing premise in Lean.",
            "Effective constants or thresholds.",
            "Uniform integrability of lifetime deficit or arrival clocks.",
            "Positive power moments of the minimum value itself.",
            "Minimum one almost surely, the all-source zero limit, escape or other-cycle exclusion, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts }));
}
