//! Verifies a rational Green-kernel bound for the auxiliary cutoff chain: exact gauge and
//! contraction arithmetic, finite PREFIX minima recomputed in two traversal orders, forward and
//! backward cutoff-tree recurrences, and fresh Lean builds. Finite Collatz data are never
//! identified with unknown global minima. It reproduces the output of the Python script
//! `verify_minimum_green_kernel.py`.

use collatz_search::python_dict::Counter;
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-minimum-green-kernel.rs";
const OUT_DIR: &str = "results/minimum-green-kernel";
const PRIOR: &str = "results/minimum-linear-boundary/verification.json";
const SOURCES: [&str; 10] = [
    "CollatzContradiction.lean", "CollatzAffine.lean", "lean/ClockedMinimum.lean",
    "lean/DensityCountermodel.lean", "lean/MinimumTailRigidity.lean",
    "lean/MinimumCapTransport.lean", "lean/CensoredProgressionTransport.lean",
    "lean/CutoffDescent.lean", "lean/MinimumLinearBoundary.lean",
    "lean/MinimumGreenKernel.lean",
];
const THEOREMS: [&str; 34] = [
    "constants", "gauge_block", "gauge_nonnegative", "low_cell_arithmetic",
    "high_cell_arithmetic", "block_contraction", "gauge_contraction",
    "parity_majorant_to_gauge", "gauge_sublinear_envelope", "gauge_at_least_one",
    "geometric_nonnegative", "geometric_identity", "geometric_upper",
    "killed_nonnegative", "killed_gauge_bound", "survival_bound",
    "occupation_gauge_bound", "residual_magnitude_bound", "magnitude_nonnegative",
    "terminal_eq_killed", "clockless_exact_unroll", "residual_truncation_bound",
    "occupation_below_floor", "occupation_nonnegative", "occupation_split",
    "absolute_tail_bound", "global_mean_below_floor", "global_mean_nonnegative",
    "minimum_of_reaches", "least_minimum", "least_diagonal_tail", "least_diagonal_mean",
    "finite_positive_residual_diagnostic", "least_counterexample_residual_diagnostic",
];

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn count(n: usize) -> u64 {
    u64::try_from(n).expect("fits")
}

fn exp(k: u64) -> i64 {
    i64::try_from(k).expect("fits")
}

fn number(v: &BigInt) -> serde_json::Number {
    serde_json::Number::from_str(&v.to_string()).unwrap()
}

/// A JSON integer of any size.
struct Int(BigInt);

impl Serialize for Int {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        number(&self.0).serialize(serializer)
    }
}

/// `pair(value)`: `[numerator, denominator]`, or an outward interval with a digest for big ones.
#[derive(Serialize)]
#[serde(untagged)]
enum Pair {
    Small([Int; 2]),
    Big {
        encoding: &'static str,
        lower: [Int; 2],
        upper: [Int; 2],
        exact_binary_sha256: String,
        exact_numerator_bits: u64,
        exact_denominator_bits: u64,
    },
}

fn pair(value: &Fraction) -> Pair {
    let (num, den) = (value.numerator(), value.denominator());
    let (nb, db) = (num.magnitude().bits(), den.magnitude().bits());
    if nb.max(db) > 8192 {
        let scale = BigInt::from(10u64).pow(12);
        let lower = Fraction::new(num * &scale, den.clone()).floor();
        let nbytes = if nb == 0 { Vec::new() } else { num.magnitude().to_bytes_be() };
        let dbytes = den.magnitude().to_bytes_be();
        let mut encoded = vec![u8::from(num.is_negative())];
        encoded.extend(u64::try_from(nbytes.len()).unwrap().to_be_bytes());
        encoded.extend(&nbytes);
        encoded.extend(&dbytes);
        return Pair::Big {
            encoding: "outward_rational_interval",
            lower: [Int(lower.clone()), Int(scale.clone())],
            upper: [Int(lower + 1), Int(scale)],
            exact_binary_sha256: hex(&Sha256::digest(&encoded)),
            exact_numerator_bits: nb,
            exact_denominator_bits: db,
        };
    }
    Pair::Small([Int(num.clone()), Int(den.clone())])
}

fn children(n: u64) -> (u64, u64) {
    (n / 2, 3 * (n.saturating_sub(1) / 2) + 2)
}

struct Ctx {
    q: Fraction,
    rho: Fraction,
    cache: RefCell<HashMap<BigInt, Fraction>>,
}

impl Ctx {
    fn new() -> Ctx {
        Ctx { q: Fraction::new(29, 30), rho: Fraction::new(1704, 1711), cache: RefCell::new(HashMap::new()) }
    }
    fn gauge(&self, n: &BigInt) -> Fraction {
        if n.is_zero() {
            return Fraction::zero();
        }
        if let Some(hit) = self.cache.borrow().get(n) {
            return hit.clone();
        }
        let k = n.magnitude().bits() - 1;
        let value = self.q.pow(exp(k)) * Fraction::new((BigInt::one() << k) + n * 14, 15);
        self.cache.borrow_mut().insert(n.clone(), value.clone());
        value
    }
    fn gauge_u(&self, n: u64) -> Fraction {
        self.gauge(&big(n))
    }
    fn geometric(&self, k: u64) -> Fraction {
        (Fraction::one() - self.rho.pow(exp(k))) / (Fraction::one() - &self.rho)
    }
    /// `n*Q^k + (2Q)^k + (3/2)^k`
    fn majorant(&self, n: &BigInt, k: u64) -> Fraction {
        fi(n.clone()) * self.q.pow(exp(k))
            + (fi(2) * &self.q).pow(exp(k))
            + Fraction::new(3, 2).pow(exp(k))
    }
}

#[derive(Serialize)]
struct Arithmetic {
    continuous_cutoff_range: [u64; 2],
    large_exponents: Vec<u64>,
    large_centers: [&'static str; 3],
    offsets: [i32; 3],
    largest_observed_ratio: Pair,
    at_cutoff: String,
    scope: &'static str,
}

fn arithmetic_checks(ctx: &Ctx, counts: &mut Counter) -> Arithmetic {
    assert!(Fraction::one() - &ctx.rho == Fraction::new(7, 1711) && fi(3) / (Fraction::one() - &ctx.rho) == Fraction::new(5133, 7));
    let mut worst = (Fraction::zero(), BigInt::zero());
    let mut check = |n: &BigInt, counts: &mut Counter| {
        let (a, b) = {
            let a = n / 2;
            let b = (n - BigInt::one()).max(BigInt::zero()) / 2 * 3 + 2;
            (a, b)
        };
        let k = n.magnitude().bits() - 1;
        let p = BigInt::one() << (k - 1);
        assert!(&p * 2 <= *n && *n < &p * 4);
        assert!(p <= a && a < &p * 2 && &p * 2 <= b && b < &p * 8);
        if b < &p * 4 {
            assert!(
                BigInt::from(295) * (&p * 88 + &a * 420 + &b * 406) <= BigInt::from(17040) * (&p * 2 + n * 14)
            );
            counts.add("low_cell_integer_inequalities", 1);
        } else {
            assert!(
                BigInt::from(295) * (&p * 2132 + &a * 6300 + &b * 5887)
                    <= BigInt::from(255600) * (&p * 2 + n * 14)
            );
            counts.add("high_cell_integer_inequalities", 1);
        }
        let v = ctx.gauge(n);
        let ratio = (ctx.gauge(&a) + ctx.gauge(&b)) / (fi(2) * &v);
        assert!(ratio <= ctx.rho);
        let qk = ctx.q.pow(exp(k));
        assert!(Fraction::one() <= v && v <= fi(n.clone()) * &qk);
        assert!(&qk * fi(n + (BigInt::from(2) << k)) <= fi(3) * &v);
        assert!(ctx.majorant(n, k) <= fi(3) * &v);
        if ratio > worst.0 {
            worst = (ratio, n.clone());
        }
        counts.add("exact_gauge_and_contraction_checks", 1);
    };
    for n in 2u64..65537 {
        check(&big(n), counts);
    }
    let exponents: Vec<u64> = (3..129).chain([256, 512, 1024]).collect();
    for &k in &exponents {
        let two_k = BigInt::one() << k;
        for center in [two_k.clone(), (&two_k * 4) / 3, &two_k * 2] {
            for offset in [-1i32, 0, 1] {
                check(&(&center + offset), counts);
                counts.add("large_dyadic_and_breakpoint_arithmetic_checks", 1);
            }
        }
    }
    for k in 0..257u64 {
        let g = ctx.geometric(k);
        assert!(Fraction::zero() <= g && g <= Fraction::new(1711, 7));
        assert!(ctx.geometric(k + 1) == Fraction::one() + &ctx.rho * &g);
        counts.add("geometric_sum_checks", 1);
    }
    Arithmetic {
        continuous_cutoff_range: [2, 65536],
        large_exponents: exponents,
        large_centers: ["2^k", "floor(4*2^k/3)", "2^(k+1)"],
        offsets: [-1, 0, 1],
        largest_observed_ratio: pair(&worst.0),
        at_cutoff: worst.1.to_string(),
        scope: "Exact auxiliary cutoff arithmetic, not Collatz orbit checks at enormous cutoffs.",
    }
}

fn collect_queries(configurations: &[(u64, usize, u64)]) -> BTreeSet<u64> {
    let mut queries: BTreeSet<u64> = [0, 1].into();
    for &(h, depth, n) in configurations {
        let mut frontier: BTreeSet<u64> = [n].into();
        for _ in 0..=depth {
            queries.extend(frontier.iter().copied());
            frontier = frontier
                .iter()
                .filter(|&&s| s > h)
                .flat_map(|&s| {
                    let (a, b) = children(s);
                    [a, b]
                })
                .collect();
        }
    }
    queries
}

fn bit_length(n: u64) -> u64 {
    u64::from(u64::BITS - n.leading_zeros())
}

#[derive(Serialize)]
struct PrefixCensus {
    maximum_actual_source: u64,
    maximum_ordinary_clock: u64,
    queried_cutoffs: usize,
    floors: Vec<u64>,
    clock_rule: &'static str,
    scope: &'static str,
}

fn step(state: u64) -> u64 {
    if state % 2 == 0 { state / 2 } else { state.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") }
}

fn prefix_profiles(
    ctx: &Ctx,
    queries: &BTreeSet<u64>,
    floors: &[u64],
    counts: &mut Counter,
) -> (HashMap<u64, HashMap<u64, Fraction>>, PrefixCensus) {
    let maximum = *queries.iter().max().unwrap();
    let max_clock = 2 * (bit_length(maximum) - 1);
    let m = usize::try_from(maximum).unwrap();
    let mut states: Vec<u64> = (0..=maximum).collect();
    let mut minima = states.clone();
    let mut snapshots: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    snapshots.insert(0, minima.clone());
    for t in 1..=max_clock {
        for n in 1..=m {
            let state = step(states[n]);
            states[n] = state;
            minima[n] = minima[n].min(state);
        }
        counts.add("time_major_ordinary_steps", maximum);
        if t % 2 == 0 {
            snapshots.insert(t, minima.clone());
        }
    }
    // Independent source-major replay checks every retained minimum snapshot.
    for n in 1..=m {
        let mut state = count(n);
        let mut minimum = state;
        assert!(snapshots[&0][n] == minimum);
        counts.add("independent_prefix_minimum_comparisons", 1);
        for t in 1..=max_clock {
            state = step(state);
            minimum = minimum.min(state);
            counts.add("source_major_ordinary_steps", 1);
            if t % 2 == 0 {
                assert!(snapshots[&t][n] == minimum);
                counts.add("independent_prefix_minimum_comparisons", 1);
            }
        }
    }
    let mut values: HashMap<u64, HashMap<u64, Fraction>> =
        floors.iter().map(|&h| (h, HashMap::from([(0u64, Fraction::zero())]))).collect();
    for (&t, snapshot) in &snapshots {
        let k = t / 2;
        let mut sums: Vec<u64> = vec![0; floors.len()];
        for n in 1..=m {
            for (i, &h) in floors.iter().enumerate() {
                if snapshot[n] > h {
                    sums[i] += snapshot[n];
                }
            }
            let nn = count(n);
            if bit_length(nn) - 1 == k {
                for (i, &h) in floors.iter().enumerate() {
                    let value = Fraction::new(big(sums[i]), big(nn));
                    let majorant = ctx.majorant(&big(nn), k);
                    assert!(Fraction::zero() <= value && value <= majorant && majorant <= fi(3) * ctx.gauge_u(nn));
                    if nn <= h {
                        assert!(value.is_zero());
                    }
                    counts.add("actual_variable_clock_mean_majorant_checks", 1);
                    if queries.contains(&nn) {
                        values.get_mut(&h).unwrap().insert(nn, value);
                    }
                }
            }
        }
    }
    assert!(floors.iter().all(|h| values[h].keys().copied().collect::<BTreeSet<u64>>() == *queries));
    (
        values,
        PrefixCensus {
            maximum_actual_source: maximum,
            maximum_ordinary_clock: max_clock,
            queried_cutoffs: queries.len(),
            floors: floors.to_vec(),
            clock_rule: "T(N)=2*floor(log2(N)) for N>=1",
            scope: "Actual finite PREFIX minima, recomputed in two traversal orders. No global minimum is assigned to an unresolved prefix.",
        },
    )
}

#[derive(Clone, Copy)]
enum Kind {
    Saturated,
    Oscillating,
    Prefix,
}

type Four = [Fraction; 4];

struct Tree<'a> {
    ctx: &'a Ctx,
    h: u64,
    kind: Kind,
    prefix: &'a HashMap<u64, Fraction>,
    residual_memo: RefCell<HashMap<u64, Fraction>>,
    backward_memo: HashMap<(usize, u64), Four>,
}

impl Tree<'_> {
    fn f(&self, m: u64) -> Fraction {
        match self.kind {
            Kind::Saturated => if m <= self.h { Fraction::zero() } else { fi(3) * self.ctx.gauge_u(m) },
            Kind::Oscillating => {
                if m <= self.h {
                    Fraction::zero()
                } else {
                    fi(2) * self.ctx.gauge_u(m) * Fraction::new(big((17 * m + 3) % 19), 19)
                }
            }
            Kind::Prefix => self.prefix[&m].clone(),
        }
    }
    fn residual(&self, m: u64) -> Fraction {
        if let Some(hit) = self.residual_memo.borrow().get(&m) {
            return hit.clone();
        }
        let (a, b) = children(m);
        let value = self.f(m) - (self.f(a) + self.f(b)) / fi(2);
        self.residual_memo.borrow_mut().insert(m, value.clone());
        value
    }
    fn backward(&mut self, k: usize, m: u64) -> Four {
        if let Some(hit) = self.backward_memo.get(&(k, m)) {
            return hit.clone();
        }
        let result = if m <= self.h {
            [Fraction::zero(), Fraction::zero(), Fraction::zero(), Fraction::zero()]
        } else if k == 0 {
            [self.f(m), Fraction::zero(), Fraction::zero(), Fraction::one()]
        } else {
            let (a, b) = children(m);
            let lower = self.backward(k - 1, a);
            let upper = self.backward(k - 1, b);
            let r = self.residual(m);
            let half = |i: usize| (&lower[i] + &upper[i]) / fi(2);
            [half(0), &r + half(1), r.abs() + half(2), half(3)]
        };
        self.backward_memo.insert((k, m), result.clone());
        result
    }
}

#[derive(Serialize)]
struct Row {
    profile: &'static str,
    floor: u64,
    initial_cutoff: u64,
    depth: usize,
    initial_value: Pair,
    terminal: Pair,
    signed_occupation: Pair,
    absolute_occupation: Pair,
    survival_probability: Pair,
    negative_active_states: u64,
    positive_active_states: u64,
}

#[derive(Serialize)]
struct Trees {
    prefix_census: PrefixCensus,
    rows: Vec<Row>,
    scope: &'static str,
}

fn tree_checks(ctx: &Ctx, counts: &mut Counter) -> Trees {
    let configurations: Vec<(u64, usize, u64)> = [1u64, 4, 16]
        .iter()
        .flat_map(|&h| [7u64, 31, 64, 127].map(move |n| (h, 12usize, n)))
        .collect();
    let queries = collect_queries(&configurations);
    let (prefix, census) = prefix_profiles(ctx, &queries, &[1, 4, 16], counts);
    let mut rows = Vec::new();
    for &(h, depth, n) in &configurations {
        for (name, kind) in [
            ("gauge_saturated_synthetic", Kind::Saturated),
            ("oscillating_synthetic", Kind::Oscillating),
            ("actual_variable_clock_prefix_mean", Kind::Prefix),
        ] {
            let mut tree = Tree {
                ctx,
                h,
                kind,
                prefix: &prefix[&h],
                residual_memo: RefCell::new(HashMap::new()),
                backward_memo: HashMap::new(),
            };
            let mut frontier: BTreeMap<u64, Fraction> = BTreeMap::new();
            if n > h {
                frontier.insert(n, Fraction::one());
            }
            let (mut signed, mut absolute) = (Fraction::zero(), Fraction::zero());
            let mut history: Vec<Fraction> = Vec::new();
            let (mut negative, mut positive) = (0u64, 0u64);
            let (mut terminal, mut survival) = (Fraction::zero(), Fraction::zero());
            let gn = ctx.gauge_u(n);
            for j in 0..=depth {
                terminal = frontier.iter().map(|(&m, mass)| mass * tree.f(m)).sum();
                survival = frontier.values().sum();
                let expected = tree.backward(j, n);
                assert!([&terminal, &signed, &absolute, &survival].iter().zip(expected.iter()).all(|(x, y)| *x == y));
                assert!(&signed + &terminal == tree.f(n));
                let rj = ctx.rho.pow(exp(count(j)));
                assert!(Fraction::zero() <= terminal && terminal <= fi(3) * &rj * &gn);
                assert!(survival <= &rj * &gn);
                assert!(Fraction::zero() <= absolute && absolute <= fi(3) * ctx.geometric(count(j)) * &gn);
                history.push(absolute.clone());
                counts.add("forward_backward_tree_depth_comparisons", 1);
                if j == depth {
                    break;
                }
                let mut following: BTreeMap<u64, Fraction> = BTreeMap::new();
                for (&m, mass) in &frontier {
                    let fm = tree.f(m);
                    let gm3 = fi(3) * ctx.gauge_u(m);
                    assert!(Fraction::zero() <= fm && fm <= gm3);
                    let r = tree.residual(m);
                    assert!(r.abs() <= gm3);
                    negative += u64::from(r.is_negative());
                    positive += u64::from(r.is_positive());
                    signed += mass * &r;
                    absolute += mass * r.abs();
                    counts.add("active_state_residual_checks", 1);
                    let (a, b) = children(m);
                    for child in [a, b] {
                        if child > h {
                            *following.entry(child).or_insert_with(Fraction::zero) += mass / fi(2);
                        }
                    }
                }
                frontier = following;
            }
            for j in 0..=depth {
                let bound = Fraction::new(5133, 7) * ctx.rho.pow(exp(count(j))) * &gn;
                for k in 0..(depth + 1 - j) {
                    let tail = &history[j + k] - &history[j];
                    assert!(Fraction::zero() <= tail && tail <= bound);
                    counts.add("absolute_tail_window_checks", 1);
                }
            }
            counts.add("independent_recursive_states", count(tree.backward_memo.len()));
            counts.add("cutoff_profile_trees", 1);
            rows.push(Row {
                profile: name,
                floor: h,
                initial_cutoff: n,
                depth,
                initial_value: pair(&tree.f(n)),
                terminal: pair(&terminal),
                signed_occupation: pair(&signed),
                absolute_occupation: pair(&absolute),
                survival_probability: pair(&survival),
                negative_active_states: negative,
                positive_active_states: positive,
            });
        }
    }
    Trees {
        prefix_census: census,
        rows,
        scope: "Exact forward mass propagation and independent memoized backward recurrences. Synthetic profiles are explicitly separate from finite Collatz population means.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-green-kernel-")`.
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
    let path = env::temp_dir().join(format!("collatz-green-kernel-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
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

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        if stem == "MinimumGreenKernel" {
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == expected.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
        }
        for (_, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x));
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    drop(directory);
    (version, builds)
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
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
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    status: &'static str,
    counts: &'a Counter,
    arithmetic: &'a Arithmetic,
    cutoff_trees: &'a Trees,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: usize,
    finite_replay_counts: Counter,
    kernel_scope: &'static str,
    written_scope: [&'static str; 3],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: collatz_search::python_dict::OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Counter,
    prefix_census: &'a PrefixCensus,
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (filename, expected) in hashes {
        assert!(digest(&root(filename)) == expected.as_str().unwrap(), "{filename}");
    }
    println!("Authenticated prior files: {}", hashes.len());
    let (version, builds) = build();
    let ctx = Ctx::new();
    let mut counts = Counter::new();
    let arithmetic = arithmetic_checks(&ctx, &mut counts);
    println!("All exact gauge, integer-cell and breakpoint checks passed.");
    let trees = tree_checks(&ctx, &mut counts);
    fs::write(
        out.join("replay.json"),
        json_text(&Replay { status: "passed", counts: &counts, arithmetic: &arithmetic, cutoff_trees: &trees }),
    )
    .unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/MINIMUM-GREEN-KERNEL.md", PRIOR].map(String::from));
    let mut written: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    written.sort();
    files.extend(written);
    let mut sha256 = collatz_search::python_dict::OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: hashes.len(),
        finite_replay_counts: counts.clone(),
        kernel_scope: "All-cutoff rational gauge contraction; finite killed-terminal and occupation bounds; absolute residual tail and signed truncation bounds under an explicit majorant; exact least-counterexample diagonal mean; conditional finite residual diagnostic.",
        written_scope: [
            "Elementary parity counting bounds the actual global-minimum mean by 3V, independently of prior analytic mixing.",
            "The finite bounds imply almost-sure floor absorption and absolute integrability of the infinite residual occupation, with explicit geometric tails.",
            "A least counterexample A requires sup over n>=A of max(R_(A-1)(n),0)/V(n) >= 7/(1711*V(A)).",
        ],
        external_dependency: "None for the new argument; infinite probabilistic assembly remains written, not formalized in a measure-theory library.",
        finite_scope_limit: "Python exact integer/rational checks are independent evidence, not new Lean population certificates. The Collatz census uses only finite prefix minima with T(N)=2*floor(log2 N). Enormous cutoff tests are auxiliary arithmetic. Large fractions use tagged outward enclosures and binary digests for output only.",
        not_proved: [
            "A uniform subunit global-minimum tail budget.",
            "An independent positive residual bound contradicting the least-counterexample diagnostic.",
            "Uniform integrability of actual minima, vanishing nonconvergent mass, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    print!(
        "{}",
        json_text(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts, prefix_census: &trees.prefix_census })
    );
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
    fn small_fractions_are_pairs_and_children_match() {
        assert_eq!(children(2), (1, 2));
        assert_eq!(children(7), (3, 11));
        let ctx = Ctx::new();
        assert_eq!(ctx.gauge_u(0), Fraction::zero());
        assert!(matches!(pair(&Fraction::new(1, 3)), Pair::Small(_)));
    }
}
