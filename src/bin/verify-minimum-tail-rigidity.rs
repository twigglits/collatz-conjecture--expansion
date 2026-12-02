//! Minimum-tail rigidity (exhaustive four-state maps, finite Collatz prefix minima) and an
//! explicitly NON-Collatz gauge barrier on the density comparison map, with the Lean builds of the
//! files behind it. It reproduces the output of the Python script `verify_minimum_tail_rigidity.py`.
//!
//! Kernel implications do not establish their uniform Collatz budget premise. The comparison
//! map's infinite escaping spine has an existing kernel proof; no fuel timeout is treated as
//! escape. Infinite moment conclusions are written deductions.

#[path = "../density_countermodel.rs"]
mod density_countermodel;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use density_countermodel::{spine, spine_index, step as comparison_step};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-minimum-tail-rigidity.rs";
const OUT_DIR: &str = "results/minimum-tail-rigidity";
const SOURCES: [&str; 4] = [
    "CollatzContradiction.lean", "lean/ClockedMinimum.lean",
    "lean/DensityCountermodel.lean", "lean/MinimumTailRigidity.lean",
];
const THEOREMS: [&str; 19] = [
    "minimum_attained", "minimum_le", "minimum_positive", "minimum_idempotent",
    "term_le_sum", "sum_mono", "diagonal_tail_lower", "tail_budget_rigidity",
    "minimum_budget_iff_bounded", "prefix_lower_bound", "minimum_le_prefix",
    "tail_term_mono", "finite_prefix_budget", "bounded_minimum_verified_floor",
    "finite_prefix_verified_floor", "comparison_spine_minimum", "dyadic_budget_bound",
    "progression_count_weight", "uniform_atom_majorant",
];
const PRIORS: [&str; 3] = [
    "results/critical-clock-window/verification.json",
    "results/cutoff-descent/verification.json",
    "results/density-countermodel/verification.json",
];

/// An integer written as a JSON number of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = self.0.to_string().parse().expect("integer literal");
        number.serialize(serializer)
    }
}

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pair(x: &Fraction) -> [Big; 2] {
    [Big(x.numerator().clone()), Big(x.denominator().clone())]
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn bit_length(n: &BigInt) -> usize {
    usize::try_from(n.bits()).expect("fits")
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

fn tail_sum(values: &[u64], floor: u64) -> u64 {
    values.iter().filter(|&&n| n > floor).sum()
}

#[derive(Serialize)]
struct FiniteExample {
    map_on_1_through_4: Vec<usize>,
    floor: u64,
    attained_minimum: u64,
    diagonal_sum: u64,
}

/// Exhaust all maps on four positive states, including other cycles.
fn finite_maps(counts: &mut Counter) -> Vec<FiniteExample> {
    let mut examples = Vec::new();
    for code in 0..256usize {
        let word: Vec<usize> = (0..4).map(|i| (code >> (2 * (3 - i))) % 4 + 1).collect();
        let mut transition = vec![0usize];
        transition.extend(&word);
        let (mut minima, mut prefixes): (Vec<u64>, Vec<Vec<u64>>) = (vec![0], vec![vec![]]);
        for n in 1..=4usize {
            let (mut state, mut seen) = (n, BTreeSet::new());
            while !seen.contains(&state) {
                seen.insert(state);
                state = transition[state];
            }
            minima.push(u64::try_from(*seen.iter().next().expect("nonempty")).unwrap());
            let (mut state, mut minimum, mut sequence) = (n, n, Vec::new());
            for _ in 0..9 {
                minimum = minimum.min(state);
                sequence.push(u64::try_from(minimum).unwrap());
                state = transition[state];
            }
            assert!(sequence[4] == minima[n]);
            prefixes.push(sequence);
        }
        for n in 1..=4usize {
            let m = usize::try_from(minima[n]).unwrap();
            assert!(minima[m] == minima[n]);
            counts.add("finite_map_minimum_idempotence_checks", 1);
        }
        for h in 0..5u64 {
            let budgets: Vec<u64> = (1..=4usize).map(|n| tail_sum(&minima[1..=n], h)).collect();
            let bounded = *minima.iter().max().unwrap() <= h;
            assert!(budgets.iter().zip(1u64..).all(|(total, n)| *total < n) == bounded);
            counts.add("exhaustive_finite_map_budget_equivalences", 1);
            if !bounded {
                let a = *minima[1..].iter().find(|&&m| m > h).unwrap();
                assert!(budgets[usize::try_from(a).unwrap() - 1] >= a);
                counts.add("finite_map_diagonal_witnesses", 1);
                if examples.len() < 8 {
                    examples.push(FiniteExample {
                        map_on_1_through_4: word.clone(),
                        floor: h,
                        attained_minimum: a,
                        diagonal_sum: budgets[usize::try_from(a).unwrap() - 1],
                    });
                }
            }
            for t in [0usize, 1, 2, 4, 8] {
                let sums: Vec<u64> = (1..=4usize)
                    .map(|n| {
                        let column: Vec<u64> = (1..=n).map(|j| prefixes[j][t]).collect();
                        tail_sum(&column, h)
                    })
                    .collect();
                assert!(budgets.iter().zip(&sums).all(|(b, s)| b <= s));
                assert!(!sums.iter().zip(1u64..).all(|(s, n)| *s < n) || bounded);
                counts.add("finite_map_prefix_budget_implications", 1);
            }
        }
        counts.add("complete_four_state_maps", 1);
    }
    examples
}

#[derive(Serialize)]
struct PrefixRow {
    source_cutoff: usize,
    floor: u64,
    ordinary_clock: usize,
    prefix_minimum_tail_sum: u64,
    strict_budget_at_this_cutoff: bool,
}

#[derive(Serialize)]
struct ActualPrefixes {
    maximum_source: usize,
    clocks: [usize; 8],
    rows: Vec<PrefixRow>,
    scope: &'static str,
}

fn collatz_prefixes(counts: &mut Counter) -> ActualPrefixes {
    let clocks = [0usize, 1, 2, 8, 16, 32, 64, 128];
    let maximum = 8192usize;
    let mut rows: Vec<Vec<u64>> = clocks.iter().map(|_| vec![0]).collect();
    for n in 1..=maximum {
        let n = u64::try_from(n).unwrap();
        let (mut state, mut minimum) = (n, n);
        let mut steps = 0u64;
        for t in 0..=clocks[7] {
            minimum = minimum.min(state);
            if let Some(i) = clocks.iter().position(|&c| c == t) {
                rows[i].push(minimum);
            }
            if t < clocks[7] {
                state = if state & 1 == 1 {
                    state.checked_mul(3).and_then(|s| s.checked_add(1)).expect("no overflow")
                } else {
                    state / 2
                };
                steps += 1;
            }
        }
        counts.add("actual_ordinary_collatz_steps", steps);
        counts.add("actual_collatz_prefixes", 1);
    }
    let mut sample = Vec::new();
    for h in [1u64, 4, 16, 64, 256] {
        for n in [32usize, 64, 128, 256, 512, 1024, 2048, 4096, 8192] {
            let mut previous: Option<u64> = None;
            for (i, &t) in clocks.iter().enumerate() {
                let total = tail_sum(&rows[i][1..=n], h);
                if let Some(p) = previous {
                    assert!(total <= p);
                    counts.add("actual_prefix_tail_monotonicity_checks", 1);
                }
                previous = Some(total);
                sample.push(PrefixRow {
                    source_cutoff: n,
                    floor: h,
                    ordinary_clock: t,
                    prefix_minimum_tail_sum: total,
                    strict_budget_at_this_cutoff: total < u64::try_from(n).unwrap(),
                });
            }
        }
    }
    assert!(sample.iter().any(|r| r.strict_budget_at_this_cutoff));
    assert!(sample.iter().any(|r| !r.strict_budget_at_this_cutoff));
    ActualPrefixes {
        maximum_source: maximum,
        clocks,
        rows: sample,
        scope: "Finite-prefix minima only. No future minimum or convergence decision; no assertion for all cutoffs.",
    }
}

fn minimum_formula(n: &BigInt) -> BigInt {
    let tz = n.trailing_zeros().expect("positive");
    let odd = n >> tz;
    if &odd % 4u32 == BigInt::one() {
        return BigInt::one();
    }
    let index = (odd + 1u32) / 4u32;
    let low = index.trailing_zeros().expect("positive");
    (BigInt::one() << (low + 2)) - 1u32
}

/// Follow actual comparison steps to 1 or the already proved escaping spine.
fn classified_minimum(n: &BigInt, steps: &mut u64) -> (BigInt, bool) {
    let (mut state, mut minimum, mut seen) = (n.clone(), n.clone(), HashSet::new());
    loop {
        if state < minimum {
            minimum = state.clone();
        }
        if state.is_one() {
            return (minimum, false);
        }
        if spine_index(&state).is_some() {
            return (minimum, true);
        }
        assert!(!seen.contains(&state) && seen.len() < 1024, "unclassified");
        seen.insert(state.clone());
        state = comparison_step(&state);
        *steps += 1;
    }
}

fn atom_count(n: &BigInt, k: usize) -> BigInt {
    let v = spine(k);
    let (mut total, mut scaled) = (BigInt::zero(), n.clone());
    while scaled >= v {
        total += (&scaled - &v) / (2u32 * (&v + 1u32)) + 1u32;
        scaled /= 2u32;
    }
    total
}

fn gauge_weight(v: &BigInt, q: u32) -> Fraction {
    assert!(v.is_one() || spine_index(v).is_some());
    let level = bit_length(&(v + 1u32)) - 1;
    assert!(BigInt::one() << level == v + 1u32);
    fr(v.clone(), BigInt::from(level).pow(q))
}

#[derive(Serialize)]
struct Tail {
    floor: u64,
    least_spine_index_above_floor: usize,
    weighted_mean_tail: [Big; 2],
    uniform_bound_when_q_greater_than_one: Option<[Big; 2]>,
}

#[derive(Serialize)]
struct Gauge {
    q: u32,
    weight: &'static str,
    mean: [Big; 2],
    tails: Vec<Tail>,
}

#[derive(Serialize)]
struct PopulationRow {
    source_cutoff: u64,
    escaping_sources: u64,
    linear_minimum_mean: [Big; 2],
    gauges: Vec<Gauge>,
}

#[derive(Serialize)]
struct Diagonal {
    minimum: Big,
    floor: Big,
    source_cutoff: Big,
    linear_tail_sum: Big,
    normalized_tail: [Big; 2],
}

#[derive(Serialize)]
struct LargeDyadic {
    source_cutoff: String,
    exact_linear_mean: [Big; 2],
}

#[derive(Serialize)]
struct Bracket {
    q: u32,
    spine_terms: usize,
    written_limiting_mean_lower: [Big; 2],
    written_limiting_mean_upper: [Big; 2],
    remainder_bound: [Big; 2],
}

#[derive(Serialize)]
struct Comparison {
    map: &'static str,
    maximum_source: u64,
    population_rows: Vec<PopulationRow>,
    linear_diagonal_witnesses: Vec<Diagonal>,
    large_dyadic_count_formula_checks: Vec<LargeDyadic>,
    gauge_limit_brackets_from_written_series: Vec<Bracket>,
    scope: &'static str,
}

fn comparison_gauges(counts: &mut Counter) -> Comparison {
    let maximum = 32768u64;
    // The histogram of minima, as a dict in order of first use.
    let mut histogram: Vec<(BigInt, u64)> = Vec::new();
    let (mut sample, mut diagonal) = (Vec::new(), Vec::new());
    let gauges = [0u32, 1, 2, 3];
    let selected = [64u64, 256, 1024, 4096, 16384, maximum];
    let floors = [1u64, 3, 7, 15, 31, 63, 255, 1023, 4095];
    let (mut escaping, mut linear_sum) = (0u64, BigInt::zero());
    let count_of = |histogram: &Vec<(BigInt, u64)>, v: &BigInt| {
        histogram.iter().find(|(x, _)| x == v).map_or(0, |(_, a)| *a)
    };
    for n in 1..=maximum {
        let nn = big(n);
        let mut steps = 0u64;
        let (actual, escape) = classified_minimum(&nn, &mut steps);
        if steps > 0 {
            counts.add("comparison_map_direct_steps", steps);
        }
        assert!(actual == minimum_formula(&nn));
        assert!(escape == (actual != BigInt::one()));
        assert!(minimum_formula(&actual) == actual);
        match histogram.iter_mut().find(|(x, _)| *x == actual) {
            Some(entry) => entry.1 += 1,
            None => histogram.push((actual.clone(), 1)),
        }
        escaping += u64::from(escape);
        linear_sum += &actual;
        counts.add("comparison_map_minimum_classifications", 1);
        let mut checks = 0u64;
        for (v, amount) in &histogram {
            if v.is_one() {
                continue;
            }
            assert!(v * *amount <= 2u32 * &nn);
            assert!((v + 1u32) * *amount <= 3u32 * &nn);
            checks += 1;
        }
        if checks > 0 {
            counts.add("uniform_finite_atom_majorant_checks", checks);
        }
        if spine_index(&nn).is_some() {
            assert!(count_of(&histogram, &nn) == 1);
            let total: BigInt = histogram.iter().filter(|(v, _)| *v > &nn - 1u32).map(|(v, a)| v * *a).sum();
            assert!(total >= nn);
            diagonal.push(Diagonal {
                minimum: Big(nn.clone()),
                floor: Big(&nn - 1u32),
                source_cutoff: Big(nn.clone()),
                linear_tail_sum: Big(total.clone()),
                normalized_tail: pair(&fr(total, nn.clone())),
            });
            counts.add("explicit_escaping_diagonal_witnesses", 1);
        }
        if !selected.contains(&n) {
            continue;
        }
        for k in 0..bit_length(&nn) + 2 {
            assert!(BigInt::from(count_of(&histogram, &spine(k))) == atom_count(&nn, k));
            counts.add("complete_exact_atom_count_comparisons", 1);
        }
        let mut row = PopulationRow {
            source_cutoff: n,
            escaping_sources: escaping,
            linear_minimum_mean: pair(&fr(linear_sum.clone(), nn.clone())),
            gauges: Vec::new(),
        };
        for q in gauges {
            let mut mean = Fraction::zero();
            for (v, amount) in &histogram {
                mean += Fraction::from_int(big(*amount)) * gauge_weight(v, q);
            }
            let mean = mean / Fraction::from_int(nn.clone());
            let level = bit_length(&nn) - 1;
            assert!(nn == BigInt::one() << level);
            let mut exact_dyadic = fr(1, 2) + fr(1, nn.clone());
            for k in 0..level - 1 {
                exact_dyadic += gauge_weight(&spine(k), q) / Fraction::from_int(spine(k) + 1u32);
            }
            assert!(mean == exact_dyadic);
            counts.add("exact_dyadic_gauge_mean_checks", 1);
            let mut tails = Vec::new();
            for h in floors {
                let mut k = 0usize;
                while spine(k) <= big(h) {
                    k += 1;
                }
                let mut tail = Fraction::zero();
                for (v, amount) in &histogram {
                    if *v > big(h) {
                        tail += Fraction::from_int(big(*amount)) * gauge_weight(v, q);
                    }
                }
                let tail = tail / Fraction::from_int(nn.clone());
                let bound = if q > 1 {
                    let bound = fr(3, BigInt::from(q - 1) * BigInt::from(k + 1).pow(q - 1));
                    assert!(tail <= bound);
                    counts.add("nearly_linear_uniform_tail_checks", 1);
                    Some(bound)
                } else {
                    None
                };
                tails.push(Tail {
                    floor: h,
                    least_spine_index_above_floor: k,
                    weighted_mean_tail: pair(&tail),
                    uniform_bound_when_q_greater_than_one: bound.as_ref().map(pair),
                });
            }
            row.gauges.push(Gauge { q, weight: "v/[log_2(v+1)]^q", mean: pair(&mean), tails });
        }
        sample.push(row);
    }

    let mut large_dyadic = Vec::new();
    let levels: Vec<usize> = (1..65).chain([128, 256, 512, 1024]).collect();
    for level in levels {
        let n = BigInt::one() << level;
        let (mut bad_count, mut weighted) = (BigInt::zero(), BigInt::zero());
        for k in 0..level {
            let actual = atom_count(&n, k);
            let expected = if k + 2 <= level { BigInt::one() << (level - k - 2) } else { BigInt::zero() };
            assert!(actual == expected);
            bad_count += &actual;
            weighted += spine(k) * &actual;
            counts.add("large_dyadic_exact_atom_formulas", 1);
        }
        assert!(bad_count == &n / 2u32 - 1u32);
        weighted += &n - &bad_count;
        assert!(weighted == BigInt::from(level - 1) * &n + 2u32);
        counts.add("exact_dyadic_linear_mean_formulas", 1);
        if level >= 64 {
            large_dyadic.push(LargeDyadic {
                source_cutoff: format!("2^{level}"),
                exact_linear_mean: pair(&fr(weighted, n)),
            });
        }
    }

    let mut limiting_brackets = Vec::new();
    for q in [2u32, 3] {
        let terms = 64usize;
        let mut partial = fr(1, 2);
        for k in 0..terms {
            partial += fr(spine(k), (spine(k) + 1u32) * BigInt::from(k + 2).pow(q));
        }
        let remainder = fr(1, BigInt::from(q - 1) * BigInt::from(terms + 1).pow(q - 1));
        let upper = &partial + &remainder;
        limiting_brackets.push(Bracket {
            q,
            spine_terms: terms,
            written_limiting_mean_lower: pair(&partial),
            written_limiting_mean_upper: pair(&upper),
            remainder_bound: pair(&remainder),
        });
    }
    for k in 1..257u64 {
        let square = fr(1, (k + 1) * (k + 1));
        let product = fr(1, k * (k + 1));
        assert!(square <= product && product == fr(1, k) - fr(1, k + 1));
        counts.add("exact_rational_square_tail_comparisons", 1);
    }
    Comparison {
        map: "DensityCountermodel.step, explicitly different from Collatz",
        maximum_source: maximum,
        population_rows: sample,
        linear_diagonal_witnesses: diagonal,
        large_dyadic_count_formula_checks: large_dyadic,
        gauge_limit_brackets_from_written_series: limiting_brackets,
        scope: "All source classifications end at 1 or the previously kernel-proved infinite spine. Gauge series and infinite uniformity are written deductions, not inferred from the samples.",
    }
}

#[derive(Serialize)]
struct BoundedRow {
    source_cutoff: u64,
    minimum_sum: u64,
    mean: [Big; 2],
    diagonal_tail_at_floor_n_minus_one: [u8; 2],
}

#[derive(Serialize)]
struct Bounded {
    map: &'static str,
    written_conclusion: &'static str,
    power_of_two_rows: Vec<BoundedRow>,
}

/// The second altered map J doubles powers of two >1 and sends others to 1.
fn bounded_mean_comparison(counts: &mut Counter) -> Bounded {
    let (mut total, mut rows) = (0u64, Vec::new());
    for n in 1..32769u64 {
        let is_spine = n > 1 && n & (n - 1) == 0;
        let minimum = if is_spine { n } else { 1 };
        total += minimum;
        assert!(total < 3 * n);
        counts.add("bounded_first_mean_comparison_checks", 1);
        if is_spine {
            assert!(total == 3 * n - u64::from(n.ilog2()) - 2);
            rows.push(BoundedRow {
                source_cutoff: n,
                minimum_sum: total,
                mean: pair(&fr(total, n)),
                diagonal_tail_at_floor_n_minus_one: [1, 1],
            });
        }
    }
    Bounded {
        map: "J(2^k)=2^(k+1) for k>=1; J(n)=1 otherwise. Not Collatz; does not retain even halving.",
        written_conclusion: "Uniform first means are bounded by 3 and their supremum is 3, but minimum tails are not uniformly integrable. The limiting minimum law is delta_1.",
        power_of_two_rows: rows,
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: u32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: PyFloat,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

/// The matches of the regular expression
/// `^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)` with
/// `re.M`, as (name, axiom list) pairs, found left to right without overlap.
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let (mut blocks, mut i) = (Vec::new(), 0);
    while i <= text.len() {
        let at_line_start = i == 0 || text.as_bytes()[i - 1] == b'\n';
        if at_line_start && text[i..].starts_with('\'') {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(after) = rest.strip_prefix(" depends on axioms:") {
                    let after = after.trim_start();
                    if let Some(body) = after.strip_prefix('[') {
                        if let Some(k) = body.find(']') {
                            blocks.push((name.to_owned(), body[..k].to_owned()));
                            i = text.len() - (body.len() - k - 1);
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
        match text[i..].chars().next() {
            Some(c) => i += c.len_utf8(),
            None => break,
        }
    }
    blocks
}

/// A temporary directory removed when dropped, like `tempfile.TemporaryDirectory`.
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
    let path = env::temp_dir().join(format!("collatz-minimum-tail-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    let dir = &directory.0;
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = dir.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let args = ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()];
        let started = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&args)
            .current_dir(ROOT)
            .env("LEAN_PATH", dir)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&result.stdout).replace("\r\n", "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        for s in ["warning:", "error:", "sorryAx", "ofReduceBool"] {
            assert!(!text.contains(s), "{s} in {source}");
        }
        let blocks = axiom_blocks(&text);
        if source == SOURCES[3] {
            let names: BTreeSet<&str> = blocks.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(blocks.len() == THEOREMS.len());
        }
        for (name, axioms) in &blocks {
            assert!(
                axioms.split(',').map(str::trim).filter(|s| !s.is_empty())
                    .all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s)),
                "{name}"
            );
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command: args.to_vec(),
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: PyFloat(round(started.elapsed().as_secs_f64(), 3)),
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
    counts: &'a Counter,
    finite_map_diagonal_examples: &'a Vec<FiniteExample>,
    actual_collatz_finite_prefixes: &'a ActualPrefixes,
    escaping_comparison_gauges: &'a Comparison,
    bounded_mean_comparison: &'a Bounded,
}

#[derive(Serialize)]
struct SourceReview {
    date: &'static str,
    urls: [&'static str; 2],
    scope: &'static str,
}

#[derive(Serialize)]
struct Verification<'a> {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: OrderedMap<usize>,
    finite_replay_counts: &'a Counter,
    kernel_scope: &'static str,
    written_scope: [&'static str; 5],
    external_dependency: &'static str,
    source_review: SourceReview,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Counter,
}

fn main() {
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let mut prior_counts = OrderedMap::new();
    for path in PRIORS {
        let prior: Value = serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap();
        assert!(prior["status"] == "passed");
        let hashes = prior["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(expected == digest(&root(filename)).as_str(), "{filename}");
        }
        prior_counts.insert(path, hashes.len());
    }
    let shown: Vec<String> = prior_counts.iter().map(|(k, v)| format!("'{k}': {v}")).collect();
    println!("Authenticated prior manifests: {{{}}}", shown.join(", "));
    let (version, builds) = build();
    let mut counts = Counter::new();
    let finite = finite_maps(&mut counts);
    let actual = collatz_prefixes(&mut counts);
    println!("Finite-map rigidity and actual Collatz prefix checks passed.");
    let comparison = comparison_gauges(&mut counts);
    let bounded = bounded_mean_comparison(&mut counts);
    println!("Exact comparison-map classifications, atom counts and gauge checks passed.");
    let replay = Replay {
        status: "passed",
        counts: &counts,
        finite_map_diagonal_examples: &finite,
        actual_collatz_finite_prefixes: &actual,
        escaping_comparison_gauges: &comparison,
        bounded_mean_comparison: &bounded,
    };
    fs::write(root(OUT_DIR).join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend(
        [
            SELF_PATH, "src/density_countermodel.rs",
            "docs/MINIMUM-TAIL-RIGIDITY.md", "docs/DENSITY-COUNTERMODEL.md",
            "docs/MINIMUM-LOG-MOMENTS.md", "docs/CRITICAL-CLOCK-WINDOW.md",
        ]
        .map(str::to_owned),
    );
    files.extend(PRIORS.map(str::to_owned));
    let mut listed: Vec<String> = fs::read_dir(root(OUT_DIR))
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    listed.sort();
    files.extend(listed);
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let result = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: prior_counts,
        finite_replay_counts: &counts,
        kernel_scope: "Attained actual Collatz minimum and its idempotence; diagonal lower bound and uniform linear-tail rigidity; finite-prefix sufficient budget and verified-floor implication; the explicitly altered map's all-time spine minimum; finite counting and dyadic-budget arithmetic.",
        written_scope: [
            "Uniform integrability of the actual minimum itself is equivalent to a finite global minimum bound, hence to a finite collection of eventual cycles. A verified floor would select the known cycle.",
            "In the escaping comparison map, all finite-population minimum atoms are bounded by three times their limiting mass.",
            "For every nonnegative finite weight w, uniform minimum-level weighted-tail decay in that comparison map is equivalent to summability of w(2^(k+2)-1)/2^(k+2).",
            "Consequently all powers p<1, all logarithmic powers and weights m/[log_2(m+1)]^q for q>1 have vanishing uniform tails despite positive-density escape.",
            "A separate map with zero-density escape has uniformly bounded first means and limiting minimum law delta_1, but fails first-moment uniform integrability.",
        ],
        external_dependency: "None for the new implications or comparison-map moment deductions. Prior Collatz mixing is context only, not a premise of the rigidity theorem.",
        source_review: SourceReview {
            date: "2026-10-14",
            urls: [
                "https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/",
                "https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html",
            ],
            scope: "Checked advertised growing-threshold and target-dependent quantifiers; no new external theorem or fresh external Lean replay used.",
        },
        finite_scope_limit: "Actual Collatz work uses bounded prefixes only. Comparison-map escape uses the prior all-time kernel formulas, not timeouts. Exact rational gauge checks are finite; infinite moment statements have separate written proofs. No floating-point proof decisions.",
        not_proved: [
            "A uniform linear minimum-tail budget for Collatz, even at one verified floor.",
            "First-moment uniform integrability of the Collatz minimum.",
            "Vanishing nonconvergent mass, exclusion of all escapes or additional cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(root(OUT_DIR).join("verification.json"), pretty(&result) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts }));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_minimum_formula_and_classification_agree_on_small_sources() {
        let mut steps = 0;
        for n in 1..200u64 {
            let (actual, escape) = classified_minimum(&big(n), &mut steps);
            assert_eq!(actual, minimum_formula(&big(n)));
            assert_eq!(escape, actual != BigInt::one());
        }
        assert_eq!(atom_count(&big(64), 0), big(16));
    }

    #[test]
    fn the_finite_and_bounded_checks_pass() {
        let mut counts = Counter::new();
        assert_eq!(finite_maps(&mut counts).len(), 8);
        assert_eq!(counts.get("complete_four_state_maps"), 256);
        assert_eq!(bounded_mean_comparison(&mut counts).power_of_two_rows.len(), 15);
    }
}
