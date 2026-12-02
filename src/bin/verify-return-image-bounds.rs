//! Exact checks for return-image prefix weights and finite interval sampling: the cubic child and
//! period masses, the first-return prefix trees with their tilted and binary bounds, residue floor
//! counts, ternary projections of the truncated image density, finite integer interval sampling
//! errors, the logarithmic constants, and the fresh Lean builds of six files. Haar logarithmic
//! moments and all infinite probability assertions are written arguments. It reproduces the
//! output of the Python script `verify_return_image_bounds.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-return-image-bounds.rs";
const SOURCE: &str = "lean/ReturnImageBounds.lean";
const SOURCES: [&str; 6] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean", "lean/OrderedWeightDrift.lean",
    "lean/ReversalPersistence.lean", SOURCE];
const PRIOR: [&str; 3] = ["results/count-return-clock/verification.json",
    "results/annulus-height-coupling/verification.json",
    "results/reversal-persistence/verification.json"];
const THEOREMS: [&str; 12] = ["cubic_children", "cubic_mass", "column_le_tilted", "tilted_kraft",
    "column_numerator_bound", "binary_kraft", "prefix_endpoint_bound",
    "equal_count_distance_bound", "image_lift", "residue_count_zero",
    "residue_count_discrepancy", "residue_count_full_period"];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

// Checked integer arithmetic (Python integers do not wrap).
fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("no overflow")
}
fn sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b).expect("no overflow")
}
fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}
fn pw(base: i128, e: i128) -> i128 {
    base.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

/// A JSON integer of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// `Fraction(n, d)` as the pair `[numerator, denominator]` of the reduced fraction.
fn rational(n: i128, d: i128) -> [Big; 2] {
    let x = Fraction::new(n, d);
    [Big(x.numerator().clone()), Big(x.denominator().clone())]
}

fn step(n: i128) -> i128 {
    if n & 1 == 1 { add(mul(3, n), 1).div_euclid(2) } else { n.div_euclid(2) }
}

/// `(n after t steps, number of odd values met)`.
fn direct(t: i128, mut n: i128) -> (i128, i128) {
    let mut a = 0;
    for _ in 0..t {
        a += n & 1;
        n = step(n);
    }
    (n, a)
}

/// `direct` with the word of parities.
fn direct_word(t: i128, mut n: i128) -> (i128, i128, String) {
    let (mut a, mut word) = (0, String::new());
    for _ in 0..t {
        a += n & 1;
        word.push(if n & 1 == 1 { '1' } else { '0' });
        n = step(n);
    }
    (n, a, word)
}

#[derive(Serialize)]
struct CubicRow {
    depth: i128,
    cubic_mass: i128,
}

fn cubic_checks(counts: &mut Counter) -> Vec<CubicRow> {
    let mut rows = Vec::new();
    for t in 0..15_i128 {
        let mut mass = 0;
        for n in 0..(1_i128 << t) {
            let (x, a) = direct(t, n);
            assert!(x < mul(2, pw(3, a)));
            mass = add(mass, pw(3, a));
            let a0 = direct(t + 1, n).1;
            let a1 = direct(t + 1, add(1 << t, n)).1;
            assert!(add(pw(3, a0), pw(3, a1)) == mul(4, pw(3, a)));
            counts.add("actual_cubic_child_and_endpoint_checks", 1);
        }
        assert!(mass == pw(4, t));
        counts.add("exact_cubic_period_masses", 1);
        rows.push(CubicRow { depth: t, cubic_mass: mass });
    }
    rows
}

/// One selected first-return prefix.
struct Prefix {
    tau: i128,
    a: i128,
    x: i128,
    d: i128,
    word: String,
}

#[derive(Default)]
struct Node {
    kids: [Option<usize>; 2],
    stop: bool,
}

/// The prefix tree of the words, a node 0 being the root.
struct Trie(Vec<Node>);

impl Trie {
    fn insert(&mut self, word: &str) {
        let mut cur = 0;
        for c in word.bytes() {
            assert!(!self.0[cur].stop);
            let i = usize::from(c == b'1');
            cur = match self.0[cur].kids[i] {
                Some(n) => n,
                None => {
                    self.0.push(Node::default());
                    let n = self.0.len() - 1;
                    self.0[cur].kids[i] = Some(n);
                    n
                }
            };
        }
        assert!(self.0[cur].kids == [None, None] && !self.0[cur].stop);
        self.0[cur].stop = true;
    }

    fn numerators(&self, node: Option<usize>, h: i128) -> (i128, i128, i128) {
        let Some(n) = node else { return (0, 0, 0) };
        if self.0[n].stop {
            return (pw(2, h), pw(4, h), pw(2, h));
        }
        if h == 0 {
            return (0, 0, 0);
        }
        let even = self.numerators(self.0[n].kids[0], h - 1);
        let odd = self.numerators(self.0[n].kids[1], h - 1);
        (add(even.0, mul(3, odd.0)), add(even.1, mul(3, odd.1)), add(even.2, odd.2))
    }
}

#[derive(Serialize)]
struct PrefixRow {
    depth: i128,
    nonfused_prefix_count: usize,
    binary_mass: [Big; 2],
    multiplier_sum: [Big; 2],
    tilted_mass: [Big; 2],
}

fn first_returns(counts: &mut Counter) -> (Vec<Prefix>, Vec<PrefixRow>) {
    // Even first input. Finite prefix lifts expose higher source bits.
    let mut live: Vec<(i128, i128, i128, i128, i128)> = vec![(0, 0, 2, 0, 1)];
    let (mut selected, mut rows) = (Vec::new(), Vec::new());
    for t in 1..18_i128 {
        let mut nxt = Vec::new();
        for &(r, x, y, a, b) in &live {
            assert!(a < b);
            for bit in 0..2_i128 {
                let rr = add(r, mul(bit, 1 << t));
                let (xx, yy) = (add(x, mul(bit, pw(3, a))), add(y, mul(bit, pw(3, b))));
                let (aa, bb) = (add(a, xx & 1), add(b, yy & 1));
                let (xx, yy) = (step(xx), step(yy));
                counts.add("first_return_prefix_tree_edges", 1);
                if aa == bb {
                    assert!(xx >= yy);
                    counts.add("all_first_return_prefixes", 1);
                    if xx != yy {
                        let (h, dd) = (t + 1, xx - yy);
                        let (dx, da, word) = direct_word(h, rr);
                        let (dy, db) = direct(h, rr + 1);
                        assert!((dx, dy, da, db) == (xx, yy, aa, bb));
                        assert!((1..h).all(|j| direct(j, rr).1 != direct(j, rr + 1).1));
                        assert!(rr % 2 == 0 && rr + 1 < 1 << h);
                        let cap = mul(2, pw(3, aa));
                        assert!(xx < cap && yy < cap && 0 < dd && dd < cap);
                        selected.push(Prefix { tau: h, a: aa, x: xx, d: dd, word });
                        counts.add("nonfused_first_return_prefixes", 1);
                    }
                } else {
                    assert!(aa < bb);
                    nxt.push((rr, xx, yy, aa, bb));
                }
            }
        }
        live = nxt;
        let h = t + 1;
        let mut tree = Trie(vec![Node::default()]);
        for p in &selected {
            tree.insert(&p.word);
        }
        let (column, tilted, binary) = tree.numerators(Some(0), h);
        let total = |f: &dyn Fn(&Prefix) -> i128| selected.iter().fold(0, |s, p| add(s, f(p)));
        assert!(column == total(&|p| mul(pw(3, p.a), pw(2, h - p.tau))));
        assert!(tilted == total(&|p| mul(pw(3, p.a), pw(4, h - p.tau))));
        assert!(binary == total(&|p| pw(2, h - p.tau)));
        assert!(column <= tilted && tilted <= pw(4, h));
        assert!(binary <= pw(2, h - 1));
        for power in 0..3_i128 {
            let weighted = total(&|p| mul(mul(pw(3, p.a), pw(p.d, power)), pw(2, h - p.tau)));
            assert!(weighted <= mul(mul(pw(2, h), pw(2, power)), pw(mul(2, pw(3, power)), h)));
            counts.add("finite_integer_power_column_bounds", 1);
        }
        counts.add("exact_prefix_tree_identities", 1);
        rows.push(PrefixRow {
            depth: h,
            nonfused_prefix_count: selected.len(),
            binary_mass: rational(binary, pw(2, h)),
            multiplier_sum: rational(column, pw(2, h)),
            tilted_mass: rational(tilted, pw(4, h)),
        });
    }
    println!("Exact first-return trees, tilted prefix bounds, and endpoint caps passed.");
    (selected, rows)
}

fn floor_count(start: i128, length: i128, period: i128, residue: i128) -> i128 {
    assert!(0 <= residue && residue < period);
    let shift = period - 1 - residue;
    (start + length + shift).div_euclid(period) - (start + shift).div_euclid(period)
}

fn residue_checks(counts: &mut Counter) {
    let periods: Vec<i128> = (1..33).chain([81, 243, 729]).collect();
    for period in periods {
        let residues: Vec<i128> = if period <= 32 {
            (0..period).collect()
        } else {
            vec![0, 1, period / 2, period - 1]
        };
        for residue in residues {
            for start in [0, 1, period - 1, period, period + 1, 2 * period + 17, 1_000_000_003] {
                for length in [0, 1, 2, period - 1, period, period + 1, 2 * period + 3, 4 * period + 7] {
                    let actual = i128::try_from((start..start + length).filter(|n| n % period == residue).count())
                        .expect("fits in i128");
                    let result = floor_count(start, length, period, residue);
                    assert!(result == actual);
                    assert!((period * result - length).abs() < period);
                    if length == period {
                        assert!(result == 1);
                    }
                    counts.add("direct_interval_residue_counts", 1);
                }
            }
        }
    }
}

fn projected_density(prefixes: &[&Prefix], h: i128, l: i128) -> Vec<i128> {
    let size = usize::try_from(pw(3, l)).expect("fits in usize");
    let mut values = vec![0_i128; size];
    for p in prefixes {
        if p.tau > h {
            continue;
        }
        let a = p.a.min(l);
        let period = pw(3, a);
        let coefficient = mul(period, pw(2, h - p.tau));
        let step = usize::try_from(period).expect("fits in usize");
        let first = usize::try_from(p.x % period).expect("fits in usize");
        for r in (first..size).step_by(step) {
            values[r] = add(values[r], coefficient);
        }
    }
    values
}

#[derive(Serialize)]
struct ProjectionRow {
    projection_depth: i128,
    #[serde(rename = "L1_difference")]
    l1_difference: [Big; 2],
    twice_odd_count_tail_mass: [Big; 2],
}

#[derive(Serialize)]
struct Density {
    return_cutoff: i128,
    full_ternary_period: i128,
    density_mass: [Big; 2],
    projections: Vec<ProjectionRow>,
}

fn density_checks(prefixes: &[Prefix], counts: &mut Counter) -> Density {
    let h = 14;
    let selected: Vec<&Prefix> = prefixes.iter().filter(|p| p.tau <= h).collect();
    let maximum_a = selected.iter().map(|p| p.a).max().expect("a nonempty selection");
    let (period, denominator) = (pw(3, maximum_a), pw(2, h));
    let values = projected_density(&selected, h, maximum_a);
    let total = |f: &dyn Fn(&Prefix) -> bool| {
        selected.iter().filter(|p| f(p)).fold(0, |s, p| add(s, pw(2, h - p.tau)))
    };
    let binary = total(&|_| true);
    assert!(values.iter().fold(0, |s, v| add(s, *v)) == mul(period, binary));
    let mut previous: Option<Vec<i128>> = None;
    let mut rows = Vec::new();
    for l in 0..=maximum_a {
        let projection = projected_density(&selected, h, l);
        assert!(projection.iter().fold(0, |s, v| add(s, *v)) == mul(pw(3, l), binary));
        if let Some(previous) = &previous {
            let third = usize::try_from(pw(3, l - 1)).expect("fits in usize");
            assert!((0..third).all(|r| mul(3, previous[r])
                == add(add(projection[r], projection[r + third]), projection[r + 2 * third])));
        }
        let modulus = usize::try_from(pw(3, l)).expect("fits in usize");
        let difference = values.iter().enumerate()
            .fold(0, |s, (r, v)| add(s, sub(*v, projection[r % modulus]).abs()));
        let tail_a = total(&|p| p.a > l);
        let tail_t = total(&|p| p.tau > l);
        assert!(difference <= mul(mul(2, period), tail_a) && mul(mul(2, period), tail_a) <= mul(mul(2, period), tail_t));
        counts.add("exact_ternary_projection_comparisons", 1);
        counts.add("ternary_residues_compared", u64::try_from(period).expect("fits in u64"));
        rows.push(ProjectionRow {
            projection_depth: l,
            l1_difference: rational(difference, mul(denominator, period)),
            twice_odd_count_tail_mass: rational(mul(2, tail_a), denominator),
        });
        previous = Some(projection);
    }
    Density {
        return_cutoff: h,
        full_ternary_period: period,
        density_mass: rational(binary, denominator),
        projections: rows,
    }
}

#[derive(Serialize)]
struct IntervalRow {
    clock_cutoff: i128,
    interval_start: i128,
    interval_length: i128,
    integer_mean: [Big; 2],
    #[serde(rename = "Haar_mean")]
    haar_mean: [Big; 2],
    absolute_error: [Big; 2],
    unweighted_error_bound: [Big; 2],
}

#[derive(Serialize)]
struct Intervals {
    selected_unweighted_intervals: Vec<IntervalRow>,
    scope: &'static str,
}

fn interval_checks(prefixes: &[Prefix], counts: &mut Counter) -> Intervals {
    let mut rows = Vec::new();
    for h in [6, 10, 14, 18_i128] {
        let selected: Vec<&Prefix> = prefixes.iter().filter(|p| p.tau <= h).collect();
        for power in [0, 1_i128] {
            let sum = |f: &dyn Fn(&Prefix) -> i128| {
                selected.iter().fold(0, |s, p| add(s, mul(f(p), mul(pw(p.d, power), pw(2, h - p.tau)))))
            };
            let mass = sum(&|_| 1);
            let column = sum(&|p| pw(3, p.a));
            for start in [0, 1, 97, 1_000_007, 1_000_000_000_019_i128] {
                for length in [1, 17, 257, 4096_i128] {
                    let mut values = vec![0_i128; usize::try_from(length).expect("fits in usize")];
                    let mut floor_area = 0;
                    for p in &selected {
                        let period = pw(3, p.a);
                        let coefficient = mul(mul(period, pw(p.d, power)), pw(2, h - p.tau));
                        floor_area = add(floor_area, mul(coefficient, floor_count(start, length, period, p.x % period)));
                        let first = (p.x - start).rem_euclid(period);
                        let mut j = first;
                        while j < length {
                            let slot = &mut values[usize::try_from(j).expect("fits in usize")];
                            *slot = add(*slot, coefficient);
                            j += period;
                        }
                    }
                    let area = values.iter().fold(0, |s, v| add(s, *v));
                    assert!(area == floor_area);
                    let error = sub(area, mul(length, mass)).abs();
                    assert!(error <= column
                        && column <= mul(mul(pw(2, h), pw(2, power)), pw(mul(2, pw(3, power)), h)));
                    counts.add("direct_truncated_density_interval_checks", 1);
                    counts.add("integer_density_values_summed", u64::try_from(length).expect("fits in u64"));
                    if power == 0 && start == 1_000_000_000_019 {
                        rows.push(IntervalRow {
                            clock_cutoff: h,
                            interval_start: start,
                            interval_length: length,
                            integer_mean: rational(area, mul(length, pw(2, h))),
                            haar_mean: rational(mass, pw(2, h)),
                            absolute_error: rational(error, mul(length, pw(2, h))),
                            unweighted_error_bound: rational(pw(2, h), length),
                        });
                    }
                }
            }
        }
    }
    println!("Exact ternary projections and finite integer sampling bounds passed.");
    Intervals {
        selected_unweighted_intervals: rows,
        scope: "Powers zero and one test finite weighted counting algebra only; no infinite first separation moment is claimed.",
    }
}

#[derive(Serialize)]
struct Logarithmic {
    logarithmic_power: [u32; 2],
    #[serde(rename = "Haar_moment_upper")]
    haar_moment_upper: u32,
    finite_interval_moment_upper: u32,
    finite_interval_condition: &'static str,
    scope: &'static str,
}

fn logarithmic_constant_checks(counts: &mut Counter) -> Logarithmic {
    let q = |n: i64, d: i64| Fraction::new(n, d);
    assert!(2 * 5_i64.pow(4) < 6_i64.pow(4));
    assert!(2 * 2_i64.pow(2) < 3_i64.pow(2));
    assert!(20_i64.pow(4) < 2 * 17_i64.pow(4));
    assert!(4 * 10_i64.pow(4) < 3 * 11_i64.pow(4));
    assert!(q(6, 5) + Fraction::from(7) * q(3, 2) * q(20, 3) == q(356, 5));
    assert!(q(356, 5) * q(11, 10) == q(3916, 50) && q(3916, 50) < Fraction::from(80));
    assert!(q(29, 9) > Fraction::from(3) && Fraction::from(80) + q(11, 10) < Fraction::from(82));
    counts.add("exact_logarithmic_constant_comparisons", 7);
    Logarithmic {
        logarithmic_power: [1, 4],
        haar_moment_upper: 80,
        finite_interval_moment_upper: 82,
        finite_interval_condition: "2^H*(H+1)<=M",
        scope: "Integer/rational comparisons checked; exponential, logarithm, and Jensen applications are written.",
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: f64,
    fresh_build: bool,
    native_computation_used: bool,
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

fn build_lean(root: &Path, out: &Path, directory: &Path) -> (String, Vec<Build>) {
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(root)
        .stderr(Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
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
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let roots = axiom_roots(&text);
            assert!(roots.len() == THEOREMS.len());
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnImageBounds.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            elapsed_seconds: elapsed,
            fresh_build: true,
            native_computation_used: false,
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
    cubic_periods: Vec<CubicRow>,
    first_return_prefixes: Vec<PrefixRow>,
    ternary_densities: Density,
    finite_integer_intervals: Intervals,
    logarithmic_constants: Logarithmic,
    counts: Counter,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 6],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).expect("fits in i64"), now.subsec_micros());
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
fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/return-image-bounds");
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = OrderedMap::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        authenticated.insert(prior, hashes.len());
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-return-image-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counter::new();
    let cubic_periods = cubic_checks(&mut counts);
    let (prefixes, first_return_prefixes) = first_returns(&mut counts);
    residue_checks(&mut counts);
    let ternary_densities = density_checks(&prefixes, &mut counts);
    let finite_integer_intervals = interval_checks(&prefixes, &mut counts);
    let logarithmic_constants = logarithmic_constant_checks(&mut counts);
    let replay = Replay {
        cubic_periods,
        first_return_prefixes,
        ternary_densities,
        finite_integer_intervals,
        logarithmic_constants,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/RETURN-IMAGE-BOUNDS.md", "docs/COUNT-RETURN-CLOCK.md",
        "docs/ANNULUS-HEIGHT-COUPLING.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/return-image-bounds/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root.join(f)));
    }
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: authenticated,
        kernel_scope: [
            "Cubic child and full-period masses; ordinary and tilted prefix-tree bounds and multiplier numerator cap.",
            "All-prefix endpoint and equal-count separation caps and exact endpoint image lift.",
            "Integer residue floor counter, its interval discrepancy, and full-period count.",
        ],
        written_scope: [
            "Joint first-return moment sum p_i D_i^beta (1+tau_i)^alpha is finite when beta>=0, alpha>0, and 3beta+2alpha<1.",
            "Separation-weighted image density K_beta lies in L(log L)^alpha under ternary Haar probability in that range.",
            "Quantitative Haar absolute continuity, clock truncation rate, and coarse-cylinder L1 approximation.",
            "Finite integer interval mean error <=2^beta*(2*3^beta)^H/M for truncated image coefficients.",
            "Logarithmic density moment transfers to finite integer intervals with the explicitly retained depth/length error.",
            "Unweighted logarithmic quarter-moment is <80 under Haar, and <82 on finite integer intervals when 2^H*(H+1)<=M.",
        ],
        finite_scope: counts,
        floating_scope: "None in this verification.",
        external_scope: "No new external theorem. Earlier written first-return clock and separation moments are reused.",
        not_proved: [
            "An L^p bound with p>1 or a bounded essential supremum for the full image density.",
            "Control of the full untruncated density on individual integer traces.",
            "A uniform comparison for actual weighted progression gradients or bounded actual energy.",
            "Escape exclusion, exclusion of additional cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: return-image moments and finite sampling inputs; weighted energy and Collatz remain open.");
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
    fn floor_counts_and_steps_match_python() {
        // Values computed with the Python functions of the same names.
        assert_eq!(floor_count(0, 3, 3, 1), 1);
        assert_eq!(floor_count(1, 4, 5, 0), 0);
        assert_eq!((step(7), step(8)), (11, 4));
        assert_eq!(direct(3, 5), (2, 1));
        assert_eq!(direct_word(3, 5).2, "100");
    }
}
