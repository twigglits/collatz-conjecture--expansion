//! Exact minimum-clock transport for finite ordinary Collatz samples, with the Lean builds of the
//! files behind it. It reproduces the output of the Python script `verify_clocked_minimum.py`.
//!
//! It replays complete trajectories of every start up to 8192, checks the first-odd-passage
//! records and the coupled minimum clocks, evaluates the finite probability inequalities and the
//! rational clock budgets exactly, and re-hashes the files named by two earlier records. The
//! natural-density and logarithmic-time conclusions remain written deductions.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-clocked-minimum.rs";
const OUT_DIR: &str = "results/clocked-minimum";
const SOURCE: &str = "lean/ClockedMinimum.lean";
const THEOREMS: [&str; 22] = [
    "minimum_exists", "minimum_by_exists", "minimum_by_mono",
    "finite_population_minimum_clock", "first_odd_below_record",
    "minimum_after_record", "record_minimum_at", "record_minimum_by",
    "record_minimum_suffix", "first_minimum_unique",
    "record_first_minimum", "record_first_minimum_suffix",
    "coupled_first_minimum_clocks", "coupled_record_minimum_by",
    "coupled_first_odd_below_minimum_by", "minimum_by_of_hit_one",
    "minimum_by_iff_hit_one", "target_before_or_after",
    "geometric_chernoff_comparison", "log_two_partial_sum_comparison",
    "clock_coefficient_comparison", "ordinary_clock_budget",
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
    fn add(&mut self, key: &str, n: u64) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 += n,
            None => self.0.push((key.to_owned(), n)),
        }
    }
}

/// An exact rational in lowest terms with a positive denominator, like `fractions.Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Frac(BigInt, BigInt);

fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a.abs()
}

impl Frac {
    fn new(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Frac {
        let (mut n, mut d) = (n.into(), d.into());
        assert!(!d.is_zero());
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        let g = gcd(n.clone(), d.clone());
        Frac(n / &g, d / g)
    }
    fn int(n: i64) -> Frac {
        Frac(BigInt::from(n), BigInt::one())
    }
    fn zero() -> Frac {
        Frac::int(0)
    }
    fn add(&self, o: &Frac) -> Frac {
        Frac::new(&self.0 * &o.1 + &o.0 * &self.1, &self.1 * &o.1)
    }
    fn sub(&self, o: &Frac) -> Frac {
        Frac::new(&self.0 * &o.1 - &o.0 * &self.1, &self.1 * &o.1)
    }
    fn mul(&self, o: &Frac) -> Frac {
        Frac::new(&self.0 * &o.0, &self.1 * &o.1)
    }
    fn div(&self, o: &Frac) -> Frac {
        Frac::new(&self.0 * &o.1, &self.1 * &o.0)
    }
    fn abs(&self) -> Frac {
        Frac(self.0.abs(), self.1.clone())
    }
    fn json(&self) -> [Big; 2] {
        [Big(self.0.clone()), Big(self.1.clone())]
    }
}

impl PartialOrd for Frac {
    fn partial_cmp(&self, o: &Frac) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Frac {
    fn cmp(&self, o: &Frac) -> Ordering {
        (&self.0 * &o.1).cmp(&(&o.0 * &self.1))
    }
}

/// An integer written as a JSON number of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = self.0.to_string().parse().expect("integer literal");
        number.serialize(serializer)
    }
}

fn frac_pow(base: &Frac, e: u32) -> Frac {
    Frac(base.0.pow(e), base.1.pow(e))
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

fn ordinary(n: u64) -> u64 {
    if n % 2 == 1 { n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") } else { n / 2 }
}

fn complete_path(n: u64) -> Vec<u64> {
    let (mut path, mut positions, mut x) = (Vec::new(), HashMap::new(), n);
    while !positions.contains_key(&x) {
        positions.insert(x, path.len());
        path.push(x);
        x = ordinary(x);
        assert!(path.len() < 100_000, "unresolved trajectory {n}");
    }
    let cycle: BTreeSet<u64> = path[positions[&x]..].iter().copied().collect();
    assert!(cycle == BTreeSet::from([1, 2, 4]), "{n} {x}");
    path
}

/// `|x - center| > bound` for rationals given as (numerator, denominator) with positive denominator.
fn far(x: usize, center: (i128, i128), bound: (i128, i128)) -> bool {
    let x = i128::try_from(x).expect("fits");
    let diff = (x * center.1 - center.0).abs();
    diff.checked_mul(bound.1).expect("no overflow") > bound.0.checked_mul(center.1).expect("no overflow")
}

type Mark = (Option<usize>, Option<u64>);

#[derive(Serialize)]
struct Floor {
    floor: u64,
    finite_landing_groups: usize,
    nonentry_sources: usize,
    ordinary_prefix_values_compared_with_landing: u64,
}

#[derive(Serialize)]
struct Landing {
    source: u64,
    floor: u64,
    ordinary_landing_time: u64,
    landing: u64,
    earlier_time: u64,
    earlier_value: u64,
}

#[derive(Serialize)]
struct Transfer {
    source_odd_interval: [u64; 2],
    reference_odd_interval: [u64; 2],
    floor: u64,
    total_variation: [Big; 2],
    clock_pairs_checked: u64,
    maximum_lhs_minus_rhs: [Big; 2],
}

#[derive(Serialize)]
struct Arithmetic {
    log_two_positive_partial_sum: [Big; 2],
    chernoff_factor: [Big; 2],
    scale_clock_coefficient_upper_bound: [Big; 2],
}

#[derive(Serialize)]
struct Clock {
    source_cutoff: u64,
    exact_maximum_minimum_time: usize,
    least_maximizing_source: u64,
}

#[derive(Serialize)]
struct Replay {
    scope: &'static str,
    counts: Ordered<u64>,
    floors: Vec<Floor>,
    even_below_floor_before_odd_landing_witness: Landing,
    probability_clock_transfers: Vec<Transfer>,
    exact_arithmetic: Arithmetic,
    finite_population_minimum_clocks: Vec<Clock>,
    minimum_scope: &'static str,
}

fn finite_checks() -> Replay {
    let mut totals = Ordered::default();
    let top: u64 = 8192;
    let paths: Vec<Vec<u64>> = (0..=top).map(|n| if n == 0 { Vec::new() } else { complete_path(n) }).collect();
    let all = 1..=usize::try_from(top).unwrap();
    let tau: Vec<usize> = paths
        .iter()
        .map(|p| p.iter().min().map_or(0, |m| p.iter().position(|x| x == m).unwrap()))
        .collect();
    assert!(all.clone().all(|n| paths[n].iter().min() == Some(&1)));
    totals.add("complete_known_cycle_sources", top);
    totals.add("distinct_path_entries_with_source_multiplicity", paths.iter().map(|p| p.len() as u64).sum());
    let floors = [0_u64, 1, 3, 7, 31, 127, 511, 2047];
    let mut passages: HashMap<u64, Vec<Mark>> = HashMap::new();
    let mut floor_rows = Vec::new();
    for h in floors {
        let mut marks: Vec<Mark> = vec![(None, None); paths.len()];
        let mut groups: HashMap<Option<u64>, Vec<usize>> = HashMap::new();
        let mut prefix_checks = 0_u64;
        for n in all.clone() {
            let path = &paths[n];
            let i = path.iter().position(|&x| x % 2 == 1 && x <= h);
            let b = i.map(|i| path[i]);
            marks[n] = (i, b);
            groups.entry(b).or_default().push(n);
            let (Some(i), Some(b)) = (i, b) else {
                assert!(h == 0);
                totals.add("nonentry_marks_checked", 1);
                continue;
            };
            let bi = usize::try_from(b).unwrap();
            assert!(path[..i].iter().all(|&x| x > b), "{h} {n} {i} {b}");
            assert!(paths[n].iter().min() == paths[bi].iter().min());
            assert!(tau[n] == i + tau[bi], "{h} {n} {i} {b}");
            assert!(tau[n] >= i);
            prefix_checks += u64::try_from(i).unwrap();
            totals.add("record_entry_and_minimum_clock_checks", 1);
            if n <= 1024 {
                let suffix: BTreeSet<u64> = paths[bi].iter().copied().collect();
                for (t, a) in path.iter().enumerate() {
                    assert!(t <= i || suffix.contains(a), "{h} {n} {a}");
                    totals.add("target_before_or_after_checks", 1);
                }
            }
        }
        for (b, sources) in &groups {
            if b.is_none() {
                continue;
            }
            let m = sources[0];
            let j = marks[m].0.unwrap();
            for &n in sources {
                let i = marks[n].0.unwrap();
                assert!(tau[n] <= i + tau[m]);
                assert!(tau[n] + j == tau[m] + i);
                totals.add("coupled_clock_checks_against_group_representative", 1);
            }
        }
        let none = groups.get(&None).map_or(0, Vec::len);
        floor_rows.push(Floor {
            floor: h,
            finite_landing_groups: groups.len() - usize::from(groups.contains_key(&None)),
            nonentry_sources: none,
            ordinary_prefix_values_compared_with_landing: prefix_checks,
        });
        passages.insert(h, marks);
    }
    assert!(passages[&31][85] == (Some(9), Some(1)));
    assert!(paths[85][5] == 16 && 16 <= 31);

    // Finite probability inequality for arbitrary populations, evaluated exactly.
    let mut probability_rows = Vec::new();
    for y in [128_u64, 256, 1024, 4096] {
        let z = y / 2;
        let source: Vec<usize> = (y + 1..2 * y).step_by(2).map(|n| usize::try_from(n).unwrap()).collect();
        let reference: Vec<usize> = (z + 1..2 * z).step_by(2).map(|n| usize::try_from(n).unwrap()).collect();
        let (ls, lr) = (i64::try_from(source.len()).unwrap(), i64::try_from(reference.len()).unwrap());
        for h in [0_u64, 1, 7, 31, 127] {
            let marks = &passages[&h];
            let (mut p, mut q): (HashMap<Option<u64>, i64>, HashMap<Option<u64>, i64>) = Default::default();
            for &n in &source {
                *p.entry(marks[n].1).or_default() += 1;
            }
            for &n in &reference {
                *q.entry(marks[n].1).or_default() += 1;
            }
            let keys: BTreeSet<Option<u64>> = p.keys().chain(q.keys()).copied().collect();
            let mut tv = Frac::zero();
            for b in &keys {
                let d = Frac::new(p.get(b).copied().unwrap_or(0), ls).sub(&Frac::new(q.get(b).copied().unwrap_or(0), lr));
                tv = tv.add(&d.abs());
            }
            let tv = tv.div(&Frac::int(2));
            let frac_of = |pop: &[usize], len: i64, f: &dyn Fn(usize) -> bool| {
                Frac::new(i64::try_from(pop.iter().filter(|&&n| f(n)).count()).unwrap(), len)
            };
            let late = |n: usize, t: usize| marks[n].1.is_some_and(|b| tau[usize::try_from(b).unwrap()] > t);
            let mut checked = 0_u64;
            let mut maximum_excess: Option<Frac> = None;
            for l in [0_usize, 1, 4, 16, 64, 128] {
                let slow = frac_of(&source, ls, &|n| marks[n].0.is_none_or(|i| i > l));
                for t in [0_usize, 8, 32, 128] {
                    let lhs = frac_of(&source, ls, &|n| tau[n] > l + t);
                    let rf = frac_of(&reference, lr, &|n| tau[n] > t);
                    let g_source = frac_of(&source, ls, &|n| late(n, t));
                    let g_reference = frac_of(&reference, lr, &|n| late(n, t));
                    assert!(lhs <= slow.add(&g_source));
                    assert!(g_source <= g_reference.add(&tv));
                    assert!(g_reference <= rf);
                    assert!(lhs <= rf.add(&slow).add(&tv));
                    let excess = lhs.sub(&rf).sub(&slow).sub(&tv);
                    maximum_excess = Some(match maximum_excess {
                        Some(m) if m >= excess => m,
                        _ => excess,
                    });
                    checked += 1;
                    totals.add("exact_probability_clock_transfer_checks", 1);
                }
            }
            probability_rows.push(Transfer {
                source_odd_interval: [y, 2 * y],
                reference_odd_interval: [z, 2 * z],
                floor: h,
                total_variation: tv.json(),
                clock_pairs_checked: checked,
                maximum_lhs_minus_rhs: maximum_excess.unwrap().json(),
            });

            // Centered comparisons use both passage clocks; centers and radii are rational.
            for (cs, cr) in [((17_i128, 3_i128), (5_i128, 2_i128)), ((48, 1), (32, 1))] {
                for radius in [(0_i128, 1_i128), (3, 2), (16, 1), (64, 1)] {
                    let bad_source = frac_of(&source, ls, &|n| marks[n].0.is_none_or(|i| far(i, cs, radius)));
                    let bad_reference = frac_of(&reference, lr, &|n| marks[n].0.is_none_or(|i| far(i, cr, radius)));
                    for threshold in [(0_i128, 1_i128), (13, 2), (40, 1), (128, 1)] {
                        let wide = (threshold.0 * radius.1 + 2 * radius.0 * threshold.1, threshold.1 * radius.1);
                        let lhs = frac_of(&source, ls, &|n| far(tau[n], cs, wide));
                        let rf = frac_of(&reference, lr, &|n| far(tau[n], cr, threshold));
                        assert!(lhs <= rf.add(&bad_source).add(&bad_reference).add(&tv));
                        totals.add("exact_centered_probability_clock_checks", 1);
                    }
                }
            }
        }
    }

    let alpha = Frac::new(1001, 1000);
    let mut partial_log = Frac::zero();
    for j in 0_i64..4 {
        partial_log = partial_log.add(&Frac::new(1, (2 * j + 1) * 3_i64.pow(u32::try_from(2 * j + 1).unwrap())));
    }
    let partial_log = Frac::int(2).mul(&partial_log);
    assert!(partial_log == Frac::new(53056, 76545) && partial_log > Frac::new(693, 1000));
    let chernoff = Frac::new(
        BigInt::from(101).pow(100) * BigInt::from(201).pow(201),
        BigInt::from(100).pow(100) * BigInt::from(202).pow(201),
    );
    assert!(chernoff > Frac::zero() && chernoff < Frac::int(1));
    let coefficient_bound = Frac::new(301, 693).div(&alpha.mul(&alpha.sub(&Frac::int(1))));
    assert!(coefficient_bound == Frac::new(301_000_000, 693 * 1001) && coefficient_bound < Frac::int(435));
    let mut partial_clock = Frac::zero();
    for j in 0_u32..129 {
        let expected = coefficient_bound.mul(&Frac::int(1).sub(&Frac::int(1).div(&frac_pow(&alpha, j))));
        assert!(partial_clock == expected && expected < Frac::int(435));
        totals.add("exact_scale_clock_sums", 1);
        partial_clock = partial_clock.add(&Frac::new(301, 693).mul(&Frac::int(1).div(&frac_pow(&alpha, j + 2))));
    }
    for n0 in 0_u64..=256 {
        for steps in [0, n0 / 2, n0] {
            let valuation = 201 * n0 / 100;
            assert!(100 * (steps + valuation) <= 301 * n0);
            totals.add("ordinary_clock_budget_checks", 1);
        }
    }

    let mut population_clocks = Vec::new();
    for n_max in [64_u64, 256, 1024, 4096, 8192] {
        let upto = 1..=usize::try_from(n_max).unwrap();
        let t = upto.clone().map(|n| tau[n]).max().unwrap();
        population_clocks.push(Clock {
            source_cutoff: n_max,
            exact_maximum_minimum_time: t,
            least_maximizing_source: u64::try_from(upto.clone().find(|&n| tau[n] == t).unwrap()).unwrap(),
        });
    }
    Replay {
        scope: "Exact finite ordinary Collatz trajectories and rational inequalities; no numerical certification of a density error or asymptotic time bound.",
        counts: totals,
        floors: floor_rows,
        even_below_floor_before_odd_landing_witness: Landing {
            source: 85, floor: 31, ordinary_landing_time: 9, landing: 1, earlier_time: 5, earlier_value: 16,
        },
        probability_clock_transfers: probability_rows,
        exact_arithmetic: Arithmetic {
            log_two_positive_partial_sum: partial_log.json(),
            chernoff_factor: chernoff.json(),
            scale_clock_coefficient_upper_bound: coefficient_bound.json(),
        },
        finite_population_minimum_clocks: population_clocks,
        minimum_scope: "All sampled paths end in the verified 1,4,2 cycle, so their global minimum and first attainment are determined exactly.",
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Value,
    returncode: u32,
    reused_verified_build: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
    native_computation_used: bool,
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
            alphabet[usize::try_from((state >> 33) % 37).unwrap()] as char
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-clocked-minimum-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean(cache: Option<&Path>) -> (String, Vec<Build>, Option<String>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let (mut cached, mut cache_hash) = (HashMap::new(), None);
    if let Some(cache) = cache {
        let manifest = cache.join("build-manifest.json");
        let data: Value = serde_json::from_str(&fs::read_to_string(&manifest).unwrap()).unwrap();
        assert!(data["lean_version"] == version.as_str());
        for r in data["builds"].as_array().unwrap() {
            cached.insert(r["source"].as_str().unwrap().to_owned(), r.clone());
        }
        cache_hash = Some(digest(&manifest));
    }
    let mut builds = Vec::new();
    let directory = temp_dir();
    let build = &directory.0;
    for source in ["CollatzContradiction.lean", SOURCE] {
        let started = Instant::now();
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = build.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let reused = cache.is_some() && source == "CollatzContradiction.lean";
        let command;
        if let (true, Some(cache)) = (reused, cache) {
            let old = &cached[source];
            let (old_obj, old_log) = (cache.join(format!("{stem}.olean")), cache.join(format!("{stem}.log")));
            assert!(old["source_sha256"] == digest(&root(source)).as_str(), "{source} source_sha256");
            assert!(old["olean_sha256"] == digest(&old_obj).as_str(), "{source} olean_sha256");
            assert!(old["log_sha256"] == digest(&old_log).as_str(), "{source} log_sha256");
            assert!(old["returncode"] == 0);
            fs::copy(&old_obj, &obj).unwrap();
            fs::write(&log, fs::read_to_string(&old_log).unwrap()).unwrap();
            command = old.get("command").cloned().unwrap_or(Value::Null);
        } else {
            let args = ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()];
            // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
            let result = Command::new("sh")
                .args(["-c", "exec \"$@\" 2>&1", "sh"])
                .args(&args)
                .current_dir(ROOT)
                .env("LEAN_PATH", build)
                .env("LEAN_NUM_THREADS", "1")
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&result.stdout).replace("\r\n", "\n");
            fs::write(&log, &text).unwrap();
            assert!(result.status.success(), "{text}");
            command = Value::from(args.to_vec());
        }
        let output = fs::read_to_string(&log).unwrap();
        for s in ["error:", "warning:", "sorryAx", "ofReduceBool"] {
            assert!(!output.contains(s), "{s} in {source}");
        }
        if source == SOURCE {
            let blocks = axiom_blocks(&output);
            assert!(blocks.len() == THEOREMS.len());
            let names: BTreeSet<&str> = blocks.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("ClockedMinimum.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (name, axioms) in &blocks {
                assert!(
                    axioms.split(',').map(str::trim).filter(|s| !s.is_empty())
                        .all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s)),
                    "{name}"
                );
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            reused_verified_build: reused,
            elapsed_seconds: (started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
            native_computation_used: false,
        });
        println!("Lean passed: {source} {}", if reused { "(validated cache)" } else { "(fresh)" });
    }
    (version, builds, cache_hash)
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
struct Dependencies {
    natural_passage_mixing: &'static str,
    early_valuation_law: &'static str,
    minimum_and_component_density_laws: &'static str,
    #[serde(rename = "external_PLD")]
    external_pld: &'static str,
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    map_scope: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems: usize,
    reused_build_manifest_sha256: Option<String>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 5],
    written_scope: [&'static str; 4],
    python_scope: Replay,
    dependencies: Dependencies,
    primary_source: &'static str,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_theorems: usize,
    finite_checks: Ordered<u64>,
    collatz_status: &'static str,
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let mut cache = None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.strip_prefix("--reuse-build-dir=") {
            Some(dir) => cache = Some(PathBuf::from(dir)),
            None if arg == "--reuse-build-dir" => cache = Some(PathBuf::from(args.next().expect("missing directory"))),
            None => panic!("unrecognised argument {arg}"),
        }
    }
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let prior = [
        "results/density-time-truncation/verification.json",
        "results/density-to-pointwise/written-review.json",
    ];
    let mut prior_counts = Ordered::default();
    for record in prior {
        let data: Value = serde_json::from_str(&fs::read_to_string(root(record)).unwrap()).unwrap();
        let hashes = data["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{record} {path}");
        }
        prior_counts.0.push((record.to_owned(), hashes.len()));
    }
    let (version, builds, cache_hash) = build_lean(cache.as_deref());
    let replay = finite_checks();
    fs::write(root(OUT_DIR).join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = [
        SOURCE, "CollatzContradiction.lean", SELF_PATH, "docs/CLOCKED-MINIMUM.md",
        "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/DENSITY-TO-POINTWISE.md",
        "docs/DENSITY-TIME-TRUNCATION.md", "results/predecessor-density-review/verification.json",
    ]
    .map(str::to_owned)
    .to_vec();
    files.extend(prior.map(str::to_owned));
    files.push(format!("{OUT_DIR}/replay.json"));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let result = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        map_scope: "Ordinary positive-integer Collatz.",
        lean_version: version,
        builds,
        kernel_theorems: THEOREMS.len(),
        reused_build_manifest_sha256: cache_hash,
        prior_hashes_validated: prior_counts,
        kernel_scope: [
            "Every orbit attains its global minimum at a finite time; this does not identify it with one.",
            "Every finite population has a finite common minimum-attainment clock.",
            "First odd passage is a strict record low, with exact suffix and coupled clock transfer, including the signed difference of first-minimum times.",
            "For a convergent source, MinimumBy is equivalent to hitting one within the same time.",
            "Exact rational comparisons for the Chernoff and logarithmic clock budgets.",
        ],
        written_scope: [
            "Conditional on written natural first-passage stabilization, the global-minimum time divided by log n tends in natural density to 3/log(4/3).",
            "Every fixed finite eventual-target profile is captured by c log n outside density zero for each c greater than 3/log(4/3); every fixed target has zero density of earlier hits for smaller c.",
            "The uniform eventual-hit truncation defect at c log X tends to the largest component density below that coefficient, and to the largest divergent-component density above it; the equality case is not determined.",
            "A separate coarse one-sided argument gives the explicit 435 log n bound using kernel-checked integer comparisons.",
        ],
        python_scope: replay,
        dependencies: Dependencies {
            natural_passage_mixing: "Local written Proposition 4.1; not kernel checked or independently strengthened here.",
            early_valuation_law: "Tao arXiv:1909.03562v7 Proposition 1.9 and Lemma 2.2, with the local uniform-residue argument; primary source rechecked this turn.",
            minimum_and_component_density_laws: "Earlier written deductions from the passage estimates.",
            external_pld: "Only for positivity of each fixed eligible target and for zero divergent density implying no divergent component; previous source replay reused.",
        },
        primary_source: "https://arxiv.org/html/1909.03562v7",
        not_proved: [
            "That the global orbit minimum equals one for every positive start.",
            "That the logarithmic-clock uniform defect or divergent-component density is zero.",
            "Exclusion of nontrivial cycles or the full Collatz conjecture.",
            "Kernel formalization or an effective numerical error rate for the analytic density conclusions.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(root(OUT_DIR).join("verification.json"), pretty(&result) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: result.status,
            kernel_theorems: THEOREMS.len(),
            finite_checks: result.python_scope.counts.clone(),
            collatz_status: "unresolved",
        })
    );
}
