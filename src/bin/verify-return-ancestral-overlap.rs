//! Exact finite support for the written comparable-source overlap bound: rational replays of the
//! clock, group-square and restart-tail arithmetic, zero-gap and fresh second-moment paths, and the
//! exact source-path and disjoint-source energy split of the overlap trees, after authenticating
//! three prior records and with fresh Lean builds of nine files. Infinite probability and
//! logarithmic arguments stay written; unfinished paths are kept. It reproduces the output of the
//! Python script `verify_return_ancestral_overlap.py`.

#[path = "../return_affine_budget.rs"]
mod return_affine_budget;
#[path = "../return_slope_occupation.rs"]
mod return_slope_occupation;
#[path = "../return_slope_tilt.rs"]
mod return_slope_tilt;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::Zero;
use return_affine_budget::{power_bounds, precision};
use return_slope_occupation::{log_precision, log2_bounds, step};
use return_slope_tilt::solve_walk;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/return-ancestral-overlap";
const SELF_PATH: &str = "src/bin/verify-return-ancestral-overlap.rs";
const OVERLAP_LEAN: &str = "lean/ReturnAncestralOverlap.lean";
/// `OCCUPATION_SOURCES` of `verify_return_slope_occupation.py` (private copy: the shared module
/// has only the tilt list) followed by this script's own file.
const SOURCES: [&str; 9] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    "lean/ReturnCorrectionMoments.lean",
    "lean/ReturnSlopeTilt.lean",
    "lean/ReturnSlopeOccupation.lean",
    OVERLAP_LEAN,
];
const THEOREMS: [&str; 12] = [
    "clock_potential_curvature", "geometric_second_identity", "holding_second_cap",
    "second_cost_identity", "second_clock_series_identity", "second_clock_constants",
    "zero_log_square_cap", "group_square_constants", "square_drift_budget",
    "mixed_occupation_constants", "log_count_decay", "comparable_energy_constants",
];
const PRIOR: [&str; 3] = [
    "results/return-slope-occupation/verification.json",
    "results/return-occupation-density/verification.json",
    "results/return-correction-moments/verification.json",
];

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn big(n: i128) -> BigInt {
    BigInt::from(n)
}

fn lp() -> BigInt {
    log_precision()
}

/// `3**e` on machine integers.
fn p3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `2**e` on machine integers.
fn sh(e: i128) -> i128 {
    1i128.checked_shl(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `step(n)` on machine integers; all values in the enumerations are small and positive.
fn step_i(n: i128) -> i128 {
    i128::try_from(step(&BigInt::from(n))).expect("fits")
}

/// `log2_bounds(n)` for a machine integer.
fn lb(n: i128) -> (BigInt, BigInt) {
    log2_bounds(&big(n))
}

fn clock_potential(k: i128) -> i128 {
    6 * k * k + 20 * k
}

fn second_cost(k: i128) -> i128 {
    72 * k.pow(3) + 468 * k * k + 616 * k + 236
}

/// `math.comb(n, k)` for small arguments.
fn comb(n: u32, k: u32) -> BigInt {
    let mut c = BigInt::from(1);
    for i in 0..k {
        c = c * BigInt::from(n - i) / BigInt::from(i + 1);
    }
    c
}

fn arithmetic_and_walks(counts: &mut Counter) {
    let (mut geometric, mut second) = (BigInt::zero(), BigInt::zero());
    for h in 0u32..257 {
        let hh = i128::from(h);
        let (p3h, p4h) = (BigInt::from(3).pow(h), BigInt::from(4).pow(h));
        assert!(&geometric + 4 * big(2 * hh + 7) * &p3h == 28 * &p4h);
        assert!(&second + big(144 * hh.pow(3) + 1584 * hh * hh + 5336 * hh + 6316) == 6316 * &p3h);
        counts.add("exact_geometric_second_moment_identity_pairs", 1);
        geometric = 4 * &geometric + 4 * big(2 * hh + 1) * &p3h;
        second = 3 * &second + 4 * big(second_cost(hh + 1));
    }
    for k_cap in 2i128..65 {
        let kk = usize::try_from(k_cap).unwrap();
        let mean_costs: Vec<Fraction> = (1..k_cap).map(|k| fi(big(6 * k + 4))).collect();
        let square_costs: Vec<Fraction> = (1..k_cap).map(|k| fi(big(second_cost(k)))).collect();
        let mean = solve_walk(kk, &fr(1, 4), &fi(0), &fi(0), &mean_costs);
        let square = solve_walk(kk, &fr(1, 4), &fi(0), &fi(0), &square_costs);
        assert!(mean[1] <= fi(26) && square[1] <= fi(6316));
        assert!(fi(1) + fi(2) * &mean[1] + &square[1] <= fi(6369));
        for k in 1..k_cap {
            let ku = usize::try_from(k).unwrap();
            assert!(
                4 * clock_potential(k)
                    == 3 * clock_potential(k - 1) + clock_potential(k + 1) + 4 * (6 * k + 4)
            );
            assert!(mean[ku] <= fi(big(clock_potential(k))));
            assert!(
                second_cost(k)
                    == 36 * k * k + 48 * k + 28 + 2 * (6 * k + 4) * clock_potential(k + 1)
            );
            counts.add("finite_inward_clock_potential_checks", 1);
        }
        counts.add("finite_killed_clock_second_moment_budgets", 1);
    }
    let (mut q, mut ell, mut square) = (fi(1), fi(1), fi(1));
    let (mut sq, mut sl, mut sm) = (fi(0), fi(0), fi(0));
    for _ in 0..129 {
        assert!(&sq + fi(2) * &q == fi(2));
        assert!(fi(4) * &sl + fi(10) * &ell == fi(10) + fi(81) * &sq);
        assert!(fi(14) * &sm + fi(50) * &square == fi(50) + fi(984) * &sl + fi(57321) * &sq);
        assert!(sl <= fi(43) && sm <= fr(78502, 7) && fr(78502, 7) < fi(11215));
        assert!((fi(11) * &sm + &sl) / fi(10) + fi(42) < fi(12383));
        counts.add("finite_group_square_drift_budgets", 1);
        sq = &sq + &q;
        sl = &sl + &ell;
        sm = &sm + &square;
        let nq = &q / fi(2);
        let nell = fr(3, 5) * &ell + fr(81, 10) * &q;
        let nsquare = fr(18, 25) * &square + fr(492, 25) * &ell + fr(57321, 50) * &q;
        q = nq;
        ell = nell;
        square = nsquare;
    }
    assert!(2 * BigInt::from(399).pow(400) < BigInt::from(400).pow(400));
    let big4 = BigInt::from(400u32).pow(4);
    let ds: [BigInt; 8] = [
        big(1),
        big(2),
        big(31),
        big4.clone(),
        &big4 + 1,
        BigInt::from(1) << 35usize,
        BigInt::from(1) << 64usize,
        BigInt::from(1) << 128usize,
    ];
    for d in &ds {
        let (lo, hi) = log2_bounds(&(d + 1));
        let n0 = (100 * &hi + lp() - 1) / lp();
        let fourth_hi = Fraction::new(power_bounds(d, &big(1), &fr(1, 4)).1, precision());
        let n0_i = i64::try_from(&n0).expect("n0 fits");
        let tail_hi = fourth_hi * fr(399, 400).pow(n0_i);
        assert!(tail_hi <= fi(1));
        assert!(fi(n0) + &tail_hi <= fi(100) * fr(lo, lp()) + fi(2));
        counts.add("exact_logarithmic_restart_tail_checks", 1);
    }
}

fn zero_gap_moments(counts: &mut Counter) {
    for v in 0u32..11 {
        for odd in [1i128, 3, 5, 17] {
            let vi = i128::from(v);
            let d = odd * sh(vi);
            let population = sh(vi);
            let mut final_counts = vec![0u64; usize::try_from(v).unwrap() + 1];
            let mut returned_log_hi = BigInt::zero();
            for r in 0..population {
                let (mut x, mut y, mut a) = (population + r, population + r + d, 0i128);
                let mut path_logs = BigInt::zero();
                for _ in 0..v {
                    let p = x & 1;
                    assert!(p == y & 1);
                    a += p;
                    x = step_i(x);
                    y = step_i(y);
                    path_logs += lb(y - x + 1).1;
                }
                final_counts[usize::try_from(a).unwrap()] += 1;
                returned_log_hi += BigInt::from(p3(a)) * path_logs;
                counts.add("direct_zero_gap_second_moment_paths", 1);
            }
            for a in 0..=v {
                assert!(BigInt::from(final_counts[usize::try_from(a).unwrap()]) == comb(v, a));
            }
            let mass = BigInt::from(4).pow(v);
            let ell_lo = lb(d + 1).0;
            let mut final_square_hi = BigInt::zero();
            for a in 0..=v {
                let hi = lb(odd * p3(i128::from(a)) + 1).1;
                final_square_hi += comb(v, a) * BigInt::from(p3(i128::from(a))) * &hi * &hi;
            }
            assert!(25 * &final_square_hi <= (36 * &ell_lo * &ell_lo + 12 * &ell_lo * lp()) * &mass);
            assert!(
                10 * &returned_log_hi * lp() <= (11 * &ell_lo * &ell_lo + &ell_lo * lp()) * &mass
            );
            counts.add("zero_gap_square_and_total_log_cost_bounds", 1);
        }
    }
}

#[derive(Serialize)]
struct FreshRow {
    #[serde(rename = "D")]
    d: i64,
    #[serde(rename = "H")]
    h: i64,
    first_parity: i64,
    unresolved: i64,
    partial_slope_times_clock_square: String,
}

fn fresh_second_clocks(counts: &mut Counter) -> Vec<FreshRow> {
    let mut rows = Vec::new();
    for d in [1i128, 3, 9, 31] {
        for h in [8i128, 12] {
            let population = sh(h);
            let mut moments = [0i128, 0];
            let mut unresolved = [0i64, 0];
            for r in 0..population {
                let (mut x, mut y, mut a, mut b) = (population + r, population + r + d, 0i128, 0i128);
                let mut returned = false;
                let mut t = 1i128;
                while t <= h {
                    a += x & 1;
                    b += y & 1;
                    x = step_i(x);
                    y = step_i(y);
                    if a == b {
                        returned = true;
                        break;
                    }
                    t += 1;
                }
                let parity = usize::try_from(r & 1).unwrap();
                if returned {
                    moments[parity] += t * t * p3(a) * sh(h - t);
                } else {
                    unresolved[parity] += 1;
                }
                counts.add("direct_fresh_second_clock_paths", 1);
            }
            let scale = population * population / 2;
            for first in 0..2usize {
                assert!(2 * moments[first] <= 6369 * scale);
                counts.add("partial_slope_clock_square_bounds", 1);
                rows.push(FreshRow {
                    d: i64::try_from(d).unwrap(),
                    h: i64::try_from(h).unwrap(),
                    first_parity: i64::try_from(first).unwrap(),
                    unresolved: unresolved[first],
                    partial_slope_times_clock_square: fr(big(moments[first]), big(scale)).to_string(),
                });
            }
        }
    }
    rows
}

#[derive(Serialize)]
struct OverlapRow {
    #[serde(rename = "H")]
    h: i64,
    population: i64,
    unmerged_at_cap: i64,
    columns: usize,
    slope_log_cost_interval: [String; 2],
    diagonal_energy: String,
    nested_source_cross_energy: String,
    disjoint_source_cross_energy: String,
    full_squared_norm: String,
}

/// A column of the binary tree: `(a, x % 3**a, D, t - last_t)`.
type Column = (i128, i128, i128, i128);

fn overlap_trees(counts: &mut Counter) -> Vec<OverlapRow> {
    let mut rows = Vec::new();
    for h in [8i128, 12, 16] {
        let population = sh(h);
        let scale = population * population;
        let mut columns: HashMap<(i128, i128), Column> = HashMap::new();
        let mut groups: Vec<HashMap<(i128, i128, i128), i128>> = vec![HashMap::new()];
        let mut log_mass = [BigInt::zero(), BigInt::zero()];
        let mut even_logs = [BigInt::zero(), BigInt::zero()];
        let mut direct_nested = 0i128;
        let mut unmerged = 0i64;
        for r in 0..population {
            let (mut x, mut y, mut a, mut b, mut group) = (population + r, population + r + 1, 0i128, 0i128, 0usize);
            let (mut last_d, mut last_t) = (1i128, 0i128);
            *groups[0].entry((0, 0, 1)).or_insert(0) += 1;
            let mut history: Vec<(i128, i128, i128)> = Vec::new();
            let mut fused = false;
            for t in 1..=h {
                a += x & 1;
                b += y & 1;
                x = step_i(x);
                y = step_i(y);
                if a != b {
                    continue;
                }
                let d = (y - x).abs();
                if d == 0 {
                    fused = true;
                    break;
                }
                let w = p3(a) * sh(h - t);
                let (ll, lh) = lb(d + 1);
                log_mass[0] += big(w) * &ll;
                log_mass[1] += big(w) * &lh;
                if r % 2 == 0 {
                    even_logs[0] += big(w) * &ll;
                    even_logs[1] += big(w) * &lh;
                    let key = (t, r % sh(t));
                    let data = (a, x % p3(a), d, t - last_t);
                    match columns.get(&key) {
                        Some(old) => assert!(*old == data),
                        None => {
                            columns.insert(key, data);
                        }
                    }
                    for &(ai, xi, wi) in &history {
                        assert!(ai <= a);
                        if x % p3(ai) == xi {
                            direct_nested += wi;
                            counts.add("actual_source_path_image_intersections", 1);
                        }
                    }
                    history.push((a, x % p3(a), w));
                }
                if last_d & 1 == 1 {
                    group += 1;
                    if groups.len() <= group {
                        groups.push(HashMap::new());
                    }
                    *groups[group].entry((t, a, d)).or_insert(0) += 1;
                }
                last_d = d;
                last_t = t;
                counts.add("direct_nonfused_logarithmic_return_costs", 1);
            }
            unmerged += i64::from(!fused);
            counts.add("direct_all_return_paths", 1);
        }
        let lps = lp();
        let scale_b = big(scale);
        assert!(log_mass[1] <= 12383 * &scale_b * &lps);
        let mut q: Vec<BigInt> = Vec::new();
        let mut ell: Vec<(BigInt, BigInt)> = Vec::new();
        let mut square: Vec<(BigInt, BigInt)> = Vec::new();
        for group in &groups {
            let (mut qm, mut llm, mut lhm, mut ml, mut mh) =
                (BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero());
            for (&(t, a, d), &multiplicity) in group {
                let w = big(multiplicity * p3(a) * sh(h - t));
                let (lo, hi) = lb(d + 1);
                qm += &w;
                llm += &w * &lo;
                lhm += &w * &hi;
                ml += &w * &lo * &lo;
                mh += &w * &hi * &hi;
            }
            q.push(qm);
            ell.push((llm, lhm));
            square.push((ml, mh));
        }
        let lps2 = &lps * &lps;
        for j in 0..q.len() - 1 {
            assert!(
                50 * &square[j + 1].1
                    <= 36 * &square[j].0 + 984 * &ell[j].0 * &lps + 57321 * &q[j] * &lps2
            );
            counts.add("capped_actual_group_square_drift_checks", 1);
        }
        assert!(q.iter().sum::<BigInt>() <= 2 * &scale_b);
        assert!(ell.iter().map(|e| e.1.clone()).sum::<BigInt>() <= 43 * &scale_b * &lps);
        assert!(square.iter().map(|e| e.1.clone()).sum::<BigInt>() <= 11215 * &scale_b * &lps2);
        let (mut diagonal, mut nested) = (0i128, 0i128);
        let mut heights: HashMap<(i128, i128), i128> = HashMap::new();
        let mut column_logs = [BigInt::zero(), BigInt::zero()];
        for (&(t, r), &(a, x, d, _age)) in &columns {
            let dd = p3(a) * sh(2 * h - 2 * t);
            diagonal += dd;
            *heights.entry((a, x)).or_insert(0) += p3(a) * sh(h - t);
            let (lo, hi) = lb(d + 1);
            column_logs[0] += big(dd) * &lo;
            column_logs[1] += big(dd) * &hi;
            for s in 1..t {
                let parent = (s, r % sh(s));
                let Some(&(ai, xi, _, _)) = columns.get(&parent) else { continue };
                assert!(ai <= a);
                counts.add("actual_binary_ancestor_pairs", 1);
                if x % p3(ai) == xi {
                    nested += p3(ai) * sh(2 * h - s - t);
                    counts.add("compatible_binary_ancestor_pairs", 1);
                }
            }
        }
        assert!(nested == direct_nested);
        assert!(column_logs == even_logs);
        let mut energy = 0i128;
        for (&(a, x), &height) in &heights {
            let ancestors: i128 =
                (0..a).map(|b0| heights.get(&(b0, x % p3(b0))).copied().unwrap_or(0)).sum();
            assert!(height % p3(a) == 0);
            energy += (height / p3(a)) * (height + 2 * ancestors);
        }
        let disjoint = energy - diagonal - 2 * nested;
        assert!(disjoint >= 0);
        if h <= 12 {
            let (mut pair_nested, mut pair_disjoint) = (0i128, 0i128);
            let mut items: Vec<((i128, i128), Column)> = columns.iter().map(|(k, v)| (*k, *v)).collect();
            items.sort();
            for j in 0..items.len() {
                let ((t, r), (a, x, _, _)) = items[j];
                for &((s, u), (b0, y, _, _)) in &items[..j] {
                    assert!(s <= t);
                    let depth = a.min(b0);
                    if (x - y) % p3(depth) != 0 {
                        continue;
                    }
                    let contribution = p3(depth) * sh(2 * h - s - t);
                    if s < t && r % sh(s) == u {
                        pair_nested += contribution;
                    } else {
                        pair_disjoint += contribution;
                    }
                    counts.add("independent_positive_column_pair_products", 1);
                }
            }
            assert!(pair_nested == nested);
            assert!(2 * pair_disjoint == disjoint);
            counts.add("independent_full_pair_energy_decompositions", 1);
        }
        assert!(diagonal <= 44 * scale);
        assert!(column_logs[1] <= 12383 * &scale_b * &lps);
        counts.add("exact_source_path_and_prefix_overlap_identifications", 1);
        let denominator = &scale_b * &lps;
        rows.push(OverlapRow {
            h: i64::try_from(h).unwrap(),
            population: i64::try_from(population).unwrap(),
            unmerged_at_cap: unmerged,
            columns: columns.len(),
            slope_log_cost_interval: [
                fr(log_mass[0].clone(), denominator.clone()).to_string(),
                fr(log_mass[1].clone(), denominator.clone()).to_string(),
            ],
            diagonal_energy: fr(big(diagonal), scale_b.clone()).to_string(),
            nested_source_cross_energy: fr(big(2 * nested), scale_b.clone()).to_string(),
            disjoint_source_cross_energy: fr(big(disjoint), scale_b.clone()).to_string(),
            full_squared_norm: fr(big(energy), scale_b.clone()).to_string(),
        });
        println!("Exact source-path and disjoint-source energy split passed through clock {h}");
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-ancestral-overlap-")`.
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
    let path = env::temp_dir().join(format!("collatz-ancestral-overlap-{suffix}"));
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
    elapsed_seconds: PyFloat,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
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
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_roots(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnAncestralOverlap.{t}")).collect();
            assert!(roots.len() == THEOREMS.len());
            assert!(names == expected.iter().map(String::as_str).collect());
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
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
    counts: &'a Counter,
    logarithm_precision: serde_json::Number,
    logarithm_method: &'static str,
    fresh_clock_square_checks: &'a [FreshRow],
    overlap_trees: &'a [OverlapRow],
    infinite_scope: &'static str,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 3],
    finite_scope: Counter,
    floating_scope: &'static str,
    written_scope: [&'static str; 5],
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: &'a Counter,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap();
        assert!(record["status"] == "passed", "{name}");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    arithmetic_and_walks(&mut counts);
    zero_gap_moments(&mut counts);
    let fresh = fresh_second_clocks(&mut counts);
    let overlaps = overlap_trees(&mut counts);
    let replay = Replay {
        counts: &counts,
        logarithm_precision: serde_json::Number::from(1u64 << 40),
        logarithm_method: "Authenticated positive atanh series and rational remainder from the preceding verifier.",
        fresh_clock_square_checks: &fresh,
        overlap_trees: &overlaps,
        infinite_scope: "None. The infinite clock moments, logarithmic occupation, restart bound and comparable-source energy are written.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(
        ["src/return_slope_occupation.rs", "src/return_slope_tilt.rs", "src/return_affine_budget.rs",
         "docs/RETURN-ANCESTRAL-OVERLAP.md"]
            .map(String::from),
    );
    files.extend(PRIOR.map(String::from));
    files.push("results/return-ancestral-overlap/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        kernel_scope: [
            "Conditional-clock potential, geometric second-moment and cubic cost arithmetic.",
            "Squared logarithmic drift, finite telescoping and constants 6369, 11215 and 12383.",
            "Integer geometric decay comparison and the comparable-energy constant.",
        ],
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        written_scope: [
            "The return-conditioned tilted fresh clock has second moment at most 6369.",
            "The cumulative-slope-weighted sum of log2(D+1) over all adjacent-pair count returns is at most 12383.",
            "Original-law mean fusion count from any fresh D is at most C_star+100 log2(D+1)+2.",
            "Diagonal plus all cross terms from nested binary source prefixes are at most 88*C_star+2476820.",
            "The remaining squared-norm term consists exactly of overlaps between disjoint binary source cylinders.",
        ],
        external_scope: "None. Earlier local written conditional clock, slope-tilt and cycle-count arguments are reused.",
        not_proved: [
            "Finiteness or divergence of the disjoint-source cross sum, or full Haar L2 of K*_0.",
            "Necessity of L2 for Collatz, or sufficiency of that norm bound by itself.",
            "A uniform actual forward-gradient estimate, integer sampling at infinite cutoff, Q, escape or additional-cycle exclusion, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("{}", json_text(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: &counts }).trim_end_matches('\n'));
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
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }

    #[test]
    fn small_helpers_agree_with_python() {
        assert_eq!(comb(10, 3), big(120));
        assert_eq!(comb(0, 0), big(1));
        assert_eq!(second_cost(1), 1392);
        assert_eq!(SOURCES.len(), THEOREMS.len() - 3);
    }
}
