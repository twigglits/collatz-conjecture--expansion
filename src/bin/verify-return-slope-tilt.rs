//! Exact finite support for the written return-slope tilt argument: biased and fair finite walk
//! systems, fractional-power root intervals, direct first-return trees and tilted holding
//! cylinders, after authenticating four prior records, with fresh Lean builds of seven files.
//! Infinite statements stay written; capped paths keep their unresolved status. It reproduces
//! the output of the Python script `verify_return_slope_tilt.py`.

#[path = "../return_affine_budget.rs"]
mod return_affine_budget;
#[path = "../return_slope_tilt.rs"]
mod return_slope_tilt;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use return_affine_budget::{power_bounds, precision};
use return_slope_tilt::{SOURCES, solve_walk};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/return-slope-tilt";
const SELF_PATH: &str = "src/bin/verify-return-slope-tilt.rs";
const THEOREMS: [&str; 9] = [
    "biased_boundaries", "away_harmonic", "toward_harmonic",
    "biased_numerator_ratio", "fair_exit_clock", "fast_cost_identity",
    "fast_cost_budget", "root_gap_identity", "root_endpoint_switch",
];
const PRIOR: [&str; 4] = [
    "results/active-gap-potential/verification.json",
    "results/return-correction-moments/verification.json",
    "results/count-return-clock/verification.json",
    "results/return-occupation-density/verification.json",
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

/// `base**e` as a big integer.
fn pow(base: u64, e: u64) -> BigInt {
    num_traits::pow(BigInt::from(base), usize::try_from(e).unwrap())
}

/// `1 << e` as a big integer.
fn pow2(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).unwrap()
}

fn big(n: i128) -> BigInt {
    BigInt::from(n)
}

/// `3**e` on machine integers.
fn p3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `1 << e` on machine integers.
fn sh(e: i128) -> i128 {
    1i128.checked_shl(u32::try_from(e).unwrap()).expect("no overflow")
}

/// `step(n)` for positive `n`.
fn step(n: i128) -> i128 {
    if n & 1 == 1 { (3 * n + 1) / 2 } else { n / 2 }
}

/// `v2(n)` for `n > 0`.
fn v2(n: &BigInt) -> u64 {
    assert!(*n > BigInt::zero());
    n.trailing_zeros().unwrap()
}

/// `power(x, eta)`: the enclosure `(lo, hi)` of `x**eta` as fractions.
fn power(x: &Fraction, eta: &Fraction) -> (Fraction, Fraction) {
    let (lo, hi) = power_bounds(x.numerator(), x.denominator(), eta);
    (fr(lo, precision()), fr(hi, precision()))
}

fn finite_walks(counts: &mut Counter) {
    for k in 2usize..=64 {
        let ku = u64::try_from(k).unwrap();
        let away = solve_walk(k, &fr(3, 4), &fi(1), &fi(0), &vec![fi(0); k - 1]);
        let toward = solve_walk(k, &fr(1, 4), &fi(1), &fi(0), &vec![fi(0); k - 1]);
        let clock = solve_walk(k, &fr(1, 2), &fi(0), &fi(0), &vec![fi(1); k - 1]);
        let mut source = vec![fi(1)];
        source.extend(vec![fi(0); k - 2]);
        let green = solve_walk(k, &fr(1, 2), &fi(0), &fi(0), &source);
        for j in 0..=k {
            let ju = u64::try_from(j).unwrap();
            assert!(away[j] == fr(pow(3, ku - ju) - 1, pow(3, ku) - 1));
            assert!(toward[j] == fr(pow(3, ku) - pow(3, ju), pow(3, ku) - 1));
            assert!(toward[j] == fi(pow(3, ju)) * &away[j]);
            assert!(clock[j] == fi(j * (k - j)));
            if 0 < j && j < k {
                assert!(green[j] == fr(2 * (k - j), k));
                counts.add("finite_fair_green_values", 1);
            }
            counts.add("finite_biased_hitting_and_exit_values", 1);
        }
    }
    let mut cost = BigInt::zero();
    let mut partial = fi(0);
    for h in 0u64..=512 {
        assert!(fi(cost.clone()) == fi(pow(3, h)) * &partial);
        assert!(&cost * 2 + 6 * h + 13 == pow(3, h) * 13);
        assert!(fr(1, 6) + &partial / fi(6) <= fr(5, 4));
        assert!((pow(3, h) + &cost) * 2 <= pow(3, h) * 15);
        counts.add("exact_fast_geometric_budget_checks", 1);
        cost = &cost * 3 + 6 * h + 10;
        partial += fr(6 * (h + 1) + 4, pow(3, h + 1));
    }
}

#[derive(Serialize)]
struct RootRow {
    eta: String,
    z_interval: [String; 2],
    fast_root_interval: [String; 2],
    rational_slow_cap: String,
    rational_fast_cap: String,
    uniform_correction_budget: String,
}

fn etas() -> [Fraction; 4] {
    [fr(1, 2), fr(3, 4), fr(7, 8), fr(15, 16)]
}

fn fractional_roots(counts: &mut Counter) -> (Vec<(Fraction, Fraction, Fraction)>, Vec<RootRow>) {
    let (mut cases, mut rows) = (Vec::new(), Vec::new());
    for eta in etas() {
        let ahi = power(&fr(3, 2), &eta).1 / fi(2);
        let bhi = power(&fr(1, 2), &eta).1 / fi(2);
        let (dlo, dhi) = power(&fr(3, 4), &eta);
        let sqrtlo = power(&(fi(1) - &dhi), &fr(1, 2)).0;
        let sqrthi = power(&(fi(1) - &dlo), &fr(1, 2)).1;
        let (twolo, twohi) = power(&fi(2), &eta);
        let (zlo, zhi) = (&twolo * (fi(1) - &sqrthi), &twohi * (fi(1) - &sqrtlo));
        let (rlo, rhi) = power(&fr(1, 3), &eta);
        let (zflo, zfhi) = (&rlo * &zlo, &rhi * &zhi);
        assert!(fi(0) < zlo && zlo <= zhi && zhi < fi(1));
        assert!(fi(0) < zflo && zflo <= zfhi && zfhi < fi(1));
        let (qs, qf) = ((fi(1) + &zhi) / fi(2), (fi(1) + &zfhi) / fi(2));
        assert!(&ahi / &qs + &bhi * &qs <= fi(1));
        assert!(&bhi / &qf + &ahi * &qf <= fi(1));
        assert!(fi(1) - &ahi - &bhi >= (fi(1) - &eta) / fi(16));
        assert!(fi(1) - &zhi >= (fi(1) - &eta) / fi(16));
        assert!(fr(9, 2) / (fi(1) - &zhi) <= fi(72) / (fi(1) - &eta));
        rows.push(RootRow {
            eta: eta.to_string(),
            z_interval: [zlo.to_string(), zhi.to_string()],
            fast_root_interval: [zflo.to_string(), zfhi.to_string()],
            rational_slow_cap: qs.to_string(),
            rational_fast_cap: qf.to_string(),
            uniform_correction_budget: (fi(72) / (fi(1) - &eta)).to_string(),
        });
        cases.push((eta, qs, qf));
        counts.add("fractional_root_and_simple_pole_checks", 1);
    }
    (cases, rows)
}

#[derive(Serialize)]
struct Moment {
    eta: String,
    slow_moment_upper: String,
    fast_moment_upper: String,
}

#[derive(Serialize)]
struct TreeRow {
    separation: i128,
    clock_cap: i128,
    first_input_parity: usize,
    conditional_population: i128,
    returned: i128,
    unresolved: i128,
    fused: i128,
    partial_mean_slope: String,
    partial_mean_slow_correction: String,
    partial_mean_fast_correction: String,
    partial_mean_separation: String,
    selected_fractional_moments: Vec<Moment>,
}

/// `(sa, sn, fa, fn, t, k, returned)`.
type Outcome = (i128, i128, i128, i128, i128, i128, bool);

fn fresh_trees(cases: &[(Fraction, Fraction, Fraction)], counts: &mut Counter) -> Vec<TreeRow> {
    let mut rows = Vec::new();
    for d in [1i128, 3, 5, 9, 31, 63] {
        for h in [8i128, 12, 16] {
            let denominator = sh(h);
            let population = sh(h - 1);
            let mut cap: [HashMap<Outcome, i128>; 2] = [HashMap::new(), HashMap::new()];
            let (mut clock, mut separation, mut fused) = ([0i128; 2], [0i128; 2], [0i128; 2]);
            for residue in 0..denominator {
                let (x0, y0) = (denominator + residue, denominator + residue + d);
                let initial_parity = usize::try_from(x0 & 1).unwrap();
                let (mut x, mut y, mut a, mut b) = (x0, y0, 0i128, 0i128);
                let mut returned = false;
                let mut t = 0i128;
                for tt in 1..=h {
                    t = tt;
                    a += x & 1;
                    b += y & 1;
                    x = step(x);
                    y = step(y);
                    if a == b {
                        returned = true;
                        break;
                    }
                }
                let (nx, ny) = (sh(t) * x - p3(a) * x0, sh(t) * y - p3(b) * y0);
                assert!(nx >= 0 && ny >= 0);
                let ((sa, sn), (fa, fn_)) = if initial_parity == 1 { ((b, ny), (a, nx)) } else { ((a, nx), (b, ny)) };
                let k = fa - sa;
                assert!(k >= 0 && (k == 0) == returned);
                *cap[initial_parity].entry((sa, sn, fa, fn_, t, k, returned)).or_insert(0) += 1;
                clock[initial_parity] += t;
                if returned {
                    let dnext = (y - x).abs();
                    assert!(sn <= sh(t) * dnext + fn_ + p3(sa) * d);
                    separation[initial_parity] += dnext;
                    counts.add("returned_separation_comparisons", 1);
                    if dnext == 0 {
                        fused[initial_parity] += 1;
                        if initial_parity == 0 {
                            assert!(sn == fn_ + p3(sa) * d);
                            counts.add("even_source_fusion_correction_identities", 1);
                        }
                    }
                }
                counts.add("direct_fresh_return_paths", 1);
            }
            for first in 0..2usize {
                let outcomes = &cap[first];
                assert!(outcomes.values().sum::<i128>() == population);
                let (mut slopes, mut corrections) = ([BigInt::zero(), BigInt::zero()], [BigInt::zero(), BigInt::zero()]);
                let (mut resolved_slope, mut resolved_slow, mut resolved_fast) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
                let mut resolved = 0i128;
                for (&(sa, sn, fa, fn_, t, _k, returned), &multiplicity) in outcomes {
                    let weight = big(multiplicity * sh(h - t));
                    slopes[0] += &weight * p3(sa);
                    slopes[1] += &weight * p3(fa);
                    corrections[0] += &weight * sn;
                    corrections[1] += &weight * fn_;
                    if returned {
                        resolved += multiplicity;
                        resolved_slope += &weight * p3(sa);
                        resolved_slow += &weight * sn;
                        resolved_fast += &weight * fn_;
                    }
                }
                let (pop, den) = (big(population), big(denominator));
                assert!(&slopes[0] * 2 == &pop * &den);
                assert!(&slopes[1] * 2 == &pop * &den * 3);
                assert!(&corrections[0] * 4 == big(clock[first] - population) * &den);
                assert!(&corrections[1] * 4 == big(clock[first] + population) * &den);
                assert!(&resolved_slope * 2 <= &pop * &den);
                assert!(&resolved_fast * 4 <= &pop * &den * 5);
                counts.add("conditional_bounded_stop_identity_groups", 1);
                let mut moments = Vec::new();
                for (eta, qs, qf) in cases {
                    let mut partial_b = [fi(0), fi(0)];
                    let mut potential = [fi(0), fi(0)];
                    let mut partial_slope = fi(0);
                    for (&(sa, sn, fa, fn_, t, k, returned), &multiplicity) in outcomes {
                        let sl = power(&fr(pow(3, u64::try_from(sa).unwrap()), pow2(u64::try_from(t).unwrap())), eta).1;
                        let fl = power(&fr(pow(3, u64::try_from(fa).unwrap()), pow2(u64::try_from(t).unwrap())), eta).1;
                        let m = fi(big(multiplicity));
                        let k = i64::try_from(k).unwrap();
                        potential[0] += &m * &sl * qs.pow(k);
                        potential[1] += &m * &fl * qf.pow(k);
                        if returned {
                            partial_slope += &m * &sl;
                            partial_b[0] += &m * power(&fr(big(sn), pow2(u64::try_from(t).unwrap())), eta).1;
                            partial_b[1] += &m * power(&fr(big(fn_), pow2(u64::try_from(t).unwrap())), eta).1;
                        }
                    }
                    let p = fi(big(population));
                    assert!(potential[0] <= &p * power(&fr(1, 2), eta).0 * qs);
                    assert!(potential[1] <= &p * power(&fr(3, 2), eta).0 * qf);
                    assert!(partial_slope <= &p * power(&fr(1, 2), eta).0);
                    assert!(partial_b[0] <= fi(big(population * 72)) / (fi(1) - eta));
                    assert!(partial_b[1] <= &p * power(&fr(5, 4), eta).0);
                    counts.add("stopped_fractional_potential_pairs", 1);
                    counts.add("partial_return_fractional_moment_groups", 1);
                    if h == 16 && d == 1 {
                        moments.push(Moment {
                            eta: eta.to_string(),
                            slow_moment_upper: (&partial_b[0] / &p).to_string(),
                            fast_moment_upper: (&partial_b[1] / &p).to_string(),
                        });
                    }
                }
                let scale = &pop * &den;
                rows.push(TreeRow {
                    separation: d,
                    clock_cap: h,
                    first_input_parity: first,
                    conditional_population: population,
                    returned: resolved,
                    unresolved: population - resolved,
                    fused: fused[first],
                    partial_mean_slope: fr(resolved_slope, scale.clone()).to_string(),
                    partial_mean_slow_correction: fr(resolved_slow, scale.clone()).to_string(),
                    partial_mean_fast_correction: fr(resolved_fast, scale).to_string(),
                    partial_mean_separation: fr(big(separation[first]), big(population)).to_string(),
                    selected_fractional_moments: moments,
                });
            }
        }
        println!("Exact conditional first-return trees passed for separation {d}");
    }
    for d in [2i128, 4, 16, 32, 128, 1024] {
        let (mut slopes, mut corrections, mut distances) = (fi(0), fi(0), 0i128);
        for n in [2i128, 3] {
            let (px, py) = (n & 1, (n + d) & 1);
            assert!(px == py);
            slopes += fr(p3(px), 2);
            corrections += fr(px, 2);
            distances += (step(n + d) - step(n)).abs();
        }
        assert!(slopes / fi(2) == fi(1));
        assert!(corrections / fi(2) == fr(1, 4));
        assert!(fr(distances, 2) == fi(d));
        counts.add("even_separation_one_step_laws", 1);
    }
    rows
}

fn tilted_holds(counts: &mut Counter) {
    for k in [1i128, 2, 3, 4, 7, 8, 15, 16] {
        let v = v2(&(pow(3, u64::try_from(k).unwrap()) - 1));
        for c in [-9i128, -1, 0, 1, 2, 17] {
            for h in 1i128..=10 {
                let population = sh(h);
                let (mut weight, mut held_weight) = ([0i128; 2], [0i128; 2]);
                let mut held_count = 0i128;
                for residue in 0..population {
                    let x0 = 16 * population + residue;
                    let y0 = p3(k) * x0 + c;
                    let (mut x, mut y, mut a, mut b, mut held) = (x0, y0, 0i128, 0i128, true);
                    for _ in 0..h {
                        let (px, py) = (x & 1, y & 1);
                        held = held && px == py;
                        a += px;
                        b += py;
                        x = step(x);
                        y = step(y);
                    }
                    assert!(held == ((y0 - x0).rem_euclid(population) == 0));
                    weight[0] += p3(a);
                    weight[1] += p3(b);
                    if held {
                        held_count += 1;
                        held_weight[0] += p3(a);
                        held_weight[1] += p3(b);
                    }
                    counts.add("direct_tilted_holding_paths", 1);
                }
                assert!(held_count <= population.min(sh(i128::from(v))));
                assert!(weight == [4i128.pow(u32::try_from(h).unwrap()); 2]);
                let bound = 4i128.pow(u32::try_from(h).unwrap()).min(sh(i128::from(v)) * p3(h));
                assert!(held_weight.iter().all(|&w| w <= bound));
                counts.add("tilted_holding_tail_pairs", 1);
            }
        }
        println!("Exact tilted holding cylinders passed at gap {k}");
    }
}
struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-return-slope-")`.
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
    let path = env::temp_dir().join(format!("collatz-return-slope-{suffix}"));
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
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnSlopeTilt.{t}")).collect();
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
    fractional_power_precision: serde_json::Number,
    root_intervals: &'a [RootRow],
    first_return_trees: &'a [TreeRow],
    finite_scope: &'static str,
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
    written_scope: [&'static str; 6],
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: &'a Counter,
    external_analytic_dependencies: bool,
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
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    finite_walks(&mut counts);
    let (cases, root_rows) = fractional_roots(&mut counts);
    println!("Exact finite walk systems, correction budgets and root intervals passed.");
    let tree_rows = fresh_trees(&cases, &mut counts);
    tilted_holds(&mut counts);
    let replay = Replay {
        counts: &counts,
        fractional_power_precision: serde_json::Number::from(1u64 << 48),
        root_intervals: &root_rows,
        first_return_trees: &tree_rows,
        finite_scope: "Completed returns contribute partial moments; unresolved paths are retained in bounded-stop identities.",
        infinite_scope: "None. Infinite means follow from the written tilt and Green argument, never from these finite partial means.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_string()).collect();
    files.extend(
        [
            SELF_PATH, "src/return_affine_budget.rs", "docs/RETURN-SLOPE-TILT.md",
            PRIOR[0], PRIOR[1], PRIOR[2], PRIOR[3],
            "results/return-slope-tilt/replay.json",
        ]
        .map(String::from),
    );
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
            "Finite biased-walk boundary values and harmonic numerators.",
            "Fair exit-clock arithmetic and the geometric fast-correction budget.",
            "Polynomial root-gap and endpoint-switch identities.",
        ],
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        written_scope: [
            "Tilted holding times are almost surely finite; slope-weighted return mass equals the biased hitting probability.",
            "The fresh returned slope has mean 1/2 for odd separation, conditional on either first parity, and mean 1 for even separation.",
            "The initially odd endpoint correction has mean at most 5/4; the initially even correction and returned separation have infinite means for odd separation.",
            "Fresh correction eta moments are at most 72/(1-eta), for 1/2<=eta<1.",
            "Occupation coefficient/separation tails improve to O((log u)^2/u), with the improved weighted clock truncation.",
            "The even-source return density K*_beta is not Haar L1 for beta>=1; the existing below-one separation range is sharp for L1.",
        ],
        external_scope: "None. Local written conditional return, Green, valuation, and occupation estimates are reused.",
        not_proved: [
            "An optimal Haar Lp exponent for beta<1.",
            "Any infinite-mean statement by finite extrapolation.",
            "Actual-gradient criterion Q, exclusion of escape or additional cycles, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!(
        "{}",
        json_text(&Summary {
            status: "passed",
            kernel_roots: THEOREMS.len(),
            finite_counts: &counts,
            external_analytic_dependencies: false,
        })
        .trim_end_matches('\n')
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
    fn walks_at_the_smallest_system() {
        let away = solve_walk(2, &fr(3, 4), &fi(1), &fi(0), &[fi(0)]);
        assert_eq!(away[1], fr(pow(3, 1) - 1, pow(3, 2) - 1));
    }

    #[test]
    fn power_encloses_square_root() {
        let (lo, hi) = power(&fi(4), &fr(1, 2));
        assert!(lo == fi(2) && hi == fi(2));
    }

    #[test]
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }
}
