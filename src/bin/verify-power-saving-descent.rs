//! Finite counting checks behind the power-saving descent note: a fresh Lean build and axiom audit
//! of `lean/PowerSavingDescent.lean`, then exact integer and rational replays of bounded distortion,
//! the first-passage multiplicity and transfer bounds, the one-stage block lemma and the chain of
//! stages, valuation words and numerators, fixed-total fibres and collision counts, marks and
//! images, the second-moment transfer against every target set, stage bounds for finite-horizon
//! minima and the parity block after the binary horizon against every block set. Floating point is
//! used only for observed passage multiplicities and an illustration of the final bounds. No
//! assertion here proves the Collatz conjecture.
//!
//! Reproduces the output of the Python script `verify_power_saving_descent.py`, which it replaces.

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_float::{PyFloat, quotient, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/power-saving-descent";
const SOURCE: &str = "lean/PowerSavingDescent.lean";
const SELF_PATH: &str = "src/bin/verify-power-saving-descent.rs";
const ROOTS: [&str; 14] = [
    "T_even", "T_odd", "half_le_T", "affine_lower", "distortion_upper", "one_power_of_three",
    "collision_congruence", "mark_image_bound", "scale_bound", "two_mul_le", "cross_bound",
    "cauchy_schwarz_list", "transfer_square", "transfer_bound",
];
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

// Floating point: `log2`, `ln` and `powf` are the C library's functions, as are Python's `log2`,
// `log` and `**` on floats. That Rust and Python give the same bits is a property of this machine
// (see the test `c_library_functions_match_python` in `src/python_float.rs`). Every float is
// written through `PyFloat`.

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn sha(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn bi(n: u64) -> BigInt {
    BigInt::from(n)
}

/// `base ** exponent` for integers.
fn pw(base: u64, exponent: u64) -> BigInt {
    BigInt::from(base).pow(u32::try_from(exponent).expect("small exponent"))
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

/// `math.comb(n, k)`, exactly.
fn comb(n: u64, k: u64) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut result = BigInt::one();
    for i in 1..=k {
        result = result * (n - k + i) / i;
    }
    result
}

/// `math.isqrt` of a non-negative integer.
fn isqrt(n: &BigInt) -> BigInt {
    BigInt::from(n.magnitude().sqrt())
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

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    axioms: OrderedMap<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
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

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("power-saving-descent-");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(tmp.0.join("PowerSavingDescent.olean"))
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let body: String = ROOTS.iter().map(|name| format!("#print axioms PowerSavingDescent.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import PowerSavingDescent\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env_clear()
            .env("LEAN_PATH", &tmp.0)
            .env("PATH", "/usr/bin:/bin")
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms: OrderedMap<Vec<String>> = OrderedMap::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        axioms.insert(short, used);
    }
    let names: BTreeSet<&str> = axioms.keys().collect();
    assert!(names == ROOTS.iter().copied().collect::<BTreeSet<_>>());
    assert!(axioms.values().all(|used| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: ROOTS.len(),
        axioms,
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

#[derive(Serialize)]
struct Cited {
    syracuse_energy_roots: Vec<&'static str>,
    profinite_roots: Vec<&'static str>,
}

fn read_json(path: &str) -> serde_json::Value {
    serde_json::from_str(&text(fs::read(root(path)).unwrap())).unwrap()
}

fn assert_allowed(axioms: &serde_json::Value) {
    for a in axioms.as_array().expect("a list of axioms") {
        assert!(ALLOWED.contains(&a.as_str().unwrap()));
    }
}

/// Authenticate the two earlier records whose kernel roots the note cites.
fn parents() -> Cited {
    let energy = read_json("results/syracuse-energy/verification.json");
    assert!(energy["status"] == "passed");
    assert!(energy["sha256"]["lean/SyracuseEnergy.lean"].as_str().unwrap() == sha(&root("lean/SyracuseEnergy.lean")));
    let cited_energy = ["fixed_total_injective", "ranked_square_bound", "append_outer"];
    for name in cited_energy {
        assert_allowed(&energy["kernel"]["axioms"][name]);
    }
    let profinite = read_json("results/profinite-ergodicity/verification.json");
    assert!(profinite["status"] == "passed");
    assert!(
        profinite["lean"]["source_sha256"].as_str().unwrap() == sha(&root("lean/ProfiniteErgodicity.lean"))
    );
    let cited_profinite = ["iter_class", "iter_bound", "iter_horizon"];
    for name in cited_profinite {
        assert_allowed(&profinite["lean"]["axioms_by_root"][name]);
    }
    Cited { syracuse_energy_roots: cited_energy.to_vec(), profinite_roots: cited_profinite.to_vec() }
}

/// The shortcut map T(x) = x/2 or (3x+1)/2.
fn t(x: u128) -> u128 {
    if x & 1 == 0 { x >> 1 } else { x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") >> 1 }
}

fn p2(e: u64) -> u128 {
    1u128.checked_shl(u32::try_from(e).expect("small exponent")).filter(|v| *v != 0).expect("no overflow")
}

/// All compositions of `total` into `n` positive parts, in lexicographic order.
fn compositions(total: u64, n: u64) -> Vec<Vec<u64>> {
    if n == 1 {
        return if total >= 1 { vec![vec![total]] } else { Vec::new() };
    }
    let mut all = Vec::new();
    for a in 1..(total + 2).saturating_sub(n) {
        for rest in compositions(total - a, n - 1) {
            all.push([vec![a], rest].concat());
        }
    }
    all
}

/// G(w) = sum_m 3^(n-m) 2^(a_1+...+a_(m-1)); the first valuation is word[0].
fn numerator(word: &[u64]) -> BigInt {
    let n = u64::try_from(word.len()).unwrap();
    let (mut partial, mut value) = (0u64, BigInt::zero());
    for m in 1..=n {
        value += pw(3, n - m) * pw(2, partial);
        partial += word[usize::try_from(m - 1).unwrap()];
    }
    value
}

#[derive(Serialize)]
struct Diagonal {
    n: u64,
    partial_diagonal_energy: String,
    bound: String,
}

#[derive(Serialize)]
struct Words {
    max_total: u64,
    words: u64,
    fixed_total_groups: usize,
    nonempty_fibres: usize,
    append_recursions: u64,
    largest_collision_to_bound_ratio: String,
    diagonal_energy_partial_sums: Vec<Diagonal>,
}

type Table = HashMap<(u64, u64), BigInt>;

/// Fixed-total injectivity, the rank bound and the collision bound.
fn word_checks(max_total: u64) -> (Table, Table, Words) {
    let (mut collisions, mut numerator_sums): (Table, Table) = (HashMap::new(), HashMap::new());
    let (mut words, mut fibres, mut recursion) = (0u64, 0usize, 0u64);
    let mut worst = Fraction::zero();
    for total in 1..=max_total {
        for n in 1..=total {
            let modulus = pw(3, n);
            let mut by_residue: HashMap<BigInt, Vec<BigInt>> = HashMap::new();
            let (mut count, mut total_g) = (0u64, BigInt::zero());
            for word in compositions(total, n) {
                let g = numerator(&word);
                // append recursion: G(w a) = 3 G(w) + 2^|w|, independent of the last letter
                let last = *word.last().unwrap();
                let expected =
                    if n > 1 { 3 * numerator(&word[..word.len() - 1]) + pw(2, total - last) } else { BigInt::one() };
                assert!(g == expected);
                recursion += 1;
                assert!((&g % 2u8).is_one());
                by_residue.entry(&g % &modulus).or_default().push(g.clone());
                count += 1;
                total_g += g;
            }
            assert!(bi(count) == comb(total - 1, n - 1));
            let (mut pairs, mut ranked) = (BigInt::zero(), BigInt::zero());
            for values in by_residue.values_mut() {
                values.sort();
                assert!(values.windows(2).all(|w| w[0] < w[1])); // injective
                assert!(values.iter().enumerate().all(|(j, v)| v / &modulus >= bi(u64::try_from(j).unwrap()))); // ranks
                let m = bi(u64::try_from(values.len()).unwrap());
                let bound: BigInt = values.iter().map(|v| 1 + 2 * (v / &modulus)).sum();
                assert!(&m * &m <= bound);
                pairs += &m * &m;
                ranked += bound;
            }
            assert!(pairs <= ranked);
            assert!(Fraction::from_int(ranked) <= Fraction::from_int(bi(count)) + fr(2 * total_g.clone(), modulus.clone()));
            let limit = (2 * n + 3) * pw(4, total);
            assert!(pw(3, n + 1) * &pairs <= limit);
            worst = worst.max(fr(pw(3, n + 1) * &pairs, limit));
            collisions.insert((n, total), pairs);
            numerator_sums.insert((n, total), total_g);
            words += count;
            fibres += by_residue.len();
        }
    }
    let mut diagonal = Vec::new();
    for n in 1..=max_total {
        let partial: Fraction =
            (n..=max_total).map(|total| fr(pw(3, n) * &collisions[&(n, total)], pw(4, total))).sum();
        let bound = Fraction::one() + fr(2 * n, 3);
        assert!(partial <= bound);
        diagonal.push(Diagonal { n, partial_diagonal_energy: partial.to_string(), bound: bound.to_string() });
    }
    diagonal.truncate(12);
    let report = Words {
        max_total,
        words,
        fixed_total_groups: collisions.len(),
        nonempty_fibres: fibres,
        append_recursions: recursion,
        largest_collision_to_bound_ratio: worst.to_string(),
        diagonal_energy_partial_sums: diagonal,
    };
    (collisions, numerator_sums, report)
}

/// Coefficients of sum_w G(w) u^|w| from the closed generating function.
fn numerator_series(n: u64, max_total: u64) -> Vec<BigInt> {
    let size = usize::try_from(max_total).unwrap() + 1;
    // coefficients of (weight*u / (1 - weight*u))^k
    let geometric_power = |k: u64, weight: u64| -> Vec<BigInt> {
        if k == 0 {
            let mut v = vec![BigInt::zero(); size];
            v[0] = BigInt::one();
            return v;
        }
        (0..=max_total).map(|j| if j < k { BigInt::zero() } else { pw(weight, j) * comb(j - 1, k - 1) }).collect()
    };
    let mut out = vec![BigInt::zero(); size];
    for m in 1..=n {
        let (left, right) = (geometric_power(m - 1, 2), geometric_power(n - m + 1, 1));
        let scale = pw(3, n - m);
        for (i, a) in left.iter().enumerate() {
            if !a.is_zero() {
                for j in 0..size - i {
                    if !right[j].is_zero() {
                        out[i + j] += &scale * a * &right[j];
                    }
                }
            }
        }
    }
    out
}

#[derive(Serialize)]
struct MomentRow {
    n: u64,
    series_total: u64,
    limit: String,
    gap_below_limit_float: PyFloat,
}

#[derive(Serialize)]
struct Moments {
    enumerated_coefficients_compared: u64,
    tilted_first_moment_rows: Vec<MomentRow>,
}

fn moment_checks(numerator_sums: &Table, max_total: u64, max_n: u64, series_total: u64) -> Moments {
    let mut compared = 0u64;
    for n in 1..=max_total {
        let series = numerator_series(n, max_total);
        for total in n..=max_total {
            assert!(series[usize::try_from(total).unwrap()] == numerator_sums[&(n, total)]);
            compared += 1;
        }
    }
    let mut rows = Vec::new();
    for n in 1..=max_n {
        let series = numerator_series(n, series_total);
        let partial: Fraction = series.iter().enumerate().map(|(total, c)| fr(c.clone(), pw(4, u64::try_from(total).unwrap()))).sum();
        let gap = fr(bi(n), 3) - partial;
        assert!(gap.is_positive() && gap < fr(1, pw(10, 30)));
        rows.push(MomentRow { n, series_total, limit: fr(bi(n), 3).to_string(), gap_below_limit_float: PyFloat(gap.to_f64()) });
    }
    Moments { enumerated_coefficients_compared: compared, tilted_first_moment_rows: rows }
}

fn trajectory(x: u128, steps: u64) -> Vec<u128> {
    let mut out = vec![x];
    for _ in 0..steps {
        out.push(t(*out.last().unwrap()));
    }
    out
}

/// The positions below `s` where the orbit is odd.
fn odd_positions(orbit: &[u128], s: u64) -> Vec<u64> {
    (0..s).filter(|&i| orbit[usize::try_from(i).unwrap()] & 1 == 1).collect()
}

#[derive(Serialize)]
struct MarkRow {
    s: u64,
    marks: usize,
}

#[derive(Serialize)]
struct Marks {
    max_height: u64,
    height_start_pairs: u64,
    marks_with_n_positive: u64,
    extremal_target_set_checks: u64,
    largest_image_collision_to_bound_ratio: String,
    rows: Vec<MarkRow>,
}

type Mark = (u64, u64);

/// Marks and images of all odd integers below 2^s, against every target set.
fn mark_checks(collisions: &Table, max_height: u64) -> Marks {
    let (mut starts, mut marks, mut set_checks) = (0u64, 0u64, 0u64);
    let mut worst = Fraction::zero();
    let mut rows = Vec::new();
    for s in 1..=max_height {
        let mut by_mark: HashMap<Mark, HashMap<u128, u64>> = HashMap::new();
        let mut words_of_mark: HashMap<Mark, HashSet<Vec<u64>>> = HashMap::new();
        for x in (1..(1u128 << s)).step_by(2) {
            let orbit = trajectory(x, s);
            let odd_times = odd_positions(&orbit, s);
            let (last, n) = (*odd_times.last().unwrap(), u64::try_from(odd_times.len()).unwrap() - 1);
            let word: Vec<u64> = odd_times.windows(2).map(|w| w[1] - w[0]).collect();
            let (z, d) = (orbit[usize::try_from(last).unwrap()], s - last);
            let image = orbit[usize::try_from(s).unwrap()];
            assert!(z & 1 == 1 && word.iter().sum::<u64>() == last);
            assert!(
                pw(2, last) * BigInt::from(z)
                    == pw(3, n) * BigInt::from(x) + if n > 0 { numerator(&word) } else { BigInt::zero() }
            );
            let v: BigInt = 3 * BigInt::from(z) + 1;
            assert!((&v % pw(2, d)).is_zero() && v / pw(2, d) == BigInt::from(image));
            assert!(BigInt::from(image) < pw(3, n + 1) && BigInt::from(z) < pw(3, n) * pw(2, d));
            *by_mark.entry((n, last)).or_default().entry(z).or_insert(0) += 1;
            words_of_mark.entry((n, last)).or_default().insert(word);
            starts += 1;
        }
        let total_of = |mult: &HashMap<u128, u64>| mult.values().sum::<u64>();
        // distinct starts of one mark have distinct words; the laws (5.2)
        assert!(by_mark.iter().all(|(mark, mult)| u64::try_from(words_of_mark[mark].len()).unwrap() == total_of(mult)));
        for count in 0..s {
            let sum: u64 = by_mark.iter().filter(|((n, _), _)| *n == count).map(|(_, m)| total_of(m)).sum();
            assert!(bi(sum) == comb(s - 1, count));
        }
        for j in 1..=s {
            let sum: u64 = by_mark.iter().filter(|((_, last), _)| s - last >= j).map(|(_, m)| total_of(m)).sum();
            assert!(bi(sum) == pw(2, s - j));
        }
        // exactly one start has no odd position after time zero; it is its own image
        assert!(by_mark.get(&(0, 0)).map_or(0, total_of) == 1);
        for (&(n, last), mult) in &by_mark {
            if n == 0 {
                continue;
            }
            assert!(bi(total_of(mult)) == comb(last - 1, n - 1));
            let image_pairs: u64 = mult.values().map(|c| c * c).sum();
            assert!(bi(image_pairs) <= collisions[&(n, last)]);
            let limit = (2 * n + 3) * pw(4, last);
            assert!(pw(3, n + 1) * image_pairs <= limit);
            worst = worst.max(fr(pw(3, n + 1) * image_pairs, limit.clone()));
            // The K most popular images are the worst target set of size K.
            let mut counts: Vec<u64> = mult.values().copied().collect();
            counts.sort_by(|a, b| b.cmp(a));
            let mut hits = 0u64;
            for (size, c) in (1u64..).zip(counts) {
                hits += c;
                assert!(pw(3, n + 1) * hits * hits <= &limit * size);
                set_checks += 1;
            }
            marks += 1;
        }
        rows.push(MarkRow { s, marks: by_mark.len() });
    }
    Marks {
        max_height,
        height_start_pairs: starts,
        marks_with_n_positive: marks,
        extremal_target_set_checks: set_checks,
        largest_image_collision_to_bound_ratio: worst.to_string(),
        rows,
    }
}

/// Least e with 3^n <= 2^e, that is ceil(n log_2 3), by integer comparison (a negative n gives 0,
/// as Python's `3 ** n` is then below 1).
fn scale_exponent(n: i64) -> u64 {
    if n < 0 {
        return 0;
    }
    let (target, mut power, mut e) = (pw(3, u64::try_from(n).unwrap()), BigInt::one(), 0u64);
    while power < target {
        power <<= 1u32;
        e += 1;
    }
    e
}

fn count(n: usize) -> u64 {
    u64::try_from(n).unwrap()
}

fn to_u64(n: &BigInt) -> u64 {
    u64::try_from(n).expect("fits in 64 bits")
}

/// A rational lower bound for the square root of a nonnegative rational.
fn sqrt_lower(q: &Fraction) -> Fraction {
    let scale = pw(10, 30);
    fr(isqrt(&(q.numerator() * &scale * &scale / q.denominator())), scale)
}

#[derive(Serialize)]
struct Stages {
    max_height: u64,
    horizons: Vec<u64>,
    zeta: String,
    orbit_minimum_comparisons: u64,
    per_mark_stage_bounds: u64,
    per_mark_bounds_with_proper_target: u64,
    summed_stage_inequalities: u64,
}

/// Exact stage inequalities for finite-horizon minima M_K(x) = min_{j<=K} T^j x.
fn stage_checks(max_height: u64, horizons: &[u64], zeta: &Fraction) -> Stages {
    let limit = p2(1 + scale_exponent(i64::try_from(max_height).unwrap() - 1));
    let mut needed: BTreeSet<u64> = horizons.iter().copied().collect();
    for &k in horizons {
        needed.extend((2..=max_height).map(|s| k + s));
    }
    let needed: Vec<u64> = needed.into_iter().collect();
    let position: HashMap<u64, usize> = needed.iter().enumerate().map(|(i, &k)| (k, i)).collect();
    let half = usize::try_from(limit / 2).expect("fits");
    // table[K][(z - 1) / 2] = M_K(z) for odd z below the limit
    let mut table: Vec<Vec<u128>> = vec![vec![0; half]; needed.len()];
    for (slot, z) in (1..limit).step_by(2).enumerate() {
        let (mut y, mut low, mut index) = (z, z, 0usize);
        for step in 0..=*needed.last().unwrap() {
            if step == needed[index] {
                table[index][slot] = low;
                index += 1;
            }
            y = t(y);
            low = low.min(y);
        }
    }
    let at = |k: u64, z: u128| table[position[&k]][usize::try_from(z / 2).unwrap()];
    let (mut per_mark, mut full, mut dynamic, mut proper) = (0u64, 0u64, 0u64, 0u64);
    for s in 2..=max_height {
        let mut marks: BTreeMap<Mark, Vec<(u128, u128)>> = BTreeMap::new();
        for x in (1..(1u128 << s)).step_by(2) {
            let orbit = trajectory(x, s);
            let odd_times = odd_positions(&orbit, s);
            let last = *odd_times.last().unwrap();
            marks
                .entry((u64::try_from(odd_times.len()).unwrap() - 1, last))
                .or_default()
                .push((x, orbit[usize::try_from(last).unwrap()]));
        }
        let h = to_u64(&((fr(1, 2) + zeta) * Fraction::from_int(bi(s))).floor());
        let big_d = to_u64(&(zeta * Fraction::from_int(bi(s))).ceil());
        for &k in horizons {
            for members in marks.values() {
                for &(x, z) in members {
                    assert!(at(k + s, x) <= at(k, z)); // M_{K+s}(x) <= M_K(T^t x)
                    dynamic += 1;
                }
            }
            let ys: BTreeSet<u128> =
                [0, 1, p2(s / 2), p2(s - 2), p2(s), 3u128.checked_pow(u32::try_from(s / 2).unwrap()).expect("no overflow")].into_iter().collect();
            for y in ys {
                // below[j] counts the odd z < 2j with M_K(z) > y
                let mut below: Vec<u64> = vec![0];
                for slot in 0..half {
                    below.push(below[slot] + u64::from(table[position[&k]][slot] > y));
                }
                let (mut survivors_all, mut bad_good) = (0u64, 0u64);
                let (mut rhs_all, mut rhs_good) = (fr(1, pw(2, s - 1)), Fraction::zero());
                for (&(n, last), members) in &marks {
                    let d = s - last;
                    survivors_all += count(members.iter().filter(|(x, _)| at(k + s, *x) > y).count());
                    if n == 0 {
                        bad_good += count(members.len());
                        continue;
                    }
                    let hits = count(members.iter().filter(|(_, z)| at(k, *z) > y).count());
                    let target = below[usize::try_from(pw(3, n) * pw(2, d) / 2u8).expect("in range")];
                    let limit_term = (2 * n + 3) * pw(4, last);
                    assert!(pw(3, n + 1) * hits * hits <= &limit_term * target);
                    let sigma = d + scale_exponent(i64::try_from(n).unwrap());
                    let scale_count = below[usize::try_from(pw(2, sigma - 1)).expect("in range")];
                    assert!(target <= scale_count);
                    // (hits / 2^(s-1))^2 <= (1 + 2n/3) * 4 * 2^-d * p_K(sigma; y)
                    assert!(
                        3 * pw(2, d) * pw(2, sigma - 1) * hits * hits
                            <= (3 + 2 * n) * 4 * pw(4, s - 1) * scale_count
                    );
                    per_mark += 1;
                    proper += u64::from(0 < hits && bi(scale_count) < pw(2, sigma - 1));
                    let term = sqrt_lower(&fr(
                        (3 + 2 * n) * 4 * scale_count,
                        3 * pw(2, d) * pw(2, sigma - 1),
                    ));
                    rhs_all += &term;
                    if n <= h && d <= big_d {
                        rhs_good += &term;
                    } else {
                        bad_good += count(members.len());
                    }
                }
                // every mark with n >= 1 kept, then the good marks of the note
                assert!(fr(survivors_all, pw(2, s - 1)) <= rhs_all);
                assert!(fr(survivors_all, pw(2, s - 1)) <= fr(bad_good, pw(2, s - 1)) + rhs_good);
                full += 2;
            }
        }
    }
    Stages {
        max_height,
        horizons: horizons.to_vec(),
        zeta: zeta.to_string(),
        orbit_minimum_comparisons: dynamic,
        per_mark_stage_bounds: per_mark,
        per_mark_bounds_with_proper_target: proper,
        summed_stage_inequalities: full,
    }
}

/// First time below h, the number of odd steps before it, and the location.
fn passage(x: u128, h: u128) -> (u64, u64, u128) {
    let (mut y, mut u, mut k) = (x, 0u64, 0u64);
    while y >= h {
        k += u64::from(y & 1 == 1);
        y = t(y);
        u += 1;
    }
    (u, k, y)
}

fn minimum(y: u128, steps: u64) -> u128 {
    let (mut y, mut low) = (y, y);
    for _ in 0..steps {
        y = t(y);
        low = low.min(y);
    }
    low
}

#[derive(Serialize)]
struct Passages {
    max_height: u64,
    start_threshold_pairs: u64,
    passage_classes: u64,
    transfer_targets: u64,
    target_horizon_pairs: u64,
    largest_count_to_transfer_bound_ratio: String,
}

/// Lemmas 2.1 to 2.3 for every start of every dyadic block.
fn passage_checks(max_height: u64) -> Passages {
    let (mut starts, mut groups_checked, mut targets, mut horizons) = (0u64, 0u64, 0u64, 0u64);
    let mut tightest = Fraction::zero();
    for s in 6..=max_height {
        for mu in 3..s {
            let h = p2(mu);
            let hb = BigInt::from(h);
            let mut groups: HashMap<(u64, u64, u128), u64> = HashMap::new();
            for x in p2(s - 1)..p2(s) {
                let (u, k, y) = passage(x, h);
                assert!(u >= 1 && h <= 2 * y && 2 * y < 2 * h); // (2.1)
                assert!(pw(3, k) * BigInt::from(x) <= pw(2, u) * BigInt::from(y)); // affine_lower
                assert!(
                    (&hb * 3u8).pow(u32::try_from(k).unwrap()) * pw(2, u) * BigInt::from(y)
                        <= (&hb * 3u8 + 1u8).pow(u32::try_from(k).unwrap()) * pw(3, k) * BigInt::from(x)
                ); // (2.2)
                *groups.entry((u, k, y)).or_insert(0) += 1;
                starts += 1;
            }
            let mut exponents: HashMap<(u64, u128), HashSet<u64>> = HashMap::new();
            let mut per_target: HashMap<u128, BTreeMap<u64, u64>> = HashMap::new();
            for (&(u, k, y), &members) in &groups {
                let top = fr(pw(2, u) * BigInt::from(y), pw(3, k));
                let low = &top * fr(&hb * 3u8, &hb * 3u8 + 1u8).pow(i64::try_from(k).unwrap());
                let spread = top.floor() - low.ceil() + 1;
                assert!(bi(members) <= spread);
                assert!(
                    Fraction::from_int(spread)
                        <= Fraction::one() + &top * Fraction::from_int(bi(k)) / Fraction::from_int(&hb * 3u8)
                );
                groups_checked += 1;
                if u <= u64::try_from(h).unwrap() {
                    // Lemma 2.3 allows passage times up to N <= h
                    exponents.entry((u, y)).or_default().insert(k);
                    *per_target.entry(y).or_default().entry(u).or_insert(0) += members;
                }
            }
            assert!(exponents.values().all(|v| v.len() == 1)); // one k per (u, y)
            // (2.3) for a single target and every 2 <= N <= h: the count changes only at a
            // passage time, and the bound increases with N, so those times are the binding cases.
            for times in per_target.values() {
                let mut count = 0u64;
                for (&u, &members) in times {
                    count += members;
                    let horizon = u.max(2);
                    let bound = Fraction::from_int(bi(horizon))
                        * (Fraction::one() + Fraction::from_int(bi(horizon)) * fr(pw(2, s - mu), 2));
                    assert!(Fraction::from_int(bi(count)) <= bound);
                    tightest = tightest.max(Fraction::from_int(bi(count)) / bound);
                    horizons += 1;
                }
                targets += 1;
            }
        }
    }
    Passages {
        max_height,
        start_threshold_pairs: starts,
        passage_classes: groups_checked,
        transfer_targets: targets,
        target_horizon_pairs: horizons,
        largest_count_to_transfer_bound_ratio: tightest.to_string(),
    }
}

#[derive(Serialize)]
struct ChainRow {
    zeta: String,
    scales: Vec<u64>,
    horizon: u64,
    survivors: u64,
    exceptional_sizes: Vec<usize>,
    transfer_sizes: Vec<u64>,
}

#[derive(Serialize)]
struct Blocks {
    max_height: u64,
    zetas: Vec<String>,
    stage_heights: u64,
    stage_heights_with_descent: u64,
    chains: u64,
    chains_with_two_or_more_stages: u64,
    surviving_starts_located: u64,
    transfer_size_bounds: u64,
    transfer_size_bounds_below_block_size: u64,
    rows: Vec<ChainRow>,
}

/// Lemma 3.1, and the inclusion and sizes used in Proposition 4.1.
fn block_checks(max_height: u64, zetas: &[Fraction]) -> Blocks {
    let (mut stage_heights, mut stages_with_descent, mut chains, mut long_chains) = (0u64, 0u64, 0u64, 0u64);
    let (mut chain_starts, mut transfer_bounds, mut transfer_bounds_below_block) = (0u64, 0u64, 0u64);
    let mut rows = Vec::new();
    for zeta in zetas {
        let mut following = vec![0u64; usize::try_from(max_height).unwrap() + 1];
        for sigma in 2..=max_height {
            let length = sigma - 1;
            let kstar = to_u64(&((fr(1, 2) + zeta) * Fraction::from_int(bi(length))).floor());
            let after = scale_exponent(i64::try_from(kstar).unwrap()) + 2;
            following[usize::try_from(sigma).unwrap()] = after;
            let mut bad = 0u64;
            for y in p2(sigma - 1)..p2(sigma) {
                let (mut z, mut k) = (y, 0u64);
                for _ in 0..length {
                    k += u64::from(z & 1 == 1);
                    z = t(z);
                }
                if k <= kstar {
                    assert!(minimum(y, length) < p2(after));
                } else {
                    bad += 1;
                }
            }
            assert!(bi(bad) == (kstar + 1..=length).map(|j| comb(length, j)).sum::<BigInt>());
            stage_heights += 1;
            stages_with_descent += u64::from(after < sigma); // otherwise the lemma is empty
        }
        let next = |scale: u64| following[usize::try_from(scale).unwrap()];
        for s in 8..=max_height {
            let mut scales = vec![s];
            while 2 <= next(*scales.last().unwrap()) && next(*scales.last().unwrap()) < *scales.last().unwrap() {
                scales.push(next(*scales.last().unwrap()));
            }
            let stages = scales.len() - 1;
            if stages < 1 {
                continue;
            }
            let prefix = |j: usize| scales[..j].iter().map(|v| v - 1).sum::<u64>();
            let horizon = prefix(stages);
            let allowed: Vec<u64> = (0..stages).map(prefix).collect();
            let exceptional: Vec<HashSet<u128>> = (0..stages)
                .map(|j| {
                    (p2(scales[j] - 1)..p2(scales[j]))
                        .filter(|&y| minimum(y, scales[j] - 1) >= p2(scales[j + 1]))
                        .collect()
                })
                .collect();
            let mut sizes = vec![0u64; stages];
            let mut survivors = 0u64;
            for x in p2(s - 1)..p2(s) {
                let (mut y, mut low, mut j) = (x, x, 1usize);
                // first passages below 2^scales[j], if by the horizon
                let mut found: Vec<Option<(u64, u128)>> = vec![None; stages];
                for step in 1..=horizon {
                    y = t(y);
                    low = low.min(y);
                    while j < stages && y < p2(scales[j]) {
                        found[j] = Some((step, y));
                        j += 1;
                    }
                }
                for i in 1..stages {
                    sizes[i] += u64::from(found[i].is_some_and(|(_, y)| exceptional[i].contains(&y)));
                }
                if low < p2(scales[stages]) {
                    continue;
                }
                survivors += 1;
                assert!(
                    exceptional[0].contains(&x)
                        || (1..stages).any(|i| found[i]
                            .is_some_and(|(step, y)| step <= allowed[i] && exceptional[i].contains(&y)))
                );
                chain_starts += 1;
            }
            for i in 1..stages {
                if 2 <= horizon && bi(horizon) <= pw(2, scales[i]) {
                    let bound = Fraction::from_int(bi(u64::try_from(exceptional[i].len()).unwrap() * horizon))
                        * (Fraction::one()
                            + Fraction::from_int(bi(horizon)) * fr(pw(2, s - scales[i]), 2));
                    assert!(Fraction::from_int(bi(sizes[i])) <= bound);
                    transfer_bounds += 1;
                    transfer_bounds_below_block += u64::from(bound < Fraction::from_int(pw(2, s - 1)));
                }
            }
            chains += 1;
            long_chains += u64::from(stages >= 2);
            if s == max_height {
                rows.push(ChainRow {
                    zeta: zeta.to_string(),
                    scales: scales.clone(),
                    horizon,
                    survivors,
                    exceptional_sizes: exceptional.iter().map(HashSet::len).collect(),
                    transfer_sizes: sizes[1..].to_vec(),
                });
            }
        }
    }
    Blocks {
        max_height,
        zetas: zetas.iter().map(Fraction::to_string).collect(),
        stage_heights,
        stage_heights_with_descent: stages_with_descent,
        chains,
        chains_with_two_or_more_stages: long_chains,
        surviving_starts_located: chain_starts,
        transfer_size_bounds: transfer_bounds,
        transfer_size_bounds_below_block_size: transfer_bounds_below_block,
        rows,
    }
}

#[derive(Serialize)]
struct Window {
    max_height: u64,
    max_block: u64,
    extremal_block_set_checks: u64,
    single_mark_block_bounds: u64,
    largest_single_mark_ratio: String,
}

fn descending(counts: &HashMap<u64, u64>) -> Vec<u64> {
    let mut v: Vec<u64> = counts.values().copied().collect();
    v.sort_by(|a, b| b.cmp(a));
    v
}

/// Proposition 5 against the worst block sets of every size.
fn window_checks(max_height: u64, max_block: u64) -> Window {
    let (mut checks, mut per_mark) = (0u64, 0u64);
    let mut tightest = Fraction::zero();
    for s in 2..=max_height {
        for length in 1..=max_block {
            let (mut odd_blocks, mut all_blocks): (HashMap<u64, u64>, HashMap<u64, u64>) = Default::default();
            let mut marks: HashMap<Mark, u64> = HashMap::new();
            let mut by_mark: HashMap<Mark, HashMap<u64, u64>> = HashMap::new();
            for x in 1..p2(s) {
                let orbit = trajectory(x, s + length);
                let block = (s..s + length).fold(0u64, |acc, i| 2 * acc + u64::from(orbit[usize::try_from(i).unwrap()] & 1 == 1));
                *all_blocks.entry(block).or_insert(0) += 1;
                if x & 1 == 1 {
                    let odd_times = odd_positions(&orbit, s);
                    let mark = (u64::try_from(odd_times.len()).unwrap() - 1, *odd_times.last().unwrap());
                    *odd_blocks.entry(block).or_insert(0) += 1;
                    *marks.entry(mark).or_insert(0) += 1;
                    *by_mark.entry(mark).or_default().entry(block).or_insert(0) += 1;
                }
            }
            // the single-mark inequality of Section 5.4, against the most frequent blocks
            for (&(n, last), blocks) in &by_mark {
                if n == 0 {
                    continue;
                }
                let mut hits = 0u64;
                for (size, c) in (1u64..).zip(descending(blocks)) {
                    hits += c;
                    let bound = (2 * n + 3)
                        * pw(4, last)
                        * fr(pw(3, n), pw(2, length)).ceil()
                        * size
                        * pw(2, s - last - 1);
                    let lhs = pw(3, n + 1) * hits * hits;
                    assert!(lhs <= bound);
                    tightest = tightest.max(fr(lhs, bound));
                    per_mark += 1;
                }
            }
            let charged: u64 = marks.iter().filter(|((n, _), _)| pw(3, *n) < pw(2, length)).map(|(_, c)| c).sum();
            let terms: Vec<(Fraction, Fraction)> = marks
                .keys()
                .filter(|(n, _)| pw(3, *n) >= pw(2, length))
                .map(|&(n, last)| (fr(2 * n + 3, 3 * pw(2, s - last - 1)), fr(pw(2, length), pw(3, n))))
                .collect();
            let mut hits = 0u64;
            for (size, c) in (1u64..).zip(descending(&odd_blocks)) {
                hits += c;
                let delta = fr(bi(size), pw(2, length));
                let spread: Fraction = terms
                    .iter()
                    .map(|(weight, ratio)| sqrt_lower(&(weight * &delta * (Fraction::one() + ratio))))
                    .sum();
                assert!(fr(bi(hits), pw(2, s - 1)) <= fr(bi(charged), pw(2, s - 1)) + spread);
                checks += 1;
            }
            let tail = fr(
                (0..=s).filter(|&j| j == 0 || pw(3, j - 1) < pw(2, length)).map(|j| comb(s, j)).sum::<BigInt>(),
                pw(2, s),
            );
            let mut hits = 0u64;
            for (size, c) in (1u64..).zip(descending(&all_blocks)) {
                hits += c;
                assert!(
                    fr(bi(hits), pw(2, s) - 1)
                        <= &tail + fr(2, pw(2, s)) + sqrt_lower(&fr(25 * pw(s, 3) * size, pw(2, length))) // (1.5)
                );
                checks += 1;
            }
        }
    }
    Window {
        max_height,
        max_block,
        extremal_block_set_checks: checks,
        single_mark_block_bounds: per_mark,
        largest_single_mark_ratio: tightest.to_string(),
    }
}

/// An integer converted to a double, as Python does before a float operation.
fn flt(n: u64) -> f64 {
    quotient(&bi(n), &BigInt::one())
}

#[derive(Serialize)]
struct Observed {
    s: u64,
    mu: u64,
    largest_multiplicity_over_average: PyFloat,
    mean_square_of_multiplicity_over_average: PyFloat,
}

#[derive(Serialize)]
struct Sample {
    s: u64,
    m: u64,
    log2_of_proportion_bound: PyFloat,
}

#[derive(Serialize)]
struct TheoremRow {
    zeta: PyFloat,
    a: PyFloat,
    horizon_per_bit: PyFloat,
    least_m: PyFloat,
    rate_bits_per_bit: PyFloat,
    polylog_exponent_per_unit: PyFloat,
    samples: Vec<Sample>,
    least_height_with_nonvacuous_bound: u64,
}

#[derive(Serialize)]
struct Illustration {
    scope: &'static str,
    observed_passage_multiplicity: Vec<Observed>,
    theorem_rows: Vec<TheoremRow>,
    supremum_rate_bits_per_bit: PyFloat,
}

/// Float only: observed passage multiplicities and sample values of the bounds.
fn illustration() -> Illustration {
    let b = 3.0f64.log2();
    let alpha = b / 2.0;
    let mut observed = Vec::new();
    for (s, mu) in [(14u64, 8u64), (16, 8), (16, 10), (17, 12)] {
        let h = p2(mu);
        let mut counts: HashMap<u128, u64> = HashMap::new();
        for x in (p2(s - 1) + 1..p2(s)).step_by(2) {
            *counts.entry(passage(x, h).2).or_insert(0) += 1;
        }
        let half = u64::try_from(h / 2).unwrap();
        let average = quotient(&pw(2, s - 2), &bi(half));
        let largest = *counts.values().max().unwrap();
        let squares: u64 = counts.values().map(|c| c * c).sum();
        observed.push(Observed {
            s,
            mu,
            largest_multiplicity_over_average: PyFloat(round(flt(largest) / average, 3)),
            mean_square_of_multiplicity_over_average: PyFloat(round(
                flt(squares) / (average * average * flt(half)),
                3,
            )),
        });
    }
    let mut rows = Vec::new();
    for zeta in [0.05f64, 0.1] {
        let a = b * (0.5 + zeta);
        let rate_bits = 2.0 * zeta * zeta / 2.0f64.ln();
        let horizon_per_bit = 3.0 / (1.0 - a);
        let least_m = 1.0 + 3.0 / (1.0 - a);
        let polylog_exponent_per_unit = 1.0 / rate_bits;
        let mut samples = Vec::new();
        for (s, m) in [(10u64.pow(4), 5000u64), (10u64.pow(4), 2000), (10u64.pow(6), 10u64.pow(4)), (10u64.pow(6), 2000)] {
            let horizon = (flt(3 * s) / (1.0 - a)).ceil();
            assert!(s > m && flt(m) >= 1.0 + 3.0 / (1.0 - a) && flt(m + 1) >= horizon.log2());
            samples.push(Sample {
                s,
                m,
                log2_of_proportion_bound: PyFloat(round(
                    flt(s).log2() + 2.0 * horizon.log2() - rate_bits * flt(m),
                    2,
                )),
            });
        }
        let mut height = 2u64;
        loop {
            // least s with a non-vacuous instance, m = s - 1
            let horizon = (flt(3 * height) / (1.0 - a)).ceil();
            let m = height - 1;
            if flt(m) >= 1.0 + 3.0 / (1.0 - a)
                && flt(m + 1) >= horizon.log2()
                && flt(height).log2() + 2.0 * horizon.log2() - rate_bits * flt(m) < 0.0
            {
                break;
            }
            height += 1;
        }
        rows.push(TheoremRow {
            zeta: PyFloat(zeta),
            a: PyFloat(a),
            horizon_per_bit: PyFloat(horizon_per_bit),
            least_m: PyFloat(least_m),
            rate_bits_per_bit: PyFloat(rate_bits),
            polylog_exponent_per_unit: PyFloat(polylog_exponent_per_unit),
            samples,
            least_height_with_nonvacuous_bound: height,
        });
    }
    let supremum = 2.0 * ((1.0 - alpha) / b).powf(2.0) / 2.0f64.ln();
    Illustration {
        scope: "floating-point illustration, not a certificate",
        observed_passage_multiplicity: observed,
        theorem_rows: rows,
        supremum_rate_bits_per_bit: PyFloat(supremum),
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    cited_kernel_roots: Cited,
    kernel: Kernel,
    words: Words,
    moments: Moments,
    marks: Marks,
    stages: Stages,
    passages: Passages,
    blocks: Blocks,
    window: Window,
    illustration: Illustration,
    sha256: OrderedMap<String>,
    verified_at_utc: String,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    words: u64,
    fixed_total_groups: usize,
    height_start_pairs: u64,
    extremal_target_set_checks: u64,
    per_mark_stage_bounds: u64,
    passage_classes: u64,
    target_horizon_pairs: u64,
    chains: u64,
    single_mark_block_bounds: u64,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let mut lean = None;
    let (mut threads, mut max_total, mut max_height, mut stage_height) = (16i64, 18u64, 16u64, 11u64);
    let (mut passage_height, mut block_height, mut window_height) = (16u64, 17u64, 13u64);
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        let (name, inline) = match arg.split_once('=') {
            Some((name, value)) => (name.to_string(), Some(value.to_string())),
            None => (arg.clone(), None),
        };
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| panic!("{name} needs a value"));
        match name.as_str() {
            "--lean" => lean = Some(value()),
            "--threads" => threads = value().parse().expect("--threads needs an integer"),
            "--max-total" => max_total = value().parse().expect("--max-total needs a non-negative integer"),
            "--max-height" => max_height = value().parse().expect("--max-height needs a non-negative integer"),
            "--stage-height" => stage_height = value().parse().expect("--stage-height needs a non-negative integer"),
            "--passage-height" => {
                passage_height = value().parse().expect("--passage-height needs a non-negative integer")
            }
            "--block-height" => block_height = value().parse().expect("--block-height needs a non-negative integer"),
            "--window-height" => {
                window_height = value().parse().expect("--window-height needs a non-negative integer")
            }
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    assert!(max_height <= max_total + 1 && stage_height <= max_height);
    let pin = text(fs::read(root("lean-toolchain")).unwrap()).trim().replace('/', "--").replace(':', "---");
    let lean = match lean {
        Some(path) if !path.is_empty() => path,
        _ => format!("{}/.elan/toolchains/{pin}/bin/lean", env::var("HOME").expect("HOME is not set")),
    };
    fs::create_dir_all(root(OUT)).unwrap();
    let cited = parents();
    let (collisions, numerator_sums, words) = word_checks(max_total);
    let build = kernel(&lean, threads);
    let moments = moment_checks(&numerator_sums, max_total, 12, 220);
    let marks = mark_checks(&collisions, max_height);
    let stages = stage_checks(stage_height, &[0, 3, 9], &fr(1, 20));
    let passages = passage_checks(passage_height);
    let blocks = block_checks(block_height, &[fr(1, 100), fr(1, 50), fr(1, 20), fr(1, 10)]);
    let window = window_checks(window_height, 8);
    let illustration = illustration();
    let paths = [
        "lean/PowerSavingDescent.lean", SELF_PATH, "docs/POWER-SAVING-DESCENT.md", "lean/SyracuseEnergy.lean",
        "lean/ProfiniteErgodicity.lean", "results/syracuse-energy/verification.json",
        "results/profinite-ergodicity/verification.json", "results/power-saving-descent/axioms.txt",
    ];
    let mut digests = OrderedMap::new();
    for path in paths {
        digests.insert(path, sha(&root(path)));
    }
    let summary = Summary {
        status: "passed",
        kernel_roots: ROOTS.len(),
        words: words.words,
        fixed_total_groups: words.fixed_total_groups,
        height_start_pairs: marks.height_start_pairs,
        extremal_target_set_checks: marks.extremal_target_set_checks,
        per_mark_stage_bounds: stages.per_mark_stage_bounds,
        passage_classes: passages.passage_classes,
        target_horizon_pairs: passages.target_horizon_pairs,
        chains: blocks.chains,
        single_mark_block_bounds: window.single_mark_block_bounds,
    };
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel finite arithmetic and exact finite Python checks of the counting lemmas. \
                Hoeffding's inequality, the real-variable estimates, the chain of stages and every \
                asymptotic statement are written mathematics. No mixing theorem is used.",
        cited_kernel_roots: cited,
        kernel: build,
        words,
        moments,
        marks,
        stages,
        passages,
        blocks,
        window,
        illustration,
        sha256: digests,
        verified_at_utc: utc_now(),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!("{}", pretty(&summary));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scale_exponent_is_ceil_of_n_log_2_3() {
        let got: Vec<u64> = (0..6).map(scale_exponent).collect();
        assert_eq!(got, [0, 2, 4, 5, 7, 8]);
        assert_eq!(scale_exponent(-1), 0);
    }

    #[test]
    fn numerators_and_compositions() {
        assert_eq!(numerator(&[1, 2]), BigInt::from(5)); // 3 * 1 + 2^1
        assert_eq!(compositions(4, 2), vec![vec![1, 3], vec![2, 2], vec![3, 1]]);
        assert!(compositions(0, 1).is_empty());
    }

    #[test]
    fn square_root_bound_and_shortcut_map() {
        let q = sqrt_lower(&fr(2, 1));
        assert!(&q * &q <= Fraction::from_int(2) && q.numerator() > &BigInt::from(14142135623u64));
        assert_eq!((t(6), t(7), t(1)), (3, 11, 2));
    }
}
