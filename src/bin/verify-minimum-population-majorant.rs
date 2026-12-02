//! Audit of universal population bounds and their actual-minimum applications: the Lean builds
//! of the twenty-one files behind them, complete residue-period arithmetic with exact integer
//! word weights, the ordinary prefix census of all 65536 sources with an independent
//! source-major replay, and exact finite Green forward/backward comparisons.
//!
//! Only actual finite prefixes are evaluated; no global minimum is assigned. It
//! reproduces the output of the Python script `verify_minimum_population_majorant.py`.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap, ser::SerializeSeq};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-population-majorant.rs";
const PRIORS: [&str; 2] = [
    "results/minimum-critical-clock-lift/verification.json",
    "results/binary-image-energy/verification.json",
];
const SOURCES: [&str; 21] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean",
    "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean",
    "lean/BinaryImageEnergy.lean",
    "CollatzContradiction.lean",
    "lean/ClockedMinimum.lean",
    "lean/DensityCountermodel.lean",
    "lean/MinimumTailRigidity.lean",
    "lean/MinimumCapTransport.lean",
    "lean/CensoredProgressionTransport.lean",
    "lean/CutoffDescent.lean",
    "lean/MinimumLinearBoundary.lean",
    "lean/MinimumGreenKernel.lean",
    "lean/MinimumClockBarrier.lean",
    "lean/MinimumPopulationMajorant.lean",
];
const THEOREMS: [&str; 36] = [
    "word_weight_positive", "word_weight_lift", "word_weight_snoc",
    "word_weight_children", "word_weight_mass", "word_weight_square",
    "square_to_minimum", "shortcut_orbit_eq", "prefix_le_shortcut",
    "prefix_word_majorant", "sum_pos_total", "total_shift", "periodic_positive_mass",
    "two_period_weight_bound", "two_period_numerator_bound", "prefix_sum_word",
    "prefix_population_integer", "dyadic_population_integer", "scale_rate_identity",
    "rate_dyadic_identity", "linear_correction_bound", "correction_absorbed",
    "scaled_mean_bound", "prefix_population_bound", "dyadic_population_bound",
    "gauge_rate_lower", "prefix_mean_majorant", "global_le_prefix_mean",
    "global_mean_majorant", "global_population_bound", "global_dyadic_bound",
    "adaptive_mean_majorant", "adaptive_occupation_lower", "actual_residual_truncation",
    "actual_absolute_tail", "actual_least_residual_diagnostic",
];

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn pow(base: u64, e: u64) -> BigInt {
    big(base).pow(u32::try_from(e).expect("exponent fits"))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// An arbitrarily large integer, written as a JSON number.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// An exact rational like `Fraction`: reduced, with a positive denominator.
#[derive(Clone, PartialEq, Eq)]
struct Q {
    n: BigInt,
    d: BigInt,
}

fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut a, mut b) = (a.abs(), b.abs());
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Q {
    fn new(n: BigInt, d: BigInt) -> Q {
        assert!(!d.is_zero());
        let g = gcd(&n, &d);
        let (mut n, mut d) = (n / &g, d / &g);
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Q { n, d }
    }
    fn int(n: BigInt) -> Q {
        Q { n, d: BigInt::one() }
    }
    fn u(n: u64, d: u64) -> Q {
        Q::new(big(n), big(d))
    }
    fn zero() -> Q {
        Q::int(BigInt::zero())
    }
    fn add(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn div(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d, &self.d * &o.n)
    }
    fn abs(&self) -> Q {
        Q { n: self.n.abs(), d: self.d.clone() }
    }
    fn pow(&self, e: u64) -> Q {
        let e = u32::try_from(e).expect("exponent fits");
        Q { n: self.n.pow(e), d: self.d.pow(e) }
    }
    fn cmp(&self, o: &Q) -> Ordering {
        (&self.n * &o.d).cmp(&(&o.n * &self.d))
    }
    fn le(&self, o: &Q) -> bool {
        self.cmp(o) != Ordering::Greater
    }
}

impl Serialize for Q {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut seq = serializer.serialize_seq(Some(2))?;
        seq.serialize_element(&Big(self.n.clone()))?;
        seq.serialize_element(&Big(self.d.clone()))?;
        seq.end()
    }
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

/// Counter keys in order of first use in the Python script.
#[derive(Serialize, Clone, Default)]
struct Counts {
    full_period_sources: u64,
    full_period_shortcut_steps: u64,
    pointwise_square_comparisons: u64,
    full_period_weight_mass_checks: u64,
    full_period_numerator_mass_checks: u64,
    binomial_mass_cross_checks: u64,
    large_index_scale_and_correction_checks: u64,
    population_time_major_ordinary_steps: u64,
    independent_prefix_minimum_comparisons: u64,
    population_source_major_ordinary_steps: u64,
    pointwise_shortcut_steps: u64,
    actual_prefix_word_majorant_checks: u64,
    adaptive_population_integer_bounds: u64,
    adaptive_population_gauge_bounds: u64,
    dyadic_population_sharp_bounds: u64,
    prefix_profile_green_depth_checks: u64,
    prefix_profile_absolute_tail_windows: u64,
}

/// The endpoint after `k` shortcut steps from `n` and the number of odd steps.
fn shortcut_data(k: u64, n: u64) -> (u64, u32) {
    let mut x = n;
    let mut odd = 0;
    for _ in 0..k {
        odd += u32::from(x & 1 == 1);
        x = if x & 1 == 1 { x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { x / 2 };
    }
    (x, odd)
}

/// `85^(k-odd) * 147^odd` for every odd count.
fn weight_table(k: u64) -> Vec<BigInt> {
    (0..=k).map(|o| pow(85, k - o) * pow(147, o)).collect()
}

#[derive(Serialize)]
struct PeriodRow {
    shortcut_depth: u64,
    period: u64,
    integer_weight_mass: Big,
    mean_affine_correction: Q,
    dyadic_tail_mean_upper_bound: Q,
}

#[derive(Serialize)]
struct Periods {
    depths: [u64; 2],
    rows: Vec<PeriodRow>,
    scope: &'static str,
}

fn period_checks(counts: &mut Counts) -> Periods {
    let mut rows = Vec::new();
    for k in 0..=16_u64 {
        let m = 1_u64 << k;
        let scale = pow(120, k);
        let scale2 = &scale * &scale;
        let table = weight_table(k);
        let lhs: Vec<BigInt> = (0..=k).map(|o| pow(3, o) * &scale2).collect();
        let rhs: Vec<BigInt> = table.iter().map(|w| big(m) * w * w).collect();
        let mut weight_sum = BigInt::zero();
        let mut numerator_sum = BigInt::zero();
        for n in 0..m {
            let (endpoint, odd) = shortcut_data(k, n);
            let o = usize::try_from(odd).unwrap();
            let numerator = big(m) * big(endpoint) - pow(3, u64::from(odd)) * big(n);
            assert!(!numerator.is_negative());
            assert!(lhs[o] <= rhs[o]);
            weight_sum += &table[o];
            numerator_sum += numerator;
            counts.full_period_sources += 1;
            counts.full_period_shortcut_steps += k;
            counts.pointwise_square_comparisons += 1;
        }
        assert!(weight_sum == pow(232, k));
        assert!(big(4) * numerator_sum == big(k) * big(m) * big(m));
        counts.full_period_weight_mass_checks += 1;
        counts.full_period_numerator_mass_checks += 1;
        // A separate last-bit branch construction checks the full weight law.
        let mut comb = BigInt::one();
        let mut mass_by_count = BigInt::zero();
        for j in 0..=k {
            mass_by_count += &comb * pow(85, k - j) * pow(147, j);
            comb = comb * big(k - j) / big(j + 1);
        }
        assert!(mass_by_count == weight_sum);
        counts.binomial_mass_cross_checks += 1;
        if [0, 1, 2, 4, 8, 12, 16].contains(&k) {
            rows.push(PeriodRow {
                shortcut_depth: k,
                period: m,
                integer_weight_mass: Big(pow(232, k)),
                mean_affine_correction: Q::u(k, 4),
                dyadic_tail_mean_upper_bound: Q::u(29, 15).pow(k).add(&Q::u(k, 4)),
            });
        }
    }
    for k in (0..257_u64).chain([512, 1024, 2048, 4096]) {
        assert!((big(k) + 2) * pow(120, k) <= big(2) * pow(232, k));
        assert!(Q::int(pow(120, k)).mul(&Q::u(29, 15).pow(k)) == Q::int(pow(232, k)));
        counts.large_index_scale_and_correction_checks += 1;
    }
    Periods {
        depths: [0, 16],
        rows,
        scope: "Complete residue periods and actual shortcut computations. Large-index checks concern only exact integer/rational constants, not source censuses.",
    }
}

#[derive(Serialize)]
struct PopRow {
    floor: u64,
    cutoff: u64,
    ordinary_clock: u64,
    actual_prefix_tail_mean: Q,
    general_upper_bound: Q,
    dyadic_upper_bound: Option<Q>,
}

#[derive(Serialize)]
struct Populations {
    maximum_complete_source: u64,
    maximum_ordinary_clock: u64,
    floors: [u64; 4],
    selected_rows: Vec<PopRow>,
    scope: &'static str,
}

fn ordinary_step(v: u64) -> u64 {
    if v & 1 == 1 { v.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") } else { v / 2 }
}

fn population_checks(counts: &mut Counts) -> (Vec<Vec<u64>>, Populations) {
    let maximum: u64 = 65536;
    let max_k: u64 = 16;
    let floors: [u64; 4] = [0, 1, 16, 64];
    let top = usize::try_from(maximum).unwrap();
    let mut states: Vec<u64> = (0..=maximum).collect();
    let mut minima = states.clone();
    let mut snapshots: Vec<Vec<u64>> = vec![minima.clone()]; // index t/2
    for t in 1..=2 * max_k {
        for n in 1..=top {
            let value = ordinary_step(states[n]);
            states[n] = value;
            minima[n] = minima[n].min(value);
            counts.population_time_major_ordinary_steps += 1;
        }
        if t % 2 == 0 {
            snapshots.push(minima.clone());
        }
    }
    for n in 1..=top {
        let mut value = u64::try_from(n).unwrap();
        let mut minimum = value;
        for t in 0..=2 * max_k {
            if t % 2 == 0 {
                assert!(minimum == snapshots[usize::try_from(t / 2).unwrap()][n]);
                counts.independent_prefix_minimum_comparisons += 1;
            }
            if t == 2 * max_k {
                break;
            }
            value = ordinary_step(value);
            minimum = minimum.min(value);
            counts.population_source_major_ordinary_steps += 1;
        }
    }
    let mut profiles: Vec<Vec<u64>> = floors.iter().map(|_| vec![0; top + 1]).collect();
    let mut rows = Vec::new();
    for k in 0..=max_k {
        let m = 1_u64 << k;
        let scale = pow(120, k);
        let mass = pow(232, k);
        let upper = maximum.min(2 * m - 1);
        let snapshot = &snapshots[usize::try_from(k).unwrap()];
        // Pointwise integer majorants use independent shortcut endpoints.
        let table = weight_table(k);
        for n in 1..=upper {
            let (endpoint, odd) = shortcut_data(k, n);
            counts.pointwise_shortcut_steps += k;
            let weight = &table[usize::try_from(odd).unwrap()];
            let numerator = big(m) * big(endpoint) - pow(3, u64::from(odd)) * big(n);
            let s = big(snapshot[usize::try_from(n).unwrap()]);
            assert!(big(m) * &scale * s <= big(m) * big(n) * weight + &scale * numerator);
            counts.actual_prefix_word_majorant_checks += 1;
        }
        for (hi, &h) in floors.iter().enumerate() {
            let mut total: u64 = 0;
            for n in 1..=upper {
                let value = snapshot[usize::try_from(n).unwrap()];
                if value > h {
                    total = total.checked_add(value).expect("no overflow");
                }
                if n < m {
                    continue;
                }
                profiles[hi][usize::try_from(n).unwrap()] = total;
                let t = big(total);
                assert!(big(2) * &scale * &t <= big(4) * big(n) * &mass + &scale * big(k) * big(m));
                assert!(big(5) * pow(30, k) * &t <= big(n) * pow(29, k) * (big(m) + big(14) * big(n)));
                counts.adaptive_population_integer_bounds += 1;
                counts.adaptive_population_gauge_bounds += 1;
                if n == m {
                    assert!(big(4) * &scale * &t <= big(4) * big(m) * &mass + &scale * big(k) * big(m));
                    counts.dyadic_population_sharp_bounds += 1;
                }
                if [0, 1, 4, 8, 12, 16].contains(&k) && (n == m || n == upper) {
                    rows.push(PopRow {
                        floor: h,
                        cutoff: n,
                        ordinary_clock: 2 * k,
                        actual_prefix_tail_mean: Q::new(t.clone(), big(n)),
                        general_upper_bound: Q::u(29, 15).pow(k).mul(&Q::u(2, 1)).add(&Q::u(k, 2)),
                        dyadic_upper_bound: if n == m { Some(Q::u(29, 15).pow(k).add(&Q::u(k, 4))) } else { None },
                    });
                }
            }
        }
    }
    (
        profiles,
        Populations {
            maximum_complete_source: maximum,
            maximum_ordinary_clock: 32,
            floors,
            selected_rows: rows,
            scope: "Actual finite-prefix minima at every even clock through32 are compared in two traversal orders for all65536 positive sources. The population clock is2 floor(log2 N). No uncomputed global minimum is assigned.",
        },
    )
}

#[derive(Serialize)]
struct GreenRow {
    floor: u64,
    root: u64,
    mean: Q,
    depth8_terminal: Q,
    depth8_signed_occupation: Q,
}

#[derive(Serialize)]
struct Green {
    rows: Vec<GreenRow>,
    scope: &'static str,
}

fn child_upper(n: u64) -> u64 {
    3 * ((n - 1) / 2) + 2
}

/// The memoised `mean`, `residual` and `backward` of the Python closures for one floor.
struct Profile<'a> {
    profile: &'a [u64],
    h: u64,
    means: HashMap<u64, Q>,
    residuals: HashMap<u64, Q>,
    backs: HashMap<(u32, u64), (Q, Q, Q)>,
}

impl Profile<'_> {
    fn mean(&mut self, n: u64) -> Q {
        if let Some(v) = self.means.get(&n) {
            return v.clone();
        }
        assert!(usize::try_from(n).unwrap() < self.profile.len());
        let v = if n != 0 { Q::new(big(self.profile[usize::try_from(n).unwrap()]), big(n)) } else { Q::zero() };
        self.means.insert(n, v.clone());
        v
    }

    fn residual(&mut self, n: u64) -> Q {
        if let Some(v) = self.residuals.get(&n) {
            return v.clone();
        }
        let (a, b, c) = (self.mean(n), self.mean(n / 2), self.mean(child_upper(n)));
        let v = a.sub(&b.add(&c).div(&Q::u(2, 1)));
        self.residuals.insert(n, v.clone());
        v
    }

    fn backward(&mut self, depth: u32, n: u64) -> (Q, Q, Q) {
        if n <= self.h {
            return (Q::zero(), Q::zero(), Q::zero());
        }
        if depth == 0 {
            return (self.mean(n), Q::zero(), Q::zero());
        }
        if let Some(v) = self.backs.get(&(depth, n)) {
            return v.clone();
        }
        let lower = self.backward(depth - 1, n / 2);
        let upper = self.backward(depth - 1, child_upper(n));
        let r = self.residual(n);
        let two = Q::u(2, 1);
        let v = (
            lower.0.add(&upper.0).div(&two),
            r.add(&lower.1.add(&upper.1).div(&two)),
            r.abs().add(&lower.2.add(&upper.2).div(&two)),
        );
        self.backs.insert((depth, n), v.clone());
        v
    }
}

fn gauge(n: u64) -> Q {
    if n == 0 {
        return Q::zero();
    }
    let k = u64::from(n.ilog2());
    Q::u(29, 30).pow(k).mul(&Q::new(pow(2, k) + big(14) * big(n), big(15)))
}

fn green_checks(profiles: &[Vec<u64>], counts: &mut Counts) -> Green {
    let rho = Q::u(1704, 1711);
    let floors: [u64; 4] = [0, 1, 16, 64];
    let mut rows = Vec::new();
    for h in [1_u64, 16, 64] {
        let hi = floors.iter().position(|&f| f == h).unwrap();
        let mut p = Profile { profile: &profiles[hi], h, means: HashMap::new(), residuals: HashMap::new(), backs: HashMap::new() };
        for root in [1_u64, 2, 3, 8, 17, 64, 255, 1024] {
            let mut distribution: BTreeMap<u64, Q> = BTreeMap::new();
            distribution.insert(root, Q::u(1, 1));
            let (mut signed, mut absolute) = (Q::zero(), Q::zero());
            let mut abs_depths: Vec<Q> = Vec::new();
            for depth in 0..9_u32 {
                let mut terminal = Q::zero();
                for (&n, prob) in &distribution {
                    if n > h {
                        terminal = terminal.add(&prob.mul(&p.mean(n)));
                    }
                }
                let expected = p.backward(depth, root);
                assert!(expected == (terminal.clone(), signed.clone(), absolute.clone()));
                assert!(p.mean(root) == terminal.add(&signed));
                assert!(Q::zero().le(&terminal) && terminal.le(&Q::u(3, 1).mul(&rho.pow(u64::from(depth))).mul(&gauge(root))));
                abs_depths.push(absolute.clone());
                counts.prefix_profile_green_depth_checks += 1;
                let mut next: BTreeMap<u64, Q> = BTreeMap::new();
                for (&n, prob) in &distribution {
                    if n <= h {
                        continue;
                    }
                    let r = p.residual(n);
                    signed = signed.add(&prob.mul(&r));
                    absolute = absolute.add(&prob.mul(&r.abs()));
                    for child in [n / 2, child_upper(n)] {
                        let entry = next.entry(child).or_insert_with(Q::zero);
                        *entry = entry.add(&prob.div(&Q::u(2, 1)));
                    }
                }
                distribution = next;
            }
            for j in 0..6_usize {
                for length in 0..4_usize {
                    let difference = abs_depths[j + length].sub(&abs_depths[j]);
                    let bound = Q::u(5133, 7).mul(&rho.pow(u64::try_from(j).unwrap())).mul(&gauge(root));
                    assert!(Q::zero().le(&difference) && difference.le(&bound));
                    counts.prefix_profile_absolute_tail_windows += 1;
                }
            }
            let back = p.backward(8, root);
            rows.push(GreenRow {
                floor: h,
                root,
                mean: p.mean(root),
                depth8_terminal: back.0,
                depth8_signed_occupation: back.1,
            });
        }
    }
    Green {
        rows,
        scope: "Finite Green bounds are independently compared forward and backward for computable adaptive PREFIX profiles. These values are not substituted for the actual global-minimum residual in the universal Lean theorems.",
    }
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
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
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
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        let roots = axiom_roots(&text);
        if stem == "MinimumPopulationMajorant" {
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
        }
        for (name, axioms) in &roots {
            for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: elapsed,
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
    status: &'static str,
    counts: Counts,
    periods: Periods,
    populations: Populations,
    finite_green_checks: Green,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Counts,
    kernel_scope: &'static str,
    written_scope: [&'static str; 2],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 2],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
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

/// A fresh private directory named like `tempfile.TemporaryDirectory(prefix=...)` makes one.
fn temp_directory() -> PathBuf {
    let alphabet: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789_".chars().collect();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut seed = nanos ^ (u128::from(std::process::id()) << 64);
    let mut suffix = String::new();
    for _ in 0..8 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        suffix.push(alphabet[usize::try_from(seed >> 64).unwrap() % alphabet.len()]);
    }
    let directory = env::temp_dir().join(format!("collatz-population-majorant-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-population-majorant");
    fs::create_dir_all(&out).unwrap();
    let mut authenticated: Vec<(String, usize)> = Vec::new();
    for prior in PRIORS {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(digest(&root.join(filename)) == expected.as_str().unwrap(), "{filename}");
        }
        authenticated.push((prior.to_string(), hashes.len()));
    }
    let shown: Vec<String> = authenticated.iter().map(|(p, n)| format!("'{p}': {n}")).collect();
    println!("Authenticated prior manifests: {{{}}}", shown.join(", "));
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let periods = period_checks(&mut counts);
    println!("Complete period arithmetic passed.");
    let (profiles, populations) = population_checks(&mut counts);
    println!("Complete ordinary prefix census and independent replay passed.");
    let green = green_checks(&profiles, &mut counts);
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        periods,
        populations,
        finite_green_checks: green,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.push("docs/MINIMUM-POPULATION-MAJORANT.md".to_string());
    files.extend(PRIORS.map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-population-majorant/{n}")));
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(authenticated),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Exact periodic integer word weights and their complete-period mass; square domination of the affine slope; ordinary-prefix pointwise and population bounds retaining the exact mean affine correction; sharper dyadic bounds; actual global-minimum upper bounds; the previously explicit G<=3V and adaptive-prefix majorants; unconditional finite global-residual truncation and absolute-tail bounds; the least-counterexample diagnostic retains only its positive-residual majorant premise.",
        written_scope: [
            "The exponent log2(29/15)<1 gives sublinearity, not a uniform subunit mean.",
            "The prior infinite Green representation follows by the written monotone/L1 limiting argument, now with its actual-minimum majorant fully kernel proved.",
        ],
        external_dependency: "None for the proof. Tao's paper is cited only to explain why its density theorem is not the required uniform linear-tail estimate.",
        finite_scope_limit: "All Python minima are finite prefixes. No unknown global minimum or global residual is assigned a numerical value. The finite Green replays use separately identified computable prefix profiles.",
        not_proved: [
            "A uniform subunit tail budget, uniform integrability of actual minima, or an independent sufficiently small positive-residual bound.",
            "A fully formal infinite measure-theoretic assembly, convergence of every positive source, or a counterexample.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = Summary { status: "passed", kernel_roots: THEOREMS.len(), counts };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
