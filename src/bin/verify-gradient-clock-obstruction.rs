//! Exact finite inputs to the conditional obstruction to uniform gradient powers: first-arrival
//! clocks of all sources up to 2^16 with exact band means and clock telescoping, sampled profile
//! windows with complete all-future energies, and Holder-type moment budgets from the authenticated
//! annulus record, after authenticating five prior records, with a fresh Lean build. It reproduces
//! the output of the Python script `verify_gradient_clock_obstruction.py`.

#[path = "../annulus_time_budgets.rs"]
mod annulus_time_budgets;
#[path = "../known_basin_nonfusion_trace.rs"]
mod known_basin_nonfusion_trace;

use annulus_time_budgets::{PRECISION, complete_pair};
use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use known_basin_nonfusion_trace::first_arrivals;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-gradient-clock-obstruction.rs";
const OUT_DIR: &str = "results/gradient-clock-obstruction";
const SOURCE: &str = "lean/GradientClockObstruction.lean";
const SOURCES: [&str; 7] = [
    "CollatzAffine.lean", "CollatzPacking.lean", "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean", "lean/IntegerReturnCesaro.lean",
    "lean/AnnulusTimeBudgets.lean", SOURCE,
];
const THEOREMS: [&str; 12] = [
    "first_arrival_unique", "first_arrival_even", "arrival_clock_floor",
    "arrival_remaining_floor", "weight_children_sum", "weight_mass",
    "weight_band_mass", "first_arrival_eq_of_prefix", "fused_child_arrival",
    "clock_telescope", "profile_window", "finite_profile_constants",
];
const PRIOR: [&str; 5] = [
    "results/finite-path-packing/verification.json",
    "results/count-return-clock/verification.json",
    "results/return-correction-moments/verification.json",
    "results/annulus-time-budgets/verification.json",
    "results/known-basin-nonfusion-trace/verification.json",
];
const POWERS: [u32; 5] = [1, 2, 4, 8, 12];

/// An integer written to JSON with all its digits.
#[derive(Clone, PartialEq, Eq)]
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn j(v: impl Into<BigInt>) -> J {
    J(v.into())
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

/// `ratio(value)`: numerator and denominator of the reduced fraction.
fn ratio(x: &Fraction) -> [J; 2] {
    [j(x.numerator().clone()), j(x.denominator().clone())]
}

fn frac(n: i64) -> Fraction {
    Fraction::from(n)
}

/// `direct(n, t)`: the state and odd count after `t` shortcut steps.
fn direct(n: u128, t: u64) -> (u128, u64) {
    let (mut n, mut a) = (n, 0u64);
    for _ in 0..t {
        a += u64::try_from(n & 1).unwrap();
        n = if n & 1 == 1 { n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { n / 2 };
    }
    (n, a)
}

fn pow3(a: u64) -> BigInt {
    BigInt::from(3).pow(u32::try_from(a).unwrap())
}

#[derive(Serialize)]
struct Band {
    level: u64,
    interval: [u64; 2],
    mean_remaining_first_arrival: [J; 2],
    odd_count_sum: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    nonfused_edges_at_prefix: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    eta: Option<[J; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    full_period_nonfusion_count: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mean_positive_clock_increment: Option<[J; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mean_negative_clock_increment: Option<[J; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    clock_increment_power_means: Option<OrderedMap<[J; 2]>>,
}

#[derive(Serialize)]
struct Clocks {
    maximum_certified_source: u64,
    minimum_first_hit_weight: [J; 2],
    bands: Vec<Band>,
}

/// What `finite_clocks` returns besides the record part.
struct ClockData {
    memo: HashMap<u64, (u64, u64)>,
    means: Vec<Fraction>,
    etas: Vec<Fraction>,
    samples: Vec<(u64, u64)>,
    power_means: Vec<Vec<Fraction>>,
    clocks: Clocks,
}

fn finite_clocks(counts: &mut Counter) -> ClockData {
    let maximum: u64 = 1 << 16;
    let memo = first_arrivals(maximum, counts);
    let mut minimum = frac(1);
    for n in 1..=maximum {
        let (t, a) = memo[&n];
        let w = Fraction::new(BigInt::from(n) * pow3(a), BigInt::one() << usize::try_from(t).unwrap());
        assert!(w >= Fraction::new(3, 4));
        if w < minimum {
            minimum = w;
        }
        counts.add("finite_three_quarters_first_hit_floors", 1);
    }

    let (mut rows, mut sample_set, mut means, mut etas) = (Vec::new(), BTreeSet::new(), Vec::<Fraction>::new(), Vec::<Fraction>::new());
    let mut power_means: Vec<Vec<Fraction>> = Vec::new();
    let (mut positives, mut negatives) = (Vec::<Fraction>::new(), Vec::<Fraction>::new());
    for k in 0..16u64 {
        let m: u64 = 1 << k;
        let (mut sum_remaining, mut sum_odd, mut positive, mut negative) = (0u64, 0u64, 0u64, 0u64);
        let (mut nonfused, mut full_nonfused) = (0u64, 0u64);
        let mut clock_powers = [BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero()];
        let (mut largest, mut smallest) = ((0i64, m), (0i64, m));
        for n in m..2 * m {
            let (t, _) = memo[&n];
            let (x, a) = direct(u128::from(n), k);
            assert!(t >= k + a);
            assert!(BigInt::from(x) >= pow3(a));
            sum_remaining += t - k;
            sum_odd += a;
            counts.add("arrival_remaining_clock_lower_bounds", 1);
            if k == 15 {
                continue;
            }
            let (te, ae) = memo[&(2 * n)];
            let (to, _) = memo[&(2 * n + 1)];
            assert_eq!((te, ae), (t + 1, memo[&n].1));
            let delta = i64::try_from(to).unwrap() - i64::try_from(t).unwrap() - 1;
            positive += u64::try_from(delta.max(0)).unwrap();
            negative += u64::try_from((-delta).max(0)).unwrap();
            for (slot, p) in clock_powers.iter_mut().zip(POWERS) {
                *slot += BigInt::from(delta.abs()).pow(p);
            }
            largest = largest.max((delta, n));
            smallest = smallest.min((delta, n));

            let (y, b) = direct(3 * u128::from(n) + 2, k);
            let mask = (x, a) != (y, b + 1);
            assert_eq!(mask, direct(2 * u128::from(n), k + 1) != direct(2 * u128::from(n) + 1, k + 1));
            let r = 2 * u128::from(n - m);
            let even_mask = direct(r, k + 1) != direct(r + 1, k + 1);
            assert_eq!(mask, even_mask);
            let odd_mask = direct(r + 1, k + 1) != direct(r + 2, k + 1);
            nonfused += u64::from(mask);
            full_nonfused += u64::from(even_mask) + u64::from(odd_mask);
            if !mask {
                assert_eq!(delta, 0);
                counts.add("fused_edges_with_equal_arrival_clocks", 1);
            }
            counts.add("actual_band_vs_even_residue_masks", 1);
            if k <= 8 {
                sample_set.insert((k, n));
            }
        }
        assert_eq!(2 * sum_odd, k * m);
        assert!(2 * sum_remaining >= k * m);
        means.push(Fraction::new(sum_remaining, m));
        let mut row = Band {
            level: k,
            interval: [m, 2 * m],
            mean_remaining_first_arrival: ratio(means.last().unwrap()),
            odd_count_sum: sum_odd,
            nonfused_edges_at_prefix: None,
            eta: None,
            full_period_nonfusion_count: None,
            mean_positive_clock_increment: None,
            mean_negative_clock_increment: None,
            clock_increment_power_means: None,
        };
        if k < 15 {
            let eta = Fraction::new(nonfused, m);
            assert!(nonfused <= full_nonfused);
            etas.push(eta.clone());
            let (pos, neg) = (Fraction::new(positive, m), Fraction::new(negative, m));
            let mut pm = OrderedMap::new();
            let mut pm_values = Vec::new();
            for (value, p) in clock_powers.iter().zip(POWERS) {
                let v = Fraction::new(value.clone(), m);
                pm.insert(&p.to_string(), ratio(&v));
                pm_values.push(v);
            }
            power_means.push(pm_values);
            row.nonfused_edges_at_prefix = Some(nonfused);
            row.eta = Some(ratio(&eta));
            row.full_period_nonfusion_count = Some(full_nonfused);
            row.mean_positive_clock_increment = Some(ratio(&pos));
            row.mean_negative_clock_increment = Some(ratio(&neg));
            row.clock_increment_power_means = Some(pm);
            positives.push(pos);
            negatives.push(neg);
            for n in [m, 2 * m - 1, m + m / 3, m + m / 2, m + 2 * m / 3, largest.1, smallest.1] {
                sample_set.insert((k, n));
            }
        }
        rows.push(row);
        counts.add("exact_parity_means_and_arrival_mean_bounds", 1);
        println!("Exact arrival band passed: {k}");
    }

    let (mut sum_positive, mut sum_negative) = (frac(0), frac(0));
    for k in 0..15 {
        let (positive, negative) = (&positives[k], &negatives[k]);
        assert!(frac(2) * &means[k + 1] + negative == frac(2) * &means[k] + positive);
        sum_positive += positive;
        sum_negative += negative;
        assert!(frac(2) * &means[k + 1] + &sum_negative == sum_positive);
        counts.add("exact_clock_telescope_prefixes", 1);
    }
    ClockData {
        memo, means, etas, samples: sample_set.into_iter().collect(), power_means,
        clocks: Clocks { maximum_certified_source: maximum, minimum_first_hit_weight: ratio(&minimum), bands: rows },
    }
}

#[derive(Serialize)]
struct Interval {
    lower: [J; 2],
    upper: [J; 2],
}

#[derive(Serialize)]
struct Witness {
    level: u64,
    parent: u64,
    remaining_parent_arrival: i64,
    remaining_odd_child_arrival: i64,
    window_length: i64,
    lower_energy_from_clock_gap: [J; 2],
    certified_full_energy: Interval,
}

#[derive(Serialize)]
struct Profiles {
    sampled_cells: usize,
    witnesses: Vec<Witness>,
    scope: &'static str,
}

fn sampled_profiles(memo: &HashMap<u64, (u64, u64)>, samples: &[(u64, u64)], counts: &mut Counter) -> Profiles {
    let mut rows = Vec::new();
    let precision = BigInt::from(PRECISION);
    for &(k, n) in samples {
        let m: u64 = 1 << k;
        let parent = i64::try_from(memo[&n].0).unwrap() - i64::try_from(k).unwrap();
        let child = i64::try_from(memo[&(2 * n + 1)].0).unwrap() - i64::try_from(k).unwrap() - 1;
        let delta = child - parent;
        let (x, a) = direct(u128::from(n), k);
        let (y, b) = direct(3 * u128::from(n) + 2, k);
        let mask = (x, a) != (y, b + 1);
        let cell = complete_pair(&BigInt::from(n), &BigInt::from(3 * n + 2), &BigInt::from(m), usize::try_from(k).unwrap(), 1, counts, false);
        let [lo, hi] = cell.energy;
        let window = (delta.abs() - 12).max(0);
        assert!(BigInt::from(9) * window * &precision <= BigInt::from(256) * &lo);
        assert!(BigInt::from(delta.abs()) * 9 * &precision <= BigInt::from(108) * i64::from(mask) * &precision + BigInt::from(256) * &lo);
        if !mask {
            assert!(lo.is_zero() && hi.is_zero());
        }
        for s in (parent.min(child) + 12)..parent.max(child) {
            let s = u64::try_from(s).unwrap();
            let (xp, ap) = direct(u128::from(n), k + s);
            let (xc, ac) = direct(3 * u128::from(n) + 2, k + s);
            let a_val = Fraction::new(BigInt::from(m) * pow3(ap), (BigInt::one() << usize::try_from(k + s).unwrap()) * BigInt::from(xp));
            let b_val = Fraction::new(BigInt::from(3 * m) * pow3(ac), (BigInt::one() << usize::try_from(k + s).unwrap()) * BigInt::from(xc));
            let (early, late) = if parent < child { (&a_val, &b_val) } else { (&b_val, &a_val) };
            assert!(*early <= Fraction::new(3, 16) && *late >= Fraction::new(3, 8));
            let diff = &a_val - &b_val;
            assert!(&diff * &diff >= Fraction::new(9, 256));
            counts.add("independent_actual_profile_window_terms", 1);
        }
        counts.add("complete_cell_energy_vs_arrival_gap_checks", 1);
        if window > 0 && (k >= 9 || rows.len() < 10) {
            rows.push(Witness {
                level: k,
                parent: n,
                remaining_parent_arrival: parent,
                remaining_odd_child_arrival: child,
                window_length: window,
                lower_energy_from_clock_gap: ratio(&Fraction::new(9 * window, 256)),
                certified_full_energy: Interval {
                    lower: ratio(&Fraction::new(lo, precision.clone())),
                    upper: ratio(&Fraction::new(hi, precision.clone())),
                },
            });
        }
    }
    println!("Exact profile windows and all-future costs passed: {} sampled cells", samples.len());
    Profiles {
        sampled_cells: samples.len(),
        witnesses: rows,
        scope: "Complete future sums only for these sampled cells; their cycle tails are certified.",
    }
}

#[derive(Serialize)]
struct Budget {
    lower_bound_from_clocks: [J; 2],
    clock_increment_lower_bound: [J; 2],
    exact_clock_increment_power_sum: [J; 2],
    authenticated_sum_of_moments: Interval,
}

#[derive(Serialize)]
struct BudgetRow {
    #[serde(rename = "K")]
    k: u64,
    #[serde(rename = "Q_K")]
    q_k: [J; 2],
    mean_remaining_arrival: [J; 2],
    positive_clock_margin: [J; 2],
    power_budgets: OrderedMap<Budget>,
}

#[derive(Serialize)]
struct Moments {
    rows: Vec<BudgetRow>,
    energy_source: &'static str,
    reuse_scope: &'static str,
}

/// `Fraction(*pair)` of a JSON pair of integers.
fn pair_fraction(value: &Value) -> Fraction {
    let parts = value.as_array().expect("a pair");
    assert!(parts.len() == 2);
    let parse = |v: &Value| BigInt::from_str(&v.to_string()).expect("an integer");
    Fraction::new(parse(&parts[0]), parse(&parts[1]))
}

fn moment_budgets(means: &[Fraction], etas: &[Fraction], power_means: &[Vec<Fraction>], counts: &mut Counter) -> Moments {
    let text = fs::read_to_string(root("results/annulus-time-budgets/replay.json")).unwrap();
    let old: Value = serde_json::from_str(&text).unwrap();
    let old = old["annuli"]["rows"].as_array().unwrap();
    let mut rows = Vec::new();
    let mut q = frac(0);
    let mut sums_lo: Vec<Fraction> = POWERS.iter().map(|_| frac(0)).collect();
    let mut sums_hi = sums_lo.clone();
    let mut clock_sums = sums_lo.clone();
    for kk in 1..16usize {
        let row = &old[kk - 1];
        assert!(row["level"] == kk - 1);
        q += &etas[kk - 1];
        let margin = (frac(2) * &means[kk] - frac(12) * &q).max(frac(0));
        let required_first = Fraction::new(9, 256) * &margin;
        let mut powers = OrderedMap::new();
        for (i, p) in POWERS.into_iter().enumerate() {
            let p_i = i64::from(p);
            clock_sums[i] += &power_means[kk - 1][i];
            let q_power = q.pow(p_i - 1);
            let twice = (frac(2) * &means[kk]).pow(p_i);
            assert!(twice <= &q_power * &clock_sums[i]);
            counts.add("finite_clock_increment_moment_lower_bounds", 1);
            let bounds = &row["unhalved_cell_energy_moments"][p.to_string()];
            sums_lo[i] += pair_fraction(&bounds["lower"]);
            sums_hi[i] += pair_fraction(&bounds["upper"]);
            assert!(required_first.pow(p_i) <= &q_power * &sums_lo[i]);
            powers.insert(&p.to_string(), Budget {
                lower_bound_from_clocks: ratio(&(required_first.pow(p_i) / &q_power)),
                clock_increment_lower_bound: ratio(&(twice / &q_power)),
                exact_clock_increment_power_sum: ratio(&clock_sums[i]),
                authenticated_sum_of_moments: Interval { lower: ratio(&sums_lo[i]), upper: ratio(&sums_hi[i]) },
            });
            counts.add("finite_holder_moment_lower_bounds", 1);
        }
        rows.push(BudgetRow {
            k: u64::try_from(kk).unwrap(),
            q_k: ratio(&q),
            mean_remaining_arrival: ratio(&means[kk]),
            positive_clock_margin: ratio(&margin),
            power_budgets: powers,
        });
        if margin > frac(0) {
            counts.add("nonzero_finite_clock_margins", 1);
        }
    }
    assert!(counts.get("nonzero_finite_clock_margins") > 0);
    assert!(16 * 3u64.pow(6) <= 3 * 4u64.pow(6));
    println!("Authenticated finite energy powers satisfy all arrival-clock budgets.");
    Moments {
        rows,
        energy_source: "results/annulus-time-budgets/replay.json",
        reuse_scope: "Previously certified complete finite-annulus energy moments; authenticated here, not recomputed for every cell.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-gradient-clock-')`.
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
    let path = env::temp_dir().join(format!("collatz-gradient-clock-{suffix}"));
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
    elapsed_seconds: PyFloat,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build_lean() -> (String, Vec<Build>) {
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
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let roots = axiom_blocks(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("GradientClockObstruction.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (name, axioms) in &roots {
                assert!(
                    axioms
                        .split(',')
                        .map(str::trim)
                        .filter(|a| !a.is_empty())
                        .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)),
                    "{name}"
                );
            }
        }
        // `round(seconds, 3)`: the exact binary value rounded to three decimals.
        let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            elapsed_seconds: PyFloat(elapsed),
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
struct Replay {
    first_arrival_clocks: Clocks,
    profile_windows: Profiles,
    finite_moment_budgets: Moments,
    counts: Counter,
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
    finite_scope: Counter,
    floating_scope: &'static str,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 4],
    external_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: Counter,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(name)).unwrap()).unwrap();
        if record.get("status").is_some() {
            assert!(record["status"] == "passed", "{name}");
        } else {
            assert!(name == "results/finite-path-packing/verification.json");
            let builds = record["builds"].as_array().expect("builds");
            assert!(!builds.is_empty() && builds.iter().all(|b| b["returncode"] == 0));
        }
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    let data = finite_clocks(&mut counts);
    let profiles = sampled_profiles(&data.memo, &data.samples, &mut counts);
    let moments = moment_budgets(&data.means, &data.etas, &data.power_means, &mut counts);
    let replay = Replay {
        first_arrival_clocks: data.clocks,
        profile_windows: profiles,
        finite_moment_budgets: moments,
        counts: counts.clone(),
        infinite_scope: "None. Universal convergence is an explicit hypothesis of the written infinite theorem.",
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([
        SELF_PATH, "src/bin/verify-known-basin-nonfusion-trace.rs", "src/bin/verify-dyadic-coalescence-defects.rs",
        "src/annulus_time_budgets.rs",
        "docs/CONDITIONAL-GRADIENT-POWER-OBSTRUCTION.md", "docs/FINITE-PATH-PACKING.md",
        "docs/COUNT-RETURN-CLOCK.md", "docs/RETURN-CORRECTION-MOMENTS.md", "docs/ANNULUS-TIME-BUDGETS.md",
    ].map(str::to_owned));
    files.extend(PRIOR.map(str::to_owned));
    files.extend(["results/annulus-time-budgets/replay.json", "results/gradient-clock-obstruction/replay.json"].map(str::to_owned));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for path in &files {
        sha256.insert(path, digest(&root(path)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        kernel_scope: [
            "First-arrival clocks, doubling, and equality after a matching prefix.",
            "An arrival from the kth binary band has at least k plus its first k odd-count clocks.",
            "Exact mean odd count on a binary period and band.",
            "Finite arrival-clock telescoping and integer profile-window constants.",
        ],
        written_scope: [
            "A uniform positive first-hit weight controls the width of known-cycle profiles.",
            "Universal convergence implies the same K^((p+1)/2) lower growth for arrival-clock increment power sums, without a packing input.",
            "Universal convergence implies sum_(k<K) mean G_k^p >= c_p K^((p+1)/2) for p>1.",
            "Thus universal convergence is incompatible with uniform complete-interval accumulated-gradient powers above one.",
        ],
        external_scope: "None for the new theorem. Only local written packing and fusion-tail results are used; no external validation routine is called.",
        not_proved: [
            "Universal convergence or a positive-integer counterexample.",
            "Unconditional infinite power growth or growth on a particular returned progression.",
            "Failure of uniform first moments, density-weighted gradients, reversed negative drift, bounded E_s, or Q.",
            "Escape or additional-cycle exclusion, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: counts }));
}
