//! Audit of the all-index obstruction to a fixed additive prefix-clock correction: the Lean
//! builds of the eleven files behind it, ordinary prefix replays of selected sources through
//! their certified clocks, exact arithmetic for the universal residue families, complete
//! population censuses with an independent source-major replay, and the settling census.
//!
//! Huge population bounds are arithmetic consequences of kernel theorems and are never
//! enumerated. It reproduces the output of the Python script `verify_minimum_clock_barrier.py`.

use num_bigint::BigUint;
use num_traits::One;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-clock-barrier.rs";
const PRIOR: &str = "results/minimum-green-kernel/verification.json";
const SOURCES: [&str; 11] = [
    "CollatzContradiction.lean",
    "CollatzAffine.lean",
    "lean/ClockedMinimum.lean",
    "lean/DensityCountermodel.lean",
    "lean/MinimumTailRigidity.lean",
    "lean/MinimumCapTransport.lean",
    "lean/CensoredProgressionTransport.lean",
    "lean/CutoffDescent.lean",
    "lean/MinimumLinearBoundary.lean",
    "lean/MinimumGreenKernel.lean",
    "lean/MinimumClockBarrier.lean",
];
const THEOREMS: [&str; 30] = [
    "step_halving_bound",
    "prefix_concatenation",
    "halving_buffer",
    "odd_pair",
    "odd_pair_prefix",
    "odd_block",
    "odd_block_with_buffer",
    "paired_power_buffer",
    "five_clock_no_descent",
    "buffer_from_power",
    "exponential_clock_no_descent",
    "sum_length_mono",
    "prefix_plus_term",
    "residue_sum_le",
    "residue_source_sum",
    "residue_tail_budget",
    "strict_dyadic_budget_requires_clock",
    "dyadic_adaptive_clock",
    "adaptive_dyadic_population",
    "adaptive_mean_unbounded",
    "adaptive_budget_failure",
    "adaptive_mean_below_floor",
    "adaptive_mean_nonnegative",
    "adaptive_mean_decreasing",
    "prefix_le_endpoint",
    "prefix_at_global_minimum",
    "adaptive_pointwise_stabilization",
    "adaptive_residual_lower",
    "closed_subset_tail_lower",
    "closed_subset_converges",
];

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

fn pow2(k: u64) -> BigUint {
    BigUint::one() << k
}

fn pow(base: u64, e: u64) -> BigUint {
    big(base).pow(u32::try_from(e).unwrap())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// An arbitrarily large integer, written as a JSON number.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// `[numerator, denominator]` of `Fraction(n, d)`.
fn pair(n: u128, d: u128) -> [u128; 2] {
    let g = gcd(n, d);
    [n / g, d / g]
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

#[derive(Serialize, Clone, Default)]
struct Counts {
    closed_ordinary_even_clock_formula_checks: u64,
    no_descent_prefix_time_checks: u64,
    selected_prefix_ordinary_steps: u64,
    selected_prefix_sources: u64,
    all_index_population_arithmetic_checks: u64,
    necessary_dyadic_clock_threshold_checks: u64,
    population_time_major_steps: u64,
    population_source_major_steps: u64,
    independent_population_minimum_comparisons: u64,
    enumerated_residue_source_checks: u64,
    complete_population_lower_bound_checks: u64,
    kernel_witness_independent_steps: u64,
    fixed_population_settling_steps: u64,
    fixed_cutoff_monotonicity_and_settling_checks: u64,
}

#[derive(Serialize)]
struct PrefixRow {
    odd_prefix_length: u64,
    guaranteed_ordinary_clock: u64,
    quotients: Vec<u64>,
    largest_source_bits: u64,
}

#[derive(Serialize)]
struct Prefixes {
    lengths: Vec<u64>,
    quotients: Vec<u64>,
    selected_rows: Vec<PrefixRow>,
    scope: &'static str,
}

fn prefix_checks(counts: &mut Counts) -> Prefixes {
    let mut rows = Vec::new();
    let lengths: Vec<u64> = (1..=128).chain([256, 512, 1024, 2048, 4096]).collect();
    let quotients: Vec<u64> = (1..=8).chain([15, 31, 63, 127]).collect();
    for &k in &lengths {
        let six = pow(6, k);
        let clock = six.bits() - 1;
        assert!(pow2(clock) <= six && six < pow2(clock + 1));
        for &q in &quotients {
            let source = (pow2(k) * q) - 1u32;
            let mut state = source.clone();
            let mut minimum = source.clone();
            for t in 0..=clock {
                if t <= 2 * k && t % 2 == 0 {
                    let j = t / 2;
                    if k <= 128 || [0, k / 4, k / 2, 3 * k / 4, k].contains(&j) {
                        assert!(state == pow2(k - j) * pow(3, j) * q - 1u32);
                        counts.closed_ordinary_even_clock_formula_checks += 1;
                    }
                }
                assert!(minimum == source);
                counts.no_descent_prefix_time_checks += 1;
                if t == clock {
                    break;
                }
                state = if state.bit(0) { &state * 3u32 + 1u32 } else { state >> 1usize };
                if state < minimum {
                    minimum = state.clone();
                }
                counts.selected_prefix_ordinary_steps += 1;
            }
            counts.selected_prefix_sources += 1;
        }
        if [1, 2, 4, 16, 64, 128, 1024, 4096].contains(&k) {
            rows.push(PrefixRow {
                odd_prefix_length: k,
                guaranteed_ordinary_clock: clock,
                quotients: quotients.clone(),
                largest_source_bits: (pow2(k) * 127u32 - 1u32).bits(),
            });
        }
    }
    Prefixes {
        lengths,
        quotients,
        selected_rows: rows,
        scope: "Every listed source is independently iterated through its certified finite clock. No future convergence is inferred.",
    }
}

#[derive(Serialize)]
struct FamilyRow {
    shift: u64,
    index: u64,
    cutoff_power_of_two: u64,
    period_power_of_two: u64,
    clock: u64,
    number_of_contributing_sources_power_of_two: u64,
    tail_mean_lower_bound: [Big; 2],
    permitted_floor_strictly_below: String,
}

#[derive(Serialize)]
struct Family {
    shifts: Vec<u64>,
    indices: Vec<u64>,
    selected_rows: Vec<FamilyRow>,
    scope: &'static str,
}

fn family_arithmetic(counts: &mut Counts) -> Family {
    let mut rows = Vec::new();
    let shifts: Vec<u64> = (0..33).chain([64, 128, 256, 512, 1024]).collect();
    let indices: Vec<u64> = vec![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];
    for &l in &shifts {
        for &j in &indices {
            let exponent = 5 * j + 2 * l;
            let period_exponent = 4 * j + 2 * l;
            let (m, q) = (pow2(period_exponent), pow2(j));
            let (n, clock) = (pow2(exponent), 10 * j + 5 * l);
            assert!(clock == l + 2 * (n.bits() - 1));
            assert!(&m * &q == n && period_exponent == 2 * (2 * j + l));
            assert!(clock == 5 * (2 * j + l) && pow2(clock) <= pow(6, period_exponent));
            let total = &m * &q * (&q + 1u32) / 2u32 - &q;
            // total / n == (q+1)/2 - 1/m, and that is at least q/2 since m >= 2.
            let numerator = &m * (&q + 1u32) - 2u32;
            assert!(&total * 2u32 * &m == &n * &numerator);
            assert!(numerator >= &m * &q);
            counts.all_index_population_arithmetic_checks += 1;
            if [0, 4, 64, 1024].contains(&l) && [1, 2, 8, 64, 1024].contains(&j) {
                rows.push(FamilyRow {
                    shift: l,
                    index: j,
                    cutoff_power_of_two: exponent,
                    period_power_of_two: period_exponent,
                    clock,
                    number_of_contributing_sources_power_of_two: j,
                    // q/2 is an integer here because j >= 1.
                    tail_mean_lower_bound: [Big(&q / 2u32), Big(BigUint::one())],
                    permitted_floor_strictly_below: format!("2^{period_exponent}-1"),
                });
            }
        }
    }
    for d in 1..=256u64 {
        let six = pow(6, d);
        let clock = six.bits() - 1;
        let period = pow2(d);
        let cutoff = &period * 2u32;
        let subset_sum = (&period - 1u32) + (&cutoff - 1u32);
        assert!(subset_sum >= cutoff && pow2(clock) <= six && six < pow2(clock + 1));
        counts.necessary_dyadic_clock_threshold_checks += 1;
    }
    Family {
        shifts,
        indices,
        selected_rows: rows,
        scope: "Exact integer arithmetic for universally kernel-proved residue families; enormous intervals are not enumerated.",
    }
}

fn collatz(value: u128) -> u128 {
    if value & 1 == 1 {
        value.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow")
    } else {
        value / 2
    }
}

#[derive(Serialize)]
struct PopulationRow {
    floor: u64,
    shift: u64,
    index: u64,
    cutoff: u64,
    clock: u64,
    residue_sources: Vec<u64>,
    residue_tail_sum: u64,
    complete_tail_sum: u128,
    complete_tail_mean: [u128; 2],
    class_mean: [u128; 2],
    kernel_lower_bound: [u128; 2],
}

#[derive(Serialize)]
struct Populations {
    maximum_actual_source: u64,
    retained_clocks: Vec<u64>,
    rows: Vec<PopulationRow>,
    scope: &'static str,
}

fn population_checks(counts: &mut Counts) -> Populations {
    let mut parameters: Vec<(u64, u64)> = Vec::new();
    for l in 0..4 {
        for j in [1, 2] {
            parameters.push((l, j));
        }
    }
    parameters.extend([(0, 3), (1, 3)]);
    let mut configurations = Vec::new();
    for h in [1u64, 64, 1024] {
        for &(l, j) in &parameters {
            if h < (1u64 << (4 * j + 2 * l)) - 1 {
                configurations.push((h, l, j));
            }
        }
    }
    let maximum = configurations.iter().map(|&(_, l, j)| 1u64 << (5 * j + 2 * l)).max().unwrap();
    let mut clocks: Vec<u64> = configurations.iter().map(|&(_, l, j)| 10 * j + 5 * l).collect();
    clocks.sort();
    clocks.dedup();
    let last = *clocks.last().unwrap();
    let size = usize::try_from(maximum).unwrap() + 1;
    let mut states: Vec<u128> = (0..size as u128).collect();
    let mut minima = states.clone();
    let mut snapshots: Vec<Option<Vec<u128>>> = vec![None; usize::try_from(last).unwrap() + 1];
    for t in 1..=last {
        for n in 1..size {
            let value = collatz(states[n]);
            states[n] = value;
            minima[n] = minima[n].min(value);
            counts.population_time_major_steps += 1;
        }
        if clocks.contains(&t) {
            snapshots[usize::try_from(t).unwrap()] = Some(minima.clone());
        }
    }
    for n in 1..size {
        let mut value = n as u128;
        let mut minimum = value;
        for t in 1..=last {
            value = collatz(value);
            minimum = minimum.min(value);
            counts.population_source_major_steps += 1;
            if let Some(snapshot) = &snapshots[usize::try_from(t).unwrap()] {
                assert!(minimum == snapshot[n]);
                counts.independent_population_minimum_comparisons += 1;
            }
        }
    }
    let mut rows = Vec::new();
    for &(h, l, j) in &configurations {
        let exponent = 5 * j + 2 * l;
        let (n, m, q, clock) = (1u64 << exponent, 1u64 << (4 * j + 2 * l), 1u64 << j, 10 * j + 5 * l);
        let snapshot = snapshots[usize::try_from(clock).unwrap()].as_ref().unwrap();
        let sources: Vec<u64> = (1..=q).map(|b| m * b - 1).collect();
        for &source in &sources {
            assert!(h < source && source < n && snapshot[source as usize] == u128::from(source));
            counts.enumerated_residue_source_checks += 1;
        }
        let subtotal: u64 = sources.iter().sum();
        assert!(subtotal == m * q * (q + 1) / 2 - q);
        let total: u128 = snapshot[1..=n as usize].iter().filter(|&&v| v > u128::from(h)).sum();
        assert!(total >= u128::from(subtotal) && total * 2 >= u128::from(q) * u128::from(n));
        counts.complete_population_lower_bound_checks += 1;
        rows.push(PopulationRow {
            floor: h,
            shift: l,
            index: j,
            cutoff: n,
            clock,
            residue_sources: sources,
            residue_tail_sum: subtotal,
            complete_tail_sum: total,
            complete_tail_mean: pair(total, u128::from(n)),
            class_mean: pair(u128::from(subtotal), u128::from(n)),
            kernel_lower_bound: pair(u128::from(q), 2),
        });
    }
    Populations {
        maximum_actual_source: maximum,
        retained_clocks: clocks,
        rows,
        scope: "Complete actual prefix-minimum censuses and independent source-major replay, separate from the all-index symbolic proof.",
    }
}

#[derive(Serialize)]
struct Certified {
    source: u64,
    first_one_clock: u64,
    trajectory: Vec<u64>,
    prefix_minimum_at_20: u64,
}

#[derive(Serialize)]
struct ProfileEntry {
    shift: u64,
    clock: u64,
    tail_mean: [u128; 2],
}

#[derive(Serialize)]
struct SettlingRow {
    floor: u64,
    cutoff: u64,
    profile: Vec<ProfileEntry>,
}

#[derive(Serialize)]
struct Settling {
    four_kernel_certified_sources: Vec<Certified>,
    certified_subset_sum: u64,
    complete_settling_population: u64,
    maximum_first_one_clock: u64,
    first_one_clocks: Vec<u64>,
    rows: Vec<SettlingRow>,
    scope: &'static str,
}

fn stabilization_checks(counts: &mut Counts) -> Settling {
    let sources = [255u64, 511, 767, 1023];
    let expected_times = [47u64, 61, 59, 62];
    let mut certified = Vec::new();
    for (&n, &expected) in sources.iter().zip(&expected_times) {
        let (mut value, mut minimum) = (u128::from(n), u128::from(n));
        let mut trajectory = vec![n];
        for t in 1..=expected {
            value = collatz(value);
            trajectory.push(u64::try_from(value).unwrap());
            minimum = minimum.min(value);
            if t <= 20 {
                assert!(minimum == u128::from(n));
            }
            assert!(value != 1 || t == expected);
            counts.kernel_witness_independent_steps += 1;
        }
        assert!(value == 1);
        certified.push(Certified { source: n, first_one_clock: expected, trajectory, prefix_minimum_at_20: n });
    }
    assert!(sources.iter().sum::<u64>() == 2556);
    // A small complete convergent population illustrates fixed-cutoff settling.
    let shifts = [0u64, 4, 16, 32, 64, 128, 256];
    let cutoffs = [32u64, 128, 512, 1024];
    let mut query_clocks: Vec<u64> = Vec::new();
    for &l in &shifts {
        for &n in &cutoffs {
            query_clocks.push(l + 2 * (u64::from(64 - n.leading_zeros()) - 1));
        }
    }
    query_clocks.sort();
    query_clocks.dedup();
    let last = *query_clocks.last().unwrap();
    let mut retained: Vec<Option<Vec<u128>>> = vec![None; usize::try_from(last).unwrap() + 1];
    for &t in &query_clocks {
        retained[usize::try_from(t).unwrap()] = Some(vec![0; 1025]);
    }
    let mut arrivals = Vec::new();
    for n in 1..1025usize {
        let mut value = n as u128;
        let mut minimum = value;
        let mut first = if n == 1 { Some(0u64) } else { None };
        for t in 1..=last {
            value = collatz(value);
            minimum = minimum.min(value);
            if value == 1 && first.is_none() {
                first = Some(t);
            }
            if let Some(slot) = &mut retained[usize::try_from(t).unwrap()] {
                slot[n] = minimum;
            }
            counts.fixed_population_settling_steps += 1;
        }
        arrivals.push(first.unwrap());
    }
    let mut rows = Vec::new();
    for h in [1u64, 64] {
        for &n in &cutoffs {
            let mut previous: Option<u128> = None;
            let mut profile = Vec::new();
            for &l in &shifts {
                let t = l + 2 * (u64::from(64 - n.leading_zeros()) - 1);
                let slot = retained[usize::try_from(t).unwrap()].as_ref().unwrap();
                let sum: u128 = slot[1..=n as usize].iter().filter(|&&v| v > u128::from(h)).sum();
                // Every mean has the same denominator n, so sums compare like means.
                assert!(previous.is_none_or(|p| sum <= p));
                if l == 256 {
                    assert!(sum == 0);
                }
                profile.push(ProfileEntry { shift: l, clock: t, tail_mean: pair(sum, u128::from(n)) });
                previous = Some(sum);
                counts.fixed_cutoff_monotonicity_and_settling_checks += 1;
            }
            rows.push(SettlingRow { floor: h, cutoff: n, profile });
        }
    }
    Settling {
        four_kernel_certified_sources: certified,
        certified_subset_sum: 2556,
        complete_settling_population: 1024,
        maximum_first_one_clock: *arrivals.iter().max().unwrap(),
        first_one_clocks: arrivals,
        rows,
        scope: "Four hitting statements are also kernel checked. The larger complete settling census is Python evidence only, not a new kernel interval certificate.",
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
        if stem == "MinimumClockBarrier" {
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
    prefixes: Prefixes,
    family_arithmetic: Family,
    complete_populations: Populations,
    fixed_cutoff_settling: Settling,
}

#[derive(Serialize)]
struct Record {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: usize,
    finite_replay_counts: Counts,
    kernel_scope: &'static str,
    written_scope: [&'static str; 3],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    counts: Counts,
    maximum_complete_source: u64,
    complete_settling_maximum_first_one: u64,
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
    let directory = env::temp_dir().join(format!("collatz-clock-barrier-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-clock-barrier");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{path}");
    }
    println!("Authenticated prior files: {}", hashes.len());
    let directory = temp_directory();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counts::default();
    let prefixes = prefix_checks(&mut counts);
    let arithmetic = family_arithmetic(&mut counts);
    println!("Selected finite prefixes and all-index population arithmetic passed.");
    let populations = population_checks(&mut counts);
    println!("Complete population census and independent replay passed.");
    let settling = stabilization_checks(&mut counts);
    let maximum = populations.maximum_actual_source;
    let maximum_first_one = settling.maximum_first_one_clock;
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        prefixes,
        family_arithmetic: arithmetic,
        complete_populations: populations,
        fixed_cutoff_settling: settling,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(["docs/MINIMUM-CLOCK-BARRIER.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-clock-barrier/{n}")));
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: hashes.len(),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Exact ordinary all-odd blocks and halving buffers; all-quotient no-descent prefixes under 2^T<=6^K; residue-population sums; a necessary dyadic clock lower bound for the strict budget; unbounded adaptive prefix means at every fixed additive shift; failure of that prescribed budget; pointwise eventual stabilization; conditional finite residual lower bound; four convergent sources supporting a closed tail-sum obstruction.",
        written_scope: [
            "For every 0<c<log2(6) and fixed L,H, clocks floor(c*log2 N)+L give tail means growing at least as a positive power along dyadic cutoffs.",
            "Combining the prior elementary majorant and Green-kernel argument gives unbounded expected signed and positive residual occupation for each adaptive prefix profile.",
            "Under full Collatz the global tail mean is zero at H>=1, so the pointwise settling cannot be upgraded to uniform convergence for these prefix clocks.",
        ],
        external_dependency: "None for the new proof. No claim of novelty for the elementary growing-block mechanism.",
        finite_scope_limit: "Huge population bounds use universal kernel implications plus exact arithmetic, not enormous interval enumeration. The complete Python census and the four kernel hitting examples are reported separately. No finite surviving prefix is called a divergent orbit.",
        not_proved: [
            "Failure of a global-minimum residual estimate.",
            "Failure of all logarithmic clock coefficients or all cutoff-dependent clocks.",
            "A counterexample, uniform integrability of actual minima, vanishing nonconvergent mass, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = Summary {
        status: "passed",
        kernel_roots: THEOREMS.len(),
        counts,
        maximum_complete_source: maximum,
        complete_settling_maximum_first_one: maximum_first_one,
    };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
