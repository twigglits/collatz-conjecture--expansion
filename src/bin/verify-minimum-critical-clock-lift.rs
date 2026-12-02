//! Audit of a second growing block at a sequence of positive Mersenne sources: the Lean builds
//! of the twelve files behind it, the modular lift checks through index 1024, the ordinary
//! orbit replays of thirteen sources through their guaranteed clock, and the convergence
//! replays of nine sources.
//!
//! Universal integer statements are kernel proofs. Modular tests at very large indices never
//! construct the huge sources. It replaced `verify_minimum_critical_clock_lift.py` and
//! produces the same output.

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-minimum-critical-clock-lift.rs";
const PRIOR: &str = "results/minimum-clock-barrier/verification.json";
const SOURCES: [&str; 12] = [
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
    "lean/MinimumCriticalClockLift.lean",
];
const THEOREMS: [&str; 21] = [
    "scaled_endpoint_buffer",
    "nine_power_top_bit",
    "lift_exponent_spec",
    "block_length_bounds",
    "block_length_log2",
    "second_block_congruence",
    "three_halves",
    "three_halves_safe",
    "odd_endpoint_scale",
    "two_growing_blocks",
    "two_block_clock",
    "source_growth",
    "family_no_descent",
    "family_tail_diagonal",
    "strict_budget_requires_clock",
    "critical_clock_at_source",
    "shifted_critical_power",
    "shifted_critical_no_descent",
    "critical_budget_failure",
    "closed_block_lengths",
    "closed_sources_converge",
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

/// SHA-256 of Python's `hex(n).encode()`.
fn hex_sha256(n: &BigUint) -> String {
    hex(&Sha256::digest(format!("{n:#x}").as_bytes()))
}

#[derive(Serialize, Clone, Default)]
struct Counts {
    lift_residue_checks: u64,
    power_nine_top_bit_checks: u64,
    block_length_bound_checks: u64,
    second_block_modular_checks: u64,
    small_exponent_residues_enumerated: u64,
    small_exponent_full_range_comparisons: u64,
    exact_two_block_arithmetic_cases: u64,
    selected_prefix_time_checks: u64,
    exact_block_endpoint_comparisons: u64,
    selected_prefix_ordinary_steps: u64,
    selected_prefix_sources: u64,
    critical_shift_power_checks: u64,
    selected_convergence_ordinary_steps: u64,
    kernel_witness_replay_steps: u64,
    selected_convergent_sources: u64,
}

#[derive(Serialize)]
struct ModularRow {
    index: u64,
    exponent_k_bits: u64,
    modulus_power_of_two: u64,
    source_bit_length_is_k: bool,
    source_constructed_for_this_modular_check: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    lift_exponent: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    block_length_k: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    block_length_k_hex_sha256: Option<String>,
}

#[derive(Serialize)]
struct Modular {
    indices: [u64; 2],
    selected_rows: Vec<ModularRow>,
    scope: &'static str,
}

/// Modular exponentiation, independent of Lean's full-power quotient.
fn modular_checks(counts: &mut Counts) -> (Vec<(BigUint, BigUint)>, Modular) {
    let (mut exponents, mut selected) = (Vec::new(), Vec::new());
    let mut a = BigUint::zero();
    let (three, nine) = (big(3), big(9));
    for j in 0..=1024u64 {
        let modulus = pow2(j + 3);
        assert!(a < pow2(j));
        assert!(((nine.modpow(&a, &modulus) + 7u32) % &modulus).is_zero());
        counts.lift_residue_checks += 1;
        assert!(nine.modpow(&pow2(j), &(&modulus * 2u32)) == &modulus + 1u32);
        counts.power_nine_top_bit_checks += 1;
        let k = (&a + pow2(j)) * 2u32;
        assert!(pow2(j + 1) <= k && k < pow2(j + 2));
        assert!(k.bits() - 1 == j + 1);
        counts.block_length_bound_checks += 1;
        assert!(((three.modpow(&k, &modulus) + 7u32) % &modulus).is_zero());
        counts.second_block_modular_checks += 1;
        if j <= 16 || [32, 64, 128, 256, 512, 1024].contains(&j) {
            let small = j <= 16;
            selected.push(ModularRow {
                index: j,
                exponent_k_bits: k.bits(),
                modulus_power_of_two: j + 3,
                source_bit_length_is_k: true,
                source_constructed_for_this_modular_check: false,
                lift_exponent: small.then(|| a.to_u64().unwrap()),
                block_length_k: small.then(|| k.to_u64().unwrap()),
                block_length_k_hex_sha256: (!small).then(|| hex_sha256(&k)),
            });
        }
        exponents.push((a.clone(), k));
        if j <= 12 {
            // Enumerate the entire small residue range, rather than repeat the lift.
            let m = 1u64 << (j + 3);
            let (mut value, mut hits) = (1u64, Vec::new());
            for candidate in 0..1u64 << j {
                if (value + 7) % m == 0 {
                    hits.push(candidate);
                }
                value = value * 9 % m;
                counts.small_exponent_residues_enumerated += 1;
            }
            assert!(hits == vec![a.to_u64().unwrap()]);
            counts.small_exponent_full_range_comparisons += 1;
        }
        let double = &modulus * 2u32;
        let top_bit = (nine.modpow(&a, &double) + 7u32) % &double;
        assert!(top_bit.is_zero() || top_bit == modulus);
        if !top_bit.is_zero() {
            a += pow2(j);
        }
    }
    let scope = "Modular arithmetic only at the large indices; no double-exponential source or population is enumerated. Small uniqueness tests cover only the listed finite exponent ranges.";
    (exponents, Modular { indices: [0, 1024], selected_rows: selected, scope })
}

#[derive(Serialize)]
struct PrefixRow {
    index: u64,
    lift_exponent: u64,
    source_bits: u64,
    forced_two_block_ordinary_clock: u64,
    old_guaranteed_clock: u64,
    new_guaranteed_clock: u64,
    clock_gain: u64,
    source_hex_sha256: String,
    guaranteed_tail_mean_at_own_cutoff: u64,
    permitted_floor: String,
}

#[derive(Serialize)]
struct Prefixes {
    indices: [u64; 2],
    rows: Vec<PrefixRow>,
    scope: &'static str,
}

fn prefix_checks(exponents: &[(BigUint, BigUint)], counts: &mut Counts) -> Prefixes {
    let mut rows = Vec::new();
    for j in 2..15u64 {
        let (a, k) = &exponents[j as usize];
        let (a, k) = (a.to_u64().unwrap(), k.to_u64().unwrap());
        let source = pow2(k) - 1u32;
        let numerator = pow(3, k) + 7u32;
        let denominator = pow2(j + 3);
        let (q, remainder) = (&numerator / &denominator, &numerator % &denominator);
        assert!(!q.is_zero() && remainder.is_zero());
        let bridge = (pow2(j) * &q) - 1u32;
        let endpoint = pow(3, j) * &q - 1u32;
        let block_clock = 2 * k + 3 + 2 * j;
        let six = pow(6, k + j);
        let clock = six.bits() - 1;
        let old_clock = pow(6, k).bits() - 1;
        assert!(block_clock <= clock);
        assert!(pow(3, k) - 1u32 == &bridge * 8u32);
        assert!(source <= bridge);
        assert!(pow(3, k + j) * &source <= pow2(k + j + 3) * &endpoint);
        assert!(pow2(clock) <= six && six < pow2(clock + 1));
        assert!((&source + 1u32).bits() - 1 == k);
        counts.exact_two_block_arithmetic_cases += 1;
        let mut checkpoints: HashMap<u64, BigUint> = HashMap::new();
        for i in [0, k / 4, k / 2, 3 * k / 4, k] {
            checkpoints.insert(2 * i, pow2(k - i) * pow(3, i) - 1u32);
        }
        for r in [1, 2, 3] {
            checkpoints.insert(2 * k + r, (pow(3, k) - 1u32) >> r);
        }
        for i in 0..=j {
            checkpoints.insert(2 * k + 3 + 2 * i, pow2(j - i) * pow(3, i) * &q - 1u32);
        }
        let mut value = source.clone();
        let mut minimum = source.clone();
        for t in 0..=clock {
            assert!(minimum == source);
            counts.selected_prefix_time_checks += 1;
            if let Some(expected) = checkpoints.get(&t) {
                assert!(value == *expected);
                counts.exact_block_endpoint_comparisons += 1;
            }
            if t == clock {
                break;
            }
            value = if value.bit(0) { &value * 3u32 + 1u32 } else { value >> 1usize };
            if value < minimum {
                minimum = value.clone();
            }
            counts.selected_prefix_ordinary_steps += 1;
        }
        assert!(value >= source);
        counts.selected_prefix_sources += 1;
        for shift in 0..=j {
            let shifted_clock = old_clock + shift;
            assert!(shifted_clock <= clock);
            assert!(pow2(shifted_clock) <= six);
            counts.critical_shift_power_checks += 1;
        }
        rows.push(PrefixRow {
            index: j,
            lift_exponent: a,
            source_bits: k,
            forced_two_block_ordinary_clock: block_clock,
            old_guaranteed_clock: old_clock,
            new_guaranteed_clock: clock,
            clock_gain: clock - old_clock,
            source_hex_sha256: hex_sha256(&source),
            guaranteed_tail_mean_at_own_cutoff: 1,
            permitted_floor: format!("any H < 2^{k}-1"),
        });
    }
    Prefixes {
        indices: [2, 14],
        rows,
        scope: "These 13 individual positive sources are actually iterated through every ordinary step of the claimed finite clock. The diagonal population consequence uses the kernel sum theorem; the intervals up to these sources are not enumerated.",
    }
}

#[derive(Serialize)]
struct ConvergenceRow {
    index: u64,
    source_bits: u64,
    first_descent: u64,
    first_one: u64,
    peak_bits: u64,
    hitting_one_also_kernel_checked: bool,
}

#[derive(Serialize)]
struct Convergence {
    rows: Vec<ConvergenceRow>,
    scope: &'static str,
}

fn convergence_checks(exponents: &[(BigUint, BigUint)], counts: &mut Counts) -> Convergence {
    let mut rows = Vec::new();
    for j in 2..11u64 {
        let k = exponents[j as usize].1.to_u64().unwrap();
        let source = pow2(k) - 1u32;
        let mut value = source.clone();
        let (mut first_descent, mut first_one) = (None, None);
        let mut peak_bits = source.bits();
        for t in 1..=300000u64 {
            value = if value.bit(0) { &value * 3u32 + 1u32 } else { value >> 1usize };
            peak_bits = peak_bits.max(value.bits());
            if value < source && first_descent.is_none() {
                first_descent = Some(t);
            }
            counts.selected_convergence_ordinary_steps += 1;
            if value.is_one() {
                first_one = Some(t);
                break;
            }
        }
        let first_one = first_one.unwrap();
        let first_descent = first_descent.unwrap();
        assert!(pow(6, k + j).bits() - 1 < first_descent && first_descent < first_one);
        if j == 2 || j == 3 {
            assert!(first_one == if j == 2 { 159 } else { 449 });
            counts.kernel_witness_replay_steps += first_one;
        }
        counts.selected_convergent_sources += 1;
        rows.push(ConvergenceRow {
            index: j,
            source_bits: k,
            first_descent,
            first_one,
            peak_bits,
            hitting_one_also_kernel_checked: j == 2 || j == 3,
        });
    }
    Convergence {
        rows,
        scope: "Selected finite convergence checks only. Two hitting statements are separately kernel checked by reduction; their first-arrival and first-descent minimality are Python checks. No convergence theorem for the infinite family is claimed.",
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
        if stem == "MinimumCriticalClockLift" {
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
            for closed in ["closed_block_lengths", "closed_sources_converge"] {
                let name = format!("{stem}.{closed}");
                assert!(roots.iter().rev().find(|(n, _)| *n == name).unwrap().1.is_empty());
            }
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
    modular_arithmetic: Modular,
    actual_prefixes: Prefixes,
    selected_convergence: Convergence,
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
    largest_replayed_source_bits: u64,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (now.as_secs() as i64, now.subsec_micros());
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
        suffix.push(alphabet[(seed >> 64) as usize % alphabet.len()]);
    }
    let directory = env::temp_dir().join(format!("collatz-critical-clock-lift-{suffix}"));
    fs::DirBuilder::new().mode(0o700).create(&directory).unwrap();
    directory
}

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/minimum-critical-clock-lift");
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
    let (exponents, modular) = modular_checks(&mut counts);
    println!("Modular lifts through index 1024 passed.");
    let prefixes = prefix_checks(&exponents, &mut counts);
    println!("Selected ordinary prefix replays passed.");
    let convergence = convergence_checks(&exponents, &mut counts);
    let largest = prefixes.rows.last().unwrap().source_bits;
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        modular_arithmetic: modular,
        actual_prefixes: prefixes,
        selected_convergence: convergence,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(["docs/MINIMUM-CRITICAL-CLOCK-LIFT.md", PRIOR].map(String::from));
    let mut names: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.iter().map(|n| format!("results/minimum-critical-clock-lift/{n}")));
    let record = Record {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: hashes.len(),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Constructive one-bit lift for powers of nine; block lengths between 2^(j+1) and 2^(j+2); two exact ordinary growing blocks separated by three safe halvings; finite no-descent through 2^T<=6^(K_j+j); diagonal tail-sum lower bound; necessary clock inequality; failure at arbitrarily large cutoffs for every fixed floor and additive shift of the specified integer critical clock; two explicit sources reach one.",
        written_scope: [
            "With gamma=log2(6), the strict budget forces T(N_j)>gamma log2 N_j + gamma log2 log2 N_j - 2 gamma at these cutoffs.",
            "For every fixed real c<gamma and fixed integer L>=0, clocks floor(gamma log2 N+c log2 log2 N)+L fail the strict budget at infinitely many large family cutoffs.",
            "The case c=0 excludes every fixed additive shift at the leading coefficient gamma. Real-logarithm comparison and the asymptotic assembly are written, not additional Lean statements.",
        ],
        external_dependency: "None for the new argument; no claim of mathematical novelty.",
        finite_scope_limit: "Large-index modular tests never construct their enormous sources. Actual orbit replays cover 13 selected sources, not a continuous interval. Nine selected sources reach one in Python; two hitting statements also have axiom-free kernel proofs. No future behavior of a surviving finite prefix is inferred.",
        not_proved: [
            "Unbounded critical-clock tail means, as opposed to a diagonal lower bound of one.",
            "Failure of every leading logarithmic coefficient above gamma, or of the full gamma log-log correction with every additive constant.",
            "A bound for actual global minima or residuals, convergence of the infinite constructed family, a counterexample, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    let summary = Summary {
        status: "passed",
        kernel_roots: THEOREMS.len(),
        counts,
        largest_replayed_source_bits: largest,
    };
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
