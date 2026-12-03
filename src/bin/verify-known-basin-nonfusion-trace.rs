//! Finite verification for the known-basin nonfusion trace obstruction: a census of the binary
//! parents up to 2^16 whose two children never fuse, with exact all-future Green sums and harmonic
//! enclosures, exact inverse nonfusion traces at 1 and 2 through clock 32, five prior records
//! authenticated, the completed external predecessor-density replay re-checked, and a fresh Lean
//! build. It reproduces the output of the Python script `verify_known_basin_nonfusion_trace.py`.

#[path = "../known_basin_nonfusion_trace.rs"]
mod known_basin_nonfusion_trace;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use known_basin_nonfusion_trace::first_arrivals;
use num_bigint::{BigInt, BigUint};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-known-basin-nonfusion-trace.rs";
const OUT_DIR: &str = "results/known-basin-nonfusion-trace";
const SOURCE: &str = "lean/KnownBasinNonfusionTrace.lean";
/// `SOURCES` of `verify_dyadic_coalescence_defects.py` (imported there as `GRADE_SOURCES`), then `SOURCE`.
const SOURCES: [&str; 8] = [
    "CollatzPacking.lean", "CollatzContradiction.lean", "lean/FirstPassagePacking.lean",
    "lean/FinitePathPacking.lean", "lean/EqualWeightFibres.lean", "lean/CoalescenceGrades.lean",
    "lean/DyadicCoalescenceDefects.lean", SOURCE,
];
const THEOREMS: [&str; 8] = [
    "known_double", "same_grade_mate", "unmarked_known_step", "unmarked_known_chain",
    "defect_even_known", "defect_never_fused", "grade_detects_defect", "linear_green_identity",
];
const PRIOR: [&str; 5] = [
    "results/dyadic-coalescence-defects/verification.json",
    "results/weighted-dissipation/verification.json",
    "results/harmonic-return-trace/verification.json",
    "results/annulus-time-budgets/verification.json",
    "results/lower-return-clock-moments/verification.json",
];
const PRECISION_BITS: usize = 80;
const AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// An integer written to JSON with all its digits.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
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

/// `[value.numerator, value.denominator]`
fn ratio(value: &Fraction) -> [J; 2] {
    [J(value.numerator().clone()), J(value.denominator().clone())]
}

fn frac(numerator: &BigUint, denominator: &BigUint) -> Fraction {
    Fraction::new(BigInt::from(numerator.clone()), BigInt::from(denominator.clone()))
}

fn step(n: u64) -> u64 {
    if n & 1 == 1 { n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { n / 2 }
}

/// `direct(n, t)`: the point after `t` clocks and the number of odd points visited.
fn direct(mut n: u64, t: u32) -> (u64, u64) {
    let mut a = 0;
    for _ in 0..t {
        a += n & 1;
        n = step(n);
    }
    (n, a)
}

fn pow3(a: u64) -> BigUint {
    BigUint::from(3u32).pow(u32::try_from(a).expect("small"))
}

#[derive(Serialize)]
struct Enclosure {
    lower: [J; 2],
    upper: [J; 2],
}

#[derive(Serialize)]
struct Row {
    level: u32,
    parent_interval: [u64; 2],
    known_basin_defective_parents: u64,
    defective_fraction: [J; 2],
    harmonic_mass_enclosure: Enclosure,
    complete_target_one_subseries: [J; 2],
    complete_target_two_subseries: [J; 2],
    cumulative_target_one_subseries: [J; 2],
}

#[derive(Serialize)]
struct Finite {
    maximum_certified_endpoint: u64,
    rows: Vec<Row>,
    minimum_first_hit_weight_on_selected_parents: [J; 2],
    scope: &'static str,
}

fn census(counts: &mut Counter) -> (Finite, HashSet<u64>) {
    let maximum: u64 = 1 << 17;
    let memo = first_arrivals(maximum, counts);
    let max_clock = (1..maximum / 2).map(|n| memo[&(2 * n)].0).max().unwrap();
    let max_clock_shift = usize::try_from(max_clock).expect("small");
    let denominator = BigUint::from(1u32) << max_clock_shift;
    let precision = BigUint::from(1u32) << PRECISION_BITS;
    let mut rows = Vec::new();
    let mut bounds = Vec::new();
    let mut defective = HashSet::new();
    let mut cumulative_green = BigUint::from(0u32);
    let mut minimum_weight = Fraction::one();
    for k in 0..16u32 {
        let (lo, hi) = (1u64 << k, 1u64 << (k + 1));
        let (mut bad, mut harmonic_lo, mut harmonic_hi, mut green) =
            (0u64, BigUint::from(0u32), BigUint::from(0u32), BigUint::from(0u32));
        for n in lo..hi {
            let (tn, an) = memo[&n];
            let (tx, ax) = memo[&(2 * n)];
            let (ty, ay) = memo[&(2 * n + 1)];
            assert!((tx, ax) == (tn + 1, an));
            let signed = |v: u64| i64::try_from(v).expect("small");
            let is_bad = signed(ty) - 2 * signed(ay) != signed(tn) - 2 * signed(an) + 1;

            // Independently follow both endpoints to the known cycle.
            let (mut x, mut y, mut a, mut b) = (2 * n, 2 * n + 1, 0u64, 0u64);
            let (mut p, mut clock) = (BigUint::from(1u32), 0u64);
            let mut ever_balanced = false;
            let mut sums = [BigUint::from(0u32), BigUint::from(0u32)];
            let terminal = tx.max(ty);
            loop {
                ever_balanced |= x == y && a == b;
                for target in [1u64, 2] {
                    let s = &mut sums[usize::try_from(target - 1).unwrap()];
                    *s <<= 1usize;
                    if x == target {
                        *s += &p;
                    }
                }
                if clock == terminal {
                    break;
                }
                let (px, py) = (x & 1, y & 1);
                a += px;
                b += py;
                if px == 1 {
                    p *= 3u32;
                }
                x = step(x);
                y = step(y);
                clock += 1;
                counts.add("independent_paired_steps", 1);
            }
            assert!((x == 1 || x == 2) && (y == 1 || y == 2));
            assert!(ever_balanced == !is_bad);
            assert!((x == y && a == b) == !is_bad);
            counts.add("grade_vs_direct_pair_classifications", 1);

            // Complete the linear coefficient Green sums by the exact ratio 3/4 every two clocks.
            let tail_factors: (u32, u32) = if x == 1 { (3, 6) } else { (2, 3) };
            let complete_one = &sums[0] + &p * tail_factors.0;
            let complete_two = &sums[1] + &p * tail_factors.1;
            let expected_one = (pow3(ax) * 4u32) << usize::try_from(terminal - tx).expect("small");
            assert!(complete_one == expected_one);
            assert!(complete_two == &expected_one * 2u32);
            counts.add("exact_all_future_source_green_identities", 2);

            if is_bad {
                bad += 1;
                defective.insert(n);
                let divisor = BigUint::from(n);
                let (q, rem) = (&precision / &divisor, &precision % &divisor);
                harmonic_hi += &q + u32::from(rem != BigUint::from(0u32));
                harmonic_lo += q;
                green += (pow3(ax) * 4u32) << usize::try_from(max_clock - tx).expect("small");
                let weight = frac(&(BigUint::from(n) * pow3(an)), &(BigUint::from(1u32) << usize::try_from(tn).expect("small")));
                if weight < minimum_weight {
                    minimum_weight = weight;
                }
            }
        }
        assert!(&harmonic_lo * hi >= BigUint::from(bad) * &precision);
        assert!(&harmonic_hi * lo <= BigUint::from(bad) * &precision + BigUint::from(lo) * bad);
        cumulative_green += &green;
        let lower = frac(&harmonic_lo, &precision);
        let upper = frac(&harmonic_hi, &precision);
        rows.push(Row {
            level: k,
            parent_interval: [lo, hi],
            known_basin_defective_parents: bad,
            defective_fraction: ratio(&Fraction::new(bad, lo)),
            harmonic_mass_enclosure: Enclosure { lower: ratio(&lower), upper: ratio(&upper) },
            complete_target_one_subseries: ratio(&frac(&green, &denominator)),
            complete_target_two_subseries: ratio(&frac(&(&green * 2u32), &denominator)),
            cumulative_target_one_subseries: ratio(&frac(&cumulative_green, &denominator)),
        });
        bounds.push((lower, upper));
        counts.add("harmonic_band_lower_bounds", 1);
        println!("Known-basin defect band passed: {k} defective parents: {bad}");
    }

    // Independent exact harmonic sums for the initial small bands.
    for (k, (lower, upper)) in bounds.iter().enumerate().take(8) {
        let (lo, hi) = (1u64 << k, 1u64 << (k + 1));
        let actual: Fraction = (lo..hi).filter(|n| defective.contains(n)).map(|n| Fraction::new(1, n)).sum();
        assert!(*lower <= actual && actual <= *upper);
        counts.add("independent_exact_harmonic_sums", 1);
    }

    let finite = Finite {
        maximum_certified_endpoint: maximum,
        rows,
        minimum_first_hit_weight_on_selected_parents: ratio(&minimum_weight),
        scope: "Finite source sets, every future visit certified by exact cycle tails. No asymptotic inference.",
    };
    (finite, defective)
}

#[derive(Serialize)]
struct TargetRow {
    #[serde(rename = "H")]
    h: u32,
    last_layer_sources: usize,
    #[serde(rename = "Z_H")]
    z_h: [J; 2],
    #[serde(rename = "even_source_Z_H")]
    even_source_z_h: [J; 2],
    #[serde(rename = "finite_census_defect_subseries_through_H")]
    finite_census_defect_subseries_through_h: [J; 2],
}

#[derive(Serialize)]
struct Trace {
    target: u64,
    rows: Vec<TargetRow>,
}

fn inverse_traces(counts: &mut Counter, defective: &HashSet<u64>) -> Vec<Trace> {
    let mut rows = Vec::new();
    for target in [1u64, 2] {
        let mut layer: HashMap<u64, u64> = HashMap::from([(target, 0)]);
        let (mut cumulative, mut even_cumulative, mut marked_cumulative) =
            (Fraction::zero(), Fraction::zero(), Fraction::zero());
        let mut target_rows = Vec::new();
        for t in 0..33u32 {
            let (mut z, mut ze, mut zd) = (0u128, 0u128, 0u128);
            for (&m, &a) in &layer {
                assert!(direct(m, t) == (target, a));
                let (y, b) = direct(m + 1, t);
                let nonfused = (y, b) != (target, a);
                let weight = 3u128.pow(u32::try_from(a).expect("small"));
                if nonfused {
                    z += weight;
                    if m % 2 == 0 {
                        ze += weight;
                        if defective.contains(&(m / 2)) {
                            zd += weight;
                        }
                    }
                } else if m % 2 == 0 {
                    assert!(!defective.contains(&(m / 2)));
                }
                assert!(m <= (1u64 << t) * target);
                counts.add("inverse_source_forward_and_mask_checks", 1);
            }
            assert!(zd <= ze && ze <= z);
            if t <= 8 {
                let mut brute = HashMap::new();
                for m in 1..=(1u64 << t) * target {
                    let (x, a) = direct(m, t);
                    if x == target {
                        brute.insert(m, a);
                    }
                }
                assert!(brute == layer);
                counts.add("independent_exhaustive_inverse_layers", 1);
            }
            let scale = BigInt::from(1u32) << usize::try_from(t).unwrap();
            cumulative += Fraction::new(BigInt::from(z), scale.clone());
            even_cumulative += Fraction::new(BigInt::from(ze), scale.clone());
            marked_cumulative += Fraction::new(BigInt::from(zd), scale);
            if [0, 1, 2, 4, 8, 12, 16, 20, 24, 28, 32].contains(&t) {
                target_rows.push(TargetRow {
                    h: t,
                    last_layer_sources: layer.len(),
                    z_h: ratio(&cumulative),
                    even_source_z_h: ratio(&even_cumulative),
                    finite_census_defect_subseries_through_h: ratio(&marked_cumulative),
                });
            }
            if t == 32 {
                break;
            }
            let mut next: HashMap<u64, u64> = HashMap::new();
            for (&n, &a) in &layer {
                assert!(!next.contains_key(&(2 * n)));
                next.insert(2 * n, a);
                if n % 3 == 2 {
                    let m = (2 * n - 1) / 3;
                    assert!(m > 0 && m & 1 == 1 && step(m) == n && !next.contains_key(&m));
                    next.insert(m, a + 1);
                }
            }
            layer = next;
        }
        rows.push(Trace { target, rows: target_rows });
        println!("Exact inverse nonfusion trace passed: target {target} through clock 32");
    }

    for j in 0..129u32 {
        let mut numerator = BigUint::from(0u32);
        for i in 0..j {
            numerator += BigUint::from(3u32).pow(i) * BigUint::from(4u32).pow(j - 1 - i);
        }
        assert!(numerator + BigUint::from(3u32).pow(j) == BigUint::from(4u32).pow(j));
        counts.add("independent_finite_green_sums", 1);
    }
    rows
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix="collatz-known-basin-trace-")`.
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
    let path = env::temp_dir().join(format!("collatz-known-basin-trace-{suffix}"));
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
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("KnownBasinNonfusionTrace.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (name, axioms) in &roots {
                assert!(
                    axioms.split(',').map(str::trim).filter(|a| !a.is_empty()).all(|a| AXIOMS.contains(&a)),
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

#[derive(Serialize)]
struct External {
    reused_completed_replay: bool,
    retained_project_object_hashes_revalidated: u64,
    retained_project_build_log_hashes_revalidated: u64,
    recorded_source_hashes_matched_to_retained_archive_inventory: u64,
    live_project_source_hashes_revalidated: u64,
    temporary_project_source_files_missing: u64,
    new_external_source_replay: bool,
    full_third_party_source_rebuild: bool,
    premise_used: &'static str,
    natural_passage_or_density_one_premise_used: bool,
}

fn read_json(path: &Path) -> Value {
    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

fn text<'a>(value: &'a Value) -> &'a str {
    value.as_str().expect("a string")
}

/// Reuse the completed replay, distinguishing retained objects from sources. Its absence of
/// the old temporary source tree is recorded explicitly.
fn validate_external_replay() -> External {
    let record = read_json(&root("results/predecessor-density-review/verification.json"));
    let archive = read_json(&root("results/predecessor-density-review/archive-authentication.json"));
    let builds = record["builds"].as_array().expect("builds");
    assert!(record["status"] == "passed" && record["modules_total"].as_u64() == Some(389));
    assert!(builds.len() == 389 && record["axiom_lines"].as_array().expect("axiom_lines").len() == 3);
    assert!(archive["status"] == "passed_archive_and_assembled_source_identity");
    assert!(archive["assembly_sha256"] == record["assembly_sha256"]);
    let mut inventory: HashMap<&str, &Value> = HashMap::new();
    for row in archive["files"].as_array().expect("files") {
        inventory.insert(text(&row["path"]), &row["sha256"]);
    }
    assert!(*inventory["lake-manifest.json"] == record["lake_manifest_sha256"]);
    let (mut sources_present, mut sources_missing) = (0u64, 0u64);
    for build in builds {
        let command: Vec<&str> = build["command"].as_array().expect("command").iter().map(text).collect();
        let source_name = *command.last().unwrap();
        assert!(*inventory[source_name] == build["source_sha256"]);
        let source = Path::new(text(&record["assembled"])).join(source_name);
        if source.exists() {
            assert!(build["source_sha256"] == digest(&source).as_str());
            sources_present += 1;
        } else {
            sources_missing += 1;
        }
        let at = command.iter().position(|c| *c == "-o").expect("-o");
        let obj = Path::new(command[at + 1]);
        assert!(build["olean_sha256"] == digest(obj).as_str(), "{}", obj.display());
        assert!(build["log_sha256"] == digest(&root(text(&build["log"]))).as_str(), "{}", build["log"]);
        assert!(build["returncode"].as_i64() == Some(0));
    }
    for line in record["axiom_lines"].as_array().expect("axiom_lines") {
        let line = text(line);
        assert!(!line.contains("sorryAx") && !line.contains("ofReduceBool"));
        // `re.search(r"depends on axioms: \[([^\]]*)\]", line)`
        let found = line.find("depends on axioms: [").and_then(|at| {
            let inner = &line[at + "depends on axioms: [".len()..];
            inner.find(']').map(|k| &inner[..k])
        });
        let inner = found.expect("axiom list");
        assert!(inner.split(',').map(str::trim).all(|a| AXIOMS.contains(&a)));
    }
    External {
        reused_completed_replay: true,
        retained_project_object_hashes_revalidated: 389,
        retained_project_build_log_hashes_revalidated: 389,
        recorded_source_hashes_matched_to_retained_archive_inventory: 389,
        live_project_source_hashes_revalidated: sources_present,
        temporary_project_source_files_missing: sources_missing,
        new_external_source_replay: false,
        full_third_party_source_rebuild: false,
        premise_used: "Positive lower natural density of predecessors of 1 only.",
        natural_passage_or_density_one_premise_used: false,
    }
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
    finite_source_census: Finite,
    finite_inverse_traces: Vec<Trace>,
    counts: Counter,
    harmonic_enclosure_precision: J,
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
    external_input: External,
    finite_scope: Counter,
    floating_scope: &'static str,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 4],
    not_proved: [&'static str; 3],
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
        let prior = read_json(&root(name));
        assert!(prior["status"] == "passed", "{name}");
        let hashes = prior["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let external = validate_external_replay();
    println!("Authenticated prior local records and completed external PLD replay.");
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    let (finite, defective) = census(&mut counts);
    let traces = inverse_traces(&mut counts, &defective);
    let replay = Replay {
        finite_source_census: finite,
        finite_inverse_traces: traces,
        counts: counts.clone(),
        harmonic_enclosure_precision: J(BigInt::from(1u32) << PRECISION_BITS),
        infinite_scope: "None. Divergence uses the written measure and packing argument and external PLD.",
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([
        SELF_PATH, "src/bin/verify-dyadic-coalescence-defects.rs",
        "docs/KNOWN-BASIN-NONFUSION-TRACE.md", "docs/FINITE-PATH-PACKING.md",
        "docs/WEIGHTED-DISSIPATION.md", "docs/DYADIC-COALESCENCE-DEFECTS.md",
        "docs/HARMONIC-RETURN-TRACE.md",
    ].map(str::to_owned));
    files.extend(PRIOR.map(str::to_owned));
    files.extend([
        "results/predecessor-density-review/verification.json",
        "results/predecessor-density-review/archive-authentication.json",
        "results/known-basin-nonfusion-trace/replay.json",
    ].map(str::to_owned));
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
        external_input: external,
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        kernel_scope: [
            "Unmarked binary tails from a known visit stay balanced and in the known basin.",
            "Defective parents have known even children and never-balanced adjacent pairs.",
            "Grade classification given both arrivals, and the finite linear Green identity.",
        ],
        written_scope: [
            "Known-basin defective parents have divergent harmonic mass, using external PLD at one.",
            "Simple-path packing gives a uniform positive first-hit weight.",
            "The full nonfusion integer Green traces at 1 and 2 diverge even on the selected known-basin even sources.",
            "The prior square-root upper bound remains compatible with this divergence.",
        ],
        not_proved: [
            "Divergence or finiteness of either selected equal-count return trace.",
            "A quantitative lower growth rate in clock H, or the critical discount range.",
            "An actual-gradient power estimate, Q, escape or other-cycle exclusion, or Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: counts }));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_walks_the_shortcut_map() {
        assert_eq!(direct(27, 70), (1, 41));
        assert_eq!(direct(3, 2), (8, 2));
        assert_eq!(direct(1, 3), (2, 2));
    }

    #[test]
    fn axiom_blocks_find_roots() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nx\n";
        assert_eq!(axiom_blocks(text), [
            ("A.b".to_owned(), "propext, Quot.sound".to_owned()),
            ("A.c".to_owned(), String::new()),
        ]);
    }

    #[test]
    fn ratio_is_reduced() {
        let r = ratio(&Fraction::new(6, 8));
        assert_eq!((r[0].0.to_string(), r[1].0.to_string()), ("3".to_owned(), "4".to_owned()));
    }
}
