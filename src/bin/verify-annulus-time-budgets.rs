//! Exact all-future-time costs on finite Collatz source annuli: every sampled pair is checked to
//! enter {1,2} and its remaining infinite cost is a geometric series of ratio 9/16 (annuli,
//! returned intervals, the known-cycle inverse spine), after authenticating five prior records,
//! with a fresh Lean build. It reproduces the output of the Python script
//! `verify_annulus_time_budgets.py`.

#[path = "../annulus_time_budgets.rs"]
mod annulus_time_budgets;

use annulus_time_budgets::{PRECISION, complete_pair};
use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-annulus-time-budgets.rs";
const OUT_DIR: &str = "results/annulus-time-budgets";
const SOURCE: &str = "lean/AnnulusTimeBudgets.lean";
const SPINE_SOURCE: &str = "lean/BinaryConePredecessors.lean";
const SOURCES: [&str; 7] = [
    "CollatzAffine.lean", "lean/CoalescenceTail.lean", "lean/EscapeWeightRefinements.lean", SOURCE,
    "lean/InverseFibreGrowth.lean", "lean/UniformInverseBranching.lean", SPINE_SOURCE,
];
const THEOREMS: [&str; 6] = [
    "cycle_step", "cycle_two_steps", "cycle_continuation", "cycle_count_comparison",
    "cycle_weight_data", "quadratic_geometric_identity",
];
const SPINE_THEOREMS: [&str; 6] = [
    "child_error", "spine_facts", "spine_recurrence", "spine_upper", "spine_lower", "binary_cone_closed",
];
const PRIOR: [&str; 5] = [
    "results/reversal-persistence/verification.json",
    "results/coalescence-energy-caps/verification.json",
    "results/escape-weight-refinements/verification.json",
    "results/binary-image-energy/verification.json",
    "results/uniform-inverse-branching/verification.json",
];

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

fn big(v: u64) -> BigInt {
    BigInt::from(v)
}

/// `pair(x)`: numerator and denominator of the reduced fraction.
fn pair(x: &Fraction) -> [J; 2] {
    [j(x.numerator().clone()), j(x.denominator().clone())]
}

#[derive(Serialize)]
struct Enclosure {
    lower: [J; 2],
    upper: [J; 2],
}

fn display_precision() -> BigInt {
    BigInt::one() << 64usize
}

/// `enclosure(lo, hi, denominator)` for non-negative arguments.
fn enclosure(lo: &BigInt, hi: &BigInt, denominator: &BigInt) -> Enclosure {
    let dp = display_precision();
    let lower = lo * &dp / denominator;
    let upper = (hi * &dp + denominator - 1) / denominator;
    Enclosure { lower: pair(&Fraction::new(lower, dp.clone())), upper: pair(&Fraction::new(upper, dp)) }
}

fn direct(n: &BigInt, t: u64) -> (BigInt, u64) {
    let (mut n, mut a) = (n.clone(), 0);
    for _ in 0..t {
        a += u64::from(n.bit(0));
        n = if n.bit(0) { (&n * 3u32 + 1u32) >> 1usize } else { &n >> 1usize };
    }
    (n, a)
}

fn moments(bounds: &[[BigInt; 2]]) -> OrderedMap<Enclosure> {
    let mut result = OrderedMap::new();
    for p in [1u32, 2, 4, 8, 12] {
        let lo: BigInt = bounds.iter().map(|x| x[0].pow(p)).sum();
        let hi: BigInt = bounds.iter().map(|x| x[1].pow(p)).sum();
        let den = BigInt::from(bounds.len()) * BigInt::from(PRECISION).pow(p);
        result.insert(&p.to_string(), enclosure(&lo, &hi, &den));
    }
    result
}

#[derive(Serialize)]
struct AnnulusRow {
    level: u64,
    source_interval: [J; 2],
    latest_certified_tail_clock: usize,
    all_time_energy: Enclosure,
    all_time_reversed_negative: Enclosure,
    all_time_parent_loss: Enclosure,
    unhalved_cell_energy_moments: OrderedMap<Enclosure>,
}

#[derive(Serialize)]
struct FullWitness {
    level: u64,
    source: u64,
    tail_clock: usize,
    energy: [J; 2],
    reversed_negative: [J; 2],
}

#[derive(Serialize)]
struct Annuli {
    rows: Vec<AnnulusRow>,
    full_rational_witnesses: Vec<FullWitness>,
    scope: &'static str,
}

fn annuli(counts: &mut Counter) -> Annuli {
    let (mut rows, mut witnesses) = (Vec::new(), Vec::new());
    for k in 0..15u64 {
        let size = 1u64 << k;
        let zero2 = || [BigInt::zero(), BigInt::zero()];
        let (mut energy, mut negative, mut charge) = (zero2(), zero2(), zero2());
        let (mut cell_energy, mut tail_clock) = (Vec::new(), 0usize);
        for n in size..2 * size {
            let exact = [1, 37, 21845].contains(&n);
            let (bn, scale) = (big(n), big(size));
            let cell = complete_pair(&bn, &(&bn * 3u32 + 2u32), &scale, usize::try_from(k).unwrap(), 1, counts, exact);
            let (dx, da) = direct(&bn, k);
            let (dy, db) = direct(&(&bn * 3u32 + 2u32), k);
            assert!(cell.first_data == (dx, dy, da, db + 1));
            for (target, source) in [(&mut energy, &cell.energy), (&mut negative, &cell.negative), (&mut charge, &cell.charge)] {
                target[0] += &source[0];
                target[1] += &source[1];
            }
            cell_energy.push(cell.energy.clone());
            tail_clock = tail_clock.max(cell.tail_clock);
            if let Some(values) = &cell.exact {
                witnesses.push(FullWitness {
                    level: k,
                    source: n,
                    tail_clock: cell.tail_clock,
                    energy: pair(&values.energy),
                    reversed_negative: pair(&values.reversed_negative),
                });
            }
        }
        let divisor = BigInt::from(2 * size) * BigInt::from(PRECISION);
        assert!(energy[1] < &divisor * 4);
        assert!(&negative[1] * 4 < &divisor * 5);
        assert!(negative[1] <= charge[0]);
        if k == 13 {
            assert!(negative[0] > divisor);
        }
        counts.add("finite_all_time_annulus_bounds", 3);
        rows.push(AnnulusRow {
            level: k,
            source_interval: [j(size), j(2 * size)],
            latest_certified_tail_clock: tail_clock,
            all_time_energy: enclosure(&energy[0], &energy[1], &divisor),
            all_time_reversed_negative: enclosure(&negative[0], &negative[1], &divisor),
            all_time_parent_loss: enclosure(&charge[0], &charge[1], &divisor),
            unhalved_cell_energy_moments: moments(&cell_energy),
        });
        let display = |s: &[BigInt; 2]| {
            python_float::repr(Fraction::new(&s[0] + &s[1], BigInt::from(2) * &divisor).to_f64())
        };
        println!("Exact all-time annulus passed: {k} energy/display {} negative/display {}", display(&energy), display(&negative));
    }
    Annuli {
        rows,
        full_rational_witnesses: witnesses,
        scope: "All future offsets, but only the fifteen listed finite source annuli.",
    }
}

#[derive(Serialize)]
struct ReturnedRow {
    #[serde(rename = "L")]
    l: u64,
    source_annulus: [J; 2],
    returned_interval: [J; 2],
    progression_size: u64,
    first_future_clock: u64,
    latest_certified_tail_clock: usize,
    interval_moments: OrderedMap<Enclosure>,
    progression_moments: OrderedMap<Enclosure>,
}

#[derive(Serialize)]
struct Returned {
    rows: Vec<ReturnedRow>,
    scope: &'static str,
}

fn returned_intervals(counts: &mut Counter) -> Returned {
    let mut rows = Vec::new();
    for l in [0u64, 2, 4, 6, 8, 10] {
        let (qq, m) = (1u64 << l, 9 * (1u64 << l));
        let (mut all_values, mut selected): (Vec<[BigInt; 2]>, Vec<[BigInt; 2]>) = (Vec::new(), Vec::new());
        let mut max_tail = 0usize;
        // The actual interval associated with r=48 mod64, not a binary period.
        for x in m + 8..2 * m + 8 {
            let (bx, bm) = (big(x), big(m));
            let cell = complete_pair(&bx, &(&bx - 1u32), &bm, usize::try_from(l).unwrap(), 0, counts, false);
            all_values.push(cell.energy.clone());
            max_tail = max_tail.max(cell.tail_clock);
            if x % 9 == 8 {
                let q = (x - 8) / 9;
                assert!(qq <= q && q < 2 * qq);
                selected.push(cell.energy);
                let start = big(32 * q + 24);
                let (xx, a) = direct(&start, l + 5);
                let (yy, b) = direct(&(&start * 3u32 + 2u32), l + 5);
                let (rx, ra) = direct(&bx, l);
                let (ry, rb) = direct(&(&bx - 1u32), l);
                assert!(xx == rx && yy == ry && a == ra + 2 && b + 1 == rb + 2);
                counts.add("actual_returned_source_transport_checks", 1);
            }
        }
        assert!(all_values.len() == usize::try_from(m).unwrap() && selected.len() == usize::try_from(qq).unwrap());
        // Multiplication by the column 9*1_(x=8 mod9) exactly gives the progression mean.
        for p in [1u32, 2, 4, 8, 12] {
            for side in 0..2 {
                let weighted: BigInt = (m + 8..2 * m + 8)
                    .zip(&all_values)
                    .filter(|(x, _)| x % 9 == 8)
                    .map(|(_, v)| BigInt::from(9) * v[side].pow(p))
                    .sum();
                let total: BigInt = selected.iter().map(|v| v[side].pow(p)).sum();
                assert!(big(qq) * weighted == big(m) * total);
                counts.add("exact_progression_interval_pairings", 1);
            }
        }
        rows.push(ReturnedRow {
            l,
            source_annulus: [j(64 * qq), j(128 * qq)],
            returned_interval: [j(m + 8), j(2 * m + 8)],
            progression_size: qq,
            first_future_clock: l,
            latest_certified_tail_clock: max_tail,
            interval_moments: moments(&all_values),
            progression_moments: moments(&selected),
        });
        println!("Exact all-time returned interval passed: {l}");
    }
    Returned {
        rows,
        scope: "Actual r=48 return progressions and containing intervals; full future sums after clock L. No uniform-in-L power bound is inferred.",
    }
}

#[derive(Serialize)]
struct SpineRow {
    index: u64,
    source_bits: u64,
    known_cycle_clock: u64,
    normalized_source: Enclosure,
}

#[derive(Serialize)]
struct ConeWitness {
    prefix: u64,
    spine_index: u64,
    binary_shift: u64,
}

#[derive(Serialize)]
struct Spine {
    first_complete_prefix_coverage: u64,
    largest_checked_index: u64,
    rows: Vec<SpineRow>,
    binary_cone_witnesses: Vec<ConeWitness>,
    scope: &'static str,
}

fn inverse_spine(counts: &mut Counter) -> Spine {
    let offsets = |r: u32| match r {
        1 => 16u32, 2 => 32, 4 => 80, 5 => 104, 7 => 148, 8 => 160,
        _ => panic!("KeyError: {r}"),
    };
    let (mut value, mut three, mut sixtyfour) = (BigInt::one(), BigInt::one(), BigInt::one());
    let mut witnesses: BTreeMap<u64, ConeWitness> = BTreeMap::new();
    let mut rows = Vec::new();
    let mut covered_at: Option<u64> = None;
    let mut last = 0u64;
    for jj in 0..8193u64 {
        last = jj;
        assert!(value > BigInt::zero() && &value % 3u32 != BigInt::zero());
        assert!(
            &sixtyfour * 29 + &three * 32 <= &three * 61 * &value && &three * 61 * &value <= &sixtyfour * 61
        );
        counts.add("exact_inverse_spine_mass_bounds", 1);
        let bits = value.bits();
        for length in 1..=bits.min(10) {
            let shift = bits - length;
            let prefix = &value >> usize::try_from(shift).unwrap();
            let low = &prefix << usize::try_from(shift).unwrap();
            let high = (&prefix + 1u32) << usize::try_from(shift).unwrap();
            assert!(low <= value && value < high);
            let key = u64::try_from(prefix).unwrap();
            if !witnesses.contains_key(&key) {
                witnesses.insert(key, ConeWitness { prefix: key, spine_index: jj, binary_shift: shift });
                counts.add("certified_binary_cone_witnesses", 1);
            }
        }
        if witnesses.len() == 1023 && covered_at.is_none() {
            covered_at = Some(jj);
        }
        if jj <= 64 || [128, 256, 512].contains(&jj) {
            assert!(direct(&value, 6 * jj) == (BigInt::one(), jj));
            counts.add("independent_full_spine_trajectories", 1);
        }
        if [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512].contains(&jj) {
            let numerator = &three * &value;
            rows.push(SpineRow {
                index: jj,
                source_bits: bits,
                known_cycle_clock: 6 * jj,
                normalized_source: enclosure(&numerator, &numerator, &sixtyfour),
            });
        }
        if covered_at.is_some() && jj >= 512 {
            assert!(witnesses.keys().copied().eq(1..1024));
            break;
        }
        let residue = u32::try_from(&value % 9u32).unwrap();
        let next = BigInt::from(192) * (&value / 9u32) + offsets(residue);
        let error = &value * 64 - &next * 3;
        assert!(BigInt::from(4) <= error && error <= BigInt::from(32));
        assert!(direct(&next, 6) == (value.clone(), 1));
        counts.add("independent_six_step_spine_links", 1);
        value = next;
        three *= 3;
        sixtyfour *= 64;
    }
    let covered_at = covered_at.expect("prefixes covered");
    println!("Known-cycle inverse spine covers all binary prefixes 1..1023 by index: {covered_at}");
    Spine {
        first_complete_prefix_coverage: covered_at,
        largest_checked_index: last,
        rows,
        binary_cone_witnesses: witnesses.into_values().collect(),
        scope: "Exact finite cone witnesses and orbit links. Density in every binary cone is the separate written irrational-rotation argument, not extrapolation.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-annulus-time-')`.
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
    let path = env::temp_dir().join(format!("collatz-annulus-time-{suffix}"));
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
    let audits: [(&str, &str, &[&str]); 2] =
        [(SOURCE, "AnnulusTimeBudgets", &THEOREMS), (SPINE_SOURCE, "BinaryConePredecessors", &SPINE_THEOREMS)];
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
        if let Some((_, namespace, theorems)) = audits.iter().find(|a| a.0 == source) {
            let roots = axiom_blocks(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = theorems.iter().map(|t| format!("{namespace}.{t}")).collect();
            assert!(roots.len() == theorems.len());
            assert!(names == wanted.iter().map(String::as_str).collect());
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
    annuli: Annuli,
    returned_intervals: Returned,
    inverse_spine: Spine,
    precision_denominator: J,
    counts: Counter,
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 5],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = OrderedMap::new();
    for prior in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(prior)).unwrap()).unwrap();
        if record.get("status").is_some() {
            assert!(record["status"] == "passed");
        } else {
            assert!(record["replay_summary"]["all_checks_passed"] == true);
            assert!(record["commands"].as_array().unwrap().iter().all(|c| c["returncode"] == 0));
        }
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{prior} {path}");
        }
        authenticated.insert(prior, hashes.len());
    }
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    let annuli = annuli(&mut counts);
    let returned_intervals = returned_intervals(&mut counts);
    let inverse_spine = inverse_spine(&mut counts);
    let replay = Replay {
        annuli,
        returned_intervals,
        inverse_spine,
        precision_denominator: j(PRECISION),
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([SELF_PATH, "docs/ANNULUS-TIME-BUDGETS.md", "docs/ESCAPE-WEIGHT-REFINEMENTS.md", "docs/ORDERED-WEIGHT-DRIFT.md"].map(str::to_owned));
    files.extend(PRIOR.map(str::to_owned));
    files.push("results/annulus-time-budgets/replay.json".to_owned());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for path in &files {
        sha256.insert(path, digest(&root(path)));
    }
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len() + SPINE_THEOREMS.len(),
        builds,
        prior_hashes_validated: authenticated,
        kernel_scope: [
            "Known-cycle closure and arbitrary even-step continuation.",
            "Periodic count comparison, two-step weight data, and the finite geometric identity.",
            "A convergent inverse spine with bounded affine errors, two-sided normalized growth bounds, and propagation of binary-child closure through every finite binary cone.",
        ],
        written_scope: [
            "Quadratic costs of a pair that has reached the known cycle have exact two-phase tails with ratio 9/16.",
            "The inverse spine has dense binary significands and meets every binary cone, by its normalized positive limit and irrational rotation.",
            "Sublinear reversed-drift time sums separately at every fixed source level would force nondecreasing limiting refinements, limiting energy at most 1/2, and zero limiting weights through the known-cycle binary-cone intersection.",
            "A bounded lower Cesaro mean of the all-time annulus energy budgets would give a bounded Cesaro subsequence of actual offset energy.",
            "The analogous averaged reversed-drift budget would also suffice, using the summable ordered contribution.",
        ],
        finite_scope: counts,
        floating_scope: "Approximate console displays only; all verification decisions are integer or rational.",
        external_scope: "No external density or mixing theorem is needed for the qualitative temporal criterion. It uses the explicit inverse spine and the prior written weight/packing characterization. Irrational rotation and infinite limits remain written analysis.",
        not_proved: [
            "Sublinear temporal reversed drift at every source level, any uniform all-annulus time budget, or a uniform complementary power norm.",
            "Unbounded power norms or failure of a direct density-gradient pairing.",
            "A bounded-energy subsequence, escape exclusion, other-cycle exclusion, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("PASS: exact all-time costs on finite annuli; the uniform budget and Collatz remain unresolved.");
}
