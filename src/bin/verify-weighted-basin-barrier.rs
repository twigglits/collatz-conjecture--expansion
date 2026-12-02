//! Exact finite replay of the backward-closure contraction obstruction. Universal inverse
//! geometry and the convergent family are Lean checked; the infinite weighted analysis and the
//! all-parameter cofinite construction are written arguments. The finite examples here are
//! independent checks, not a proof of contraction or its failure for actual survivor horizons.
//!
//! Reproduces the output of the Python script `verify_weighted_basin_barrier.py`, which it replaces.

#[path = "../weighted_survivors.rs"]
mod weighted_survivors;

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};
use weighted_survivors::{SCALE, infinite_totals, weight_floor};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-weighted-basin-barrier.rs";
const SHARED_PATH: &str = "src/weighted_survivors.rs";
const OUT_DIR: &str = "results/weighted-basin-barrier";

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn step(n: u64) -> u64 {
    if n % 2 == 1 { n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") / 2 } else { n / 2 }
}

fn big_step(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u8 + 1u8) >> 1usize } else { n >> 1usize }
}

/// Python's `a / b` for positive integers: the correctly rounded `f64`, formatted as `repr` does
/// for values in [1e-4, 1).
struct Share(f64);

fn divide(a: u128, b: u128) -> Share {
    assert!(a > 0 && b > 0);
    let (a, b) = (BigUint::from(a), BigUint::from(b));
    let mut s = 64 - i64::try_from(a.bits()).unwrap() + i64::try_from(b.bits()).unwrap();
    let quotient = |s: i64| {
        let shift = usize::try_from(s).expect("a nonnegative shift");
        let numerator = &a << shift;
        (&numerator / &b, &numerator % &b)
    };
    let (mut q, mut r) = quotient(s);
    if q.bits() == 65 {
        s -= 1;
        (q, r) = quotient(s);
    }
    assert!(q.bits() == 64);
    let q = u64::try_from(q).unwrap();
    let (low, mut mantissa) = (q & 0x7ff, q >> 11);
    if low > 0x400 || (low == 0x400 && (r != BigUint::from(0u8) || mantissa % 2 == 1)) {
        mantissa += 1;
    }
    let exponent = i32::try_from(11 - s).unwrap();
    Share(f64::from(u32::try_from(mantissa >> 32).unwrap()) * 4294967296.0 * 2f64.powi(exponent)
        + f64::from(u32::try_from(mantissa & 0xffff_ffff).unwrap()) * 2f64.powi(exponent))
}

impl Serialize for Share {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        assert!((1e-4..1.0).contains(&self.0), "outside the range where Rust and Python print alike");
        serde_json::Number::from_str(&format!("{}", self.0)).unwrap().serialize(serializer)
    }
}

/// The scaled integer interval `[lo, lo + count]` for a set of starts.
fn interval(values: &BTreeSet<u64>) -> [u128; 2] {
    let lo: u128 = values.iter().map(|&n| weight_floor(u128::from(n))).sum();
    [lo, lo + u128::try_from(values.len()).unwrap()]
}

fn predecessors(values: &BTreeSet<u64>, floor: u64) -> BTreeSet<u64> {
    let mut result = BTreeSet::new();
    for &y in values {
        result.insert(2 * y);
        if y % 3 == 2 {
            let odd = (2 * y - 1) / 3;
            if odd > floor {
                result.insert(odd);
            }
        }
    }
    assert!(result.iter().all(|&n| n > floor));
    result
}

#[derive(Serialize)]
struct Family {
    #[serde(rename = "K")]
    k: u32,
    power_target_exponent: u64,
    source_bits: u64,
    divisibility_remainder: u8,
    shortcut_hitting_certificate: u64,
    full_certificate_replayed: bool,
    certificate_is_first_arrival: Option<bool>,
    source_sha256_hexadecimal: String,
}

fn check_family() -> Vec<Family> {
    let mut records = Vec::new();
    for k in 1..=12u32 {
        let a = 3u64.pow(k - 1);
        let b = BigUint::from(1u8) << usize::try_from(a).unwrap();
        let three_k = BigUint::from(3u8).pow(k);
        let (q, rem) = ((&b + 1u8) / &three_k, (&b + 1u8) % &three_k);
        assert!(rem == BigUint::from(0u8) && q > BigUint::from(0u8));
        let two_k = BigUint::from(1u8) << usize::try_from(k).unwrap();
        let x = &two_k * &q - 1u8;
        assert!(&three_k * &x <= &two_k * &b);
        let mut n = x.clone();
        for j in 0..k {
            let expected = (BigUint::from(1u8) << usize::try_from(k - j).unwrap()) * BigUint::from(3u8).pow(j) * &q - 1u8;
            assert!(n == expected && n.bit(0));
            n = big_step(&n);
        }
        assert!(n == b);
        let full = k <= 10;
        if full {
            // Replaying the known power-of-two suffix uses actual shortcut steps.
            for _ in 0..a {
                assert!(n > BigUint::from(1u8) && !n.bit(0));
                n = big_step(&n);
            }
            assert!(n == BigUint::from(1u8));
        }
        records.push(Family {
            k,
            power_target_exponent: a,
            source_bits: x.bits(),
            divisibility_remainder: 0,
            shortcut_hitting_certificate: u64::from(k) + a,
            full_certificate_replayed: full,
            certificate_is_first_arrival: if full { Some(k >= 2) } else { None },
            source_sha256_hexadecimal: hex(&Sha256::digest(format!("0x{x:x}").as_bytes())),
        });
    }
    assert!(1000u128.pow(2) * 2u128.pow(27) < 7u128.pow(2) * 3u128.pow(27));
    assert!(2000u128 * 2u128.pow(15) < 7 * 3u128.pow(15));
    records
}

/// 0 unknown, 1 absorbed before either target, 2 retained (including cycles).
fn classify(floor: u64, root: u64, cutoff: u64) -> (Vec<u8>, u64) {
    let size = usize::try_from(cutoff).unwrap();
    let mut labels = vec![0u8; size];
    for n in 1..=usize::try_from(floor).unwrap() {
        labels[n] = 1;
    }
    labels[usize::try_from(root).unwrap()] = 2;
    let mut trapped_cycles = 0;
    for n in floor + 1..cutoff {
        if labels[usize::try_from(n).unwrap()] != 0 {
            continue;
        }
        let (mut path, mut visiting) = (Vec::new(), BTreeSet::new());
        let mut x = n;
        while x < cutoff && labels[usize::try_from(x).unwrap()] == 0 && !visiting.contains(&x) {
            path.push(x);
            visiting.insert(x);
            x = step(x);
        }
        let label = if x >= cutoff {
            2
        } else if labels[usize::try_from(x).unwrap()] != 0 {
            labels[usize::try_from(x).unwrap()]
        } else {
            trapped_cycles += 1;
            2
        };
        for x in path {
            labels[usize::try_from(x).unwrap()] = label;
        }
    }
    assert!(labels[1..].iter().all(|&l| l == 1 || l == 2));
    (labels, trapped_cycles)
}

#[derive(Serialize)]
struct Trajectory {
    start: String,
    first_one_time: u64,
    first_floor64_time: Option<u64>,
    peak: String,
    fuel_exhausted: bool,
}

#[derive(Serialize)]
struct Witness {
    #[serde(rename = "K")]
    k: u32,
    q: u32,
    exact_power_inequality_passed: bool,
    convergent_trajectories: Vec<Trajectory>,
    huge_cofinite_complement_enumerated: bool,
}

fn check_profile_witness() -> Witness {
    let source = (BigUint::from(1u8) << 64usize) * 66u8 - 1u8;
    let target = BigUint::from(3u8).pow(64) * 66u8 - 1u8;
    assert!(&source.pow(9) * 16u8 < target.pow(6));
    let mut records = Vec::new();
    for (n, expected) in [(source, 560u64), (target, 496)] {
        let (mut x, mut t, mut peak, mut floor_time) = (n.clone(), 0u64, n.clone(), None);
        while x != BigUint::from(1u8) && t < 10000 {
            if x <= BigUint::from(64u8) && floor_time.is_none() {
                floor_time = Some(t);
            }
            x = big_step(&x);
            t += 1;
            peak = peak.max(x.clone());
        }
        assert!(x == BigUint::from(1u8) && t == expected);
        records.push(Trajectory {
            start: n.to_string(),
            first_one_time: t,
            first_floor64_time: floor_time,
            peak: peak.to_string(),
            fuel_exhausted: false,
        });
    }
    Witness {
        k: 64,
        q: 66,
        exact_power_inequality_passed: true,
        convergent_trajectories: records,
        huge_cofinite_complement_enumerated: false,
    }
}

#[derive(Serialize)]
struct Case {
    floor: u64,
    root: u64,
    cutoff: u64,
    removed_count: usize,
    removed_sha256_decimal_lines: String,
    every_removed_start_directly_replayed: bool,
    longest_removed_hitting_time: u64,
    trapped_cycles_retained: u64,
    mass_scaled_interval: [u128; 2],
    exit_count: usize,
    loss_layer_counts: Vec<usize>,
    loss_layer_scaled_intervals: Vec<[u128; 2]>,
    one_step_retained_fraction_interval: [[u128; 2]; 2],
    one_step_retained_display_only: [Share; 2],
    direct_loss_layer_checks: u64,
}

fn check_cofinite(floor: u64, root: u64, cutoff: u64, zeta: (u128, u128)) -> Case {
    assert!(1 <= floor && floor < root && root < cutoff && root & (root - 1) == 0 && root >= 4);
    let (labels, cycles) = classify(floor, root, cutoff);
    let member = |n: u64| n > floor && (n >= cutoff || labels[usize::try_from(n).unwrap()] == 2);
    let pulled = |mut n: u64, depth: u32| {
        for _ in 0..depth {
            if n <= floor {
                return false;
            }
            n = step(n);
        }
        member(n)
    };

    let removed: Vec<u64> = (1..cutoff).filter(|&n| labels[usize::try_from(n).unwrap()] == 1).collect();
    let mut longest = 0;
    // This forward replay is separate from the memoized finite-state classifier.
    for &n in &removed {
        let (mut x, mut t) = (n, 0u64);
        while x > floor {
            assert!(x < cutoff && x != root);
            assert!(t < cutoff, "absorption not established {floor} {root} {cutoff} {n}");
            x = step(x);
            t += 1;
        }
        longest = longest.max(t);
    }
    assert!(longest <= cutoff);

    let mut exits = BTreeSet::new();
    for n in 1..2 * cutoff {
        let (here, after) = (member(n), pulled(n, 1));
        assert!(!after || here);
        if here && !after {
            exits.insert(n);
            assert!(n == root || (cutoff <= n && n < 2 * cutoff && n % 2 == 0));
        }
    }
    assert!(exits.contains(&root));
    // Above this checked range U(n)>=n/2>=cutoff, so there are no further exits.
    let [rem_lo, rem_hi] = interval(&removed.iter().copied().collect());
    let mass = [
        zeta.0.checked_sub(rem_hi).expect("positive"),
        zeta.1.checked_sub(rem_lo).expect("positive"),
    ];
    assert!(0 < mass[0] && mass[0] <= mass[1]);

    let mut layers = vec![exits.clone()];
    let mut occupied = exits.clone();
    for _ in 0..4 {
        let new = predecessors(layers.last().unwrap(), floor);
        assert!(new.is_disjoint(&occupied));
        assert!(new.iter().all(|&n| member(n)));
        occupied.extend(new.iter().copied());
        layers.push(new);
    }
    let weights: Vec<[u128; 2]> = layers.iter().map(interval).collect();
    for j in 1..weights.len() {
        // Gamma_(3/2)<4; this checks a deliberately loose integer bound.
        let bound = 4u128.pow(u32::try_from(j).unwrap()).checked_mul(weights[0][0]).expect("no overflow");
        assert!(weights[j][1] < bound);
    }

    // Direct membership checks of the loss-layer identity, independently of BFS.
    let mut layer_checks = 0u64;
    for (k, r) in [(0usize, 1usize), (0, 2), (2, 2)] {
        let lost: BTreeSet<u64> = layers[k..k + r].iter().flatten().copied().collect();
        let sample_max = (2u64.pow(u32::try_from(k + r).unwrap()) * cutoff).min(32768);
        let mut samples: BTreeSet<u64> = (1..sample_max).collect();
        samples.extend(lost.iter().copied());
        let (k, r) = (u32::try_from(k).unwrap(), u32::try_from(r).unwrap());
        for &n in &samples {
            assert!((pulled(n, k) && !pulled(n, k + r)) == lost.contains(&n));
            layer_checks += 1;
        }
    }

    let [loss_lo, loss_hi] = weights[0];
    assert!(loss_hi < mass[0]);
    let ratio = [[mass[0] - loss_hi, mass[0]], [mass[1] - loss_lo, mass[1]]];
    let mut digest = Sha256::new();
    for n in &removed {
        digest.update(format!("{n}\n").as_bytes());
    }
    Case {
        floor,
        root,
        cutoff,
        removed_count: removed.len(),
        removed_sha256_decimal_lines: hex(&digest.finalize()),
        every_removed_start_directly_replayed: true,
        longest_removed_hitting_time: longest,
        trapped_cycles_retained: cycles,
        mass_scaled_interval: mass,
        exit_count: exits.len(),
        loss_layer_counts: layers.iter().map(BTreeSet::len).collect(),
        loss_layer_scaled_intervals: weights,
        one_step_retained_fraction_interval: ratio,
        one_step_retained_display_only: [divide(ratio[0][0], ratio[0][1]), divide(ratio[1][0], ratio[1][1])],
        direct_loss_layer_checks: layer_checks,
    }
}

#[derive(Serialize, Clone)]
struct Build {
    source: String,
    command: Vec<String>,
    returncode: i32,
    log: String,
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir(prefix: &str) -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("{prefix}{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean() -> Vec<Build> {
    let mut records = Vec::new();
    let directory = temp_dir("collatz-weighted-basin-");
    for source in [
        "CollatzContradiction.lean",
        "CollatzGrowth.lean",
        "lean/WeightedSurvivors.lean",
        "lean/WeightedBasinBarrier.lean",
    ] {
        let name = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let object = directory.0.join(format!("{name}.olean"));
        let command: Vec<String> = ["lean", "-o", &object.display().to_string(), source].map(str::to_owned).to_vec();
        // Standard error is merged into standard output, as the Python did.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        let log = format!("{OUT_DIR}/{name}.log");
        fs::write(root(&log), &text).unwrap();
        let returncode = result.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["sorryAx", "ofReduceBool", "warning:"].iter().any(|s| text.contains(s)));
        records.push(Build { source: source.to_owned(), command, returncode, log });
        println!("Lean passed: {source}");
    }
    records
}

/// The map of digests, in order of insertion.
struct Digests(Vec<(String, String)>);

impl Serialize for Digests {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

#[derive(Serialize)]
struct Replay {
    scale: String,
    exponent: &'static str,
    family: Vec<Family>,
    cofinite_cases: Vec<Case>,
    power_profile_witness: Witness,
    total_removed_start_replays_with_repetitions: usize,
    total_direct_loss_layer_checks_with_repetitions: u64,
    new_collatz_counterexample: bool,
    actual_survivor_contraction_refuted: bool,
}

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 8],
    python_scope: [&'static str; 6],
    written_scope: [&'static str; 5],
    not_proved: [&'static str; 3],
    lean_version: String,
    builds: Vec<Build>,
    sha256: Digests,
}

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
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem / 60 % 60, rem % 60)
}

fn main() {
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let builds = build_lean();
    let family = check_family();
    let profile_witness = check_profile_witness();
    let (zeta, _) = infinite_totals();
    let mut parameters: Vec<(u64, u64, u64)> = Vec::new();
    parameters.extend([512, 2048, 8192, 32768].map(|r| (64, 128, r)));
    parameters.extend([2048, 8192, 32768].map(|r| (64, 512, r)));
    parameters.extend([64, 256, 1024].map(|r| (2, 8, r)));
    parameters.extend([128, 1024].map(|r| (16, 32, r)));
    let mut cases = Vec::new();
    for (h, b, r) in parameters {
        let row = check_cofinite(h, b, r, zeta);
        assert!(row.trapped_cycles_retained == 0, "Positive cycle detected: audit before reporting conjecture status {h} {b} {r}");
        println!("H={h} b={b} R={r}: removed={} exits={} all finite checks passed", row.removed_count, row.exit_count);
        cases.push(row);
    }
    let replay = Replay {
        scale: SCALE.to_string(),
        exponent: "3/2",
        family,
        total_removed_start_replays_with_repetitions: cases.iter().map(|r| r.removed_count).sum(),
        total_direct_loss_layer_checks_with_repetitions: cases.iter().map(|r| r.direct_loss_layer_checks).sum(),
        cofinite_cases: cases,
        power_profile_witness: profile_witness,
        new_collatz_counterexample: false,
        actual_survivor_contraction_refuted: false,
    };
    fs::write(root(&format!("{OUT_DIR}/replay.json")), pretty(&replay) + "\n").unwrap();
    // The Python script listed itself and its import here; in Rust these are this file and the shared module.
    let mut files: Vec<String> = [
        "lean/WeightedBasinBarrier.lean",
        "lean/WeightedSurvivors.lean",
        "CollatzContradiction.lean",
        "CollatzGrowth.lean",
        SELF_PATH,
        SHARED_PATH,
        "docs/WEIGHTED-BASIN-BARRIER.md",
        "results/weighted-basin-barrier/replay.json",
    ]
    .map(str::to_owned)
    .to_vec();
    files.extend(builds.iter().map(|b| b.log.clone()));
    let sha256 = files
        .iter()
        .map(|f| {
            let bytes = fs::read(root(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
            (f.clone(), hex(&Sha256::digest(bytes)))
        })
        .collect();
    let lean = Command::new("lean").arg("--version").output().unwrap();
    assert!(lean.status.success(), "lean --version failed");
    let record = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel_scope: [
            "exact single exit for any nonreturning root basin",
            "convergence of every member of a convergent root basin",
            "power-of-two convergence and nonreturn above two",
            "all-index divisibility 3^(k+1) divides 2^(3^k)+1",
            "all-index rising path to a power of two, convergence, and source/target inequality",
            "K9 concrete parameters, convergence, basin boundary, and ratio arithmetic",
            "rational comparisons for the 0.993 obstructions",
            "finite 3/2 power-profile witness arithmetic and convergence",
        ],
        python_scope: [
            "12 family arithmetic checks; first 10 full trajectory certificates replayed",
            "12 moderate cofinite constructions",
            "independent absorption check for every removed start in each construction",
            "complete finite exits, disjoint inverse loss layers, and direct membership checks",
            "directed rational mass bounds using existing written integral tails",
            "first arrivals and peaks for the two power-profile witness starts",
        ],
        written_scope: [
            "weighted basin mass identity and no uniform one-step contraction",
            "cofinite extension with finite absorbed complement",
            "fixed-block obstruction after any fixed survival history",
            "bounds for the infinite weighted transfer operator",
            "no uniform power loss bound below exponent log_2(3) on this class of populations",
        ],
        not_proved: [
            "failure of contraction for the actual S_k at a new horizon",
            "the needed infinitely recurrent contraction for the actual S_k",
            "a complete proof or disproof of Collatz",
        ],
        lean_version: String::from_utf8(lean.stdout).unwrap().trim().to_owned(),
        builds,
        sha256: Digests(sha256),
    };
    fs::write(root(&format!("{OUT_DIR}/verification.json")), pretty(&record) + "\n").unwrap();
    println!("Verified the closure obstruction. Collatz and actual survivor contraction remain unresolved.");
}
