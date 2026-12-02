//! Exact finite checks for weighted Collatz survivor mass, with rigorous tails: 37 complete
//! inverse cones through depth 36, integer square-root enclosures with analytic integral tails,
//! independent direct forward checks and base hitting times, and fresh Lean builds. The tail
//! inequalities are proved in docs/WEIGHTED-SURVIVORS.md, not in Lean. No finite run establishes
//! the all-time contraction premise.
//!
//! Reproduces the output of the Python script `verify_weighted_survivors.py`, which it replaces.

#[path = "../weighted_survivors.rs"]
mod weighted_survivors;

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};
use weighted_survivors::{ODD_ENDPOINT, SCALE, TAIL_CUTOFF, infinite_totals, weight_floor};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-weighted-survivors.rs";
const OUT_DIR: &str = "results/weighted-survivors";
const FLOOR: u64 = 64;
const DEPTH: u32 = 36;

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn step(n: u128) -> u128 {
    if n % 2 == 1 { (n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow")) / 2 } else { n / 2 }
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

/// Separate forward simulation checks exact first entry, without caching.
fn check_forward(cone: &HashMap<u64, u32>, samples: impl Iterator<Item = u64>) -> u64 {
    let mut checked = 0;
    for n in samples {
        let mut x = u128::from(n);
        let mut first = None;
        for j in 0..=DEPTH {
            if x <= u128::from(FLOOR) {
                first = Some(j);
                break;
            }
            x = step(x);
        }
        assert!(first == cone.get(&n).copied(), "{n}: {first:?} {:?}", cone.get(&n));
        checked += 1;
    }
    checked
}

#[derive(Serialize)]
struct Row {
    k: u32,
    cone_count: usize,
    frontier_count: usize,
    frontier_sha256_sorted_decimal_lines: String,
    mass_scaled_interval: [u128; 2],
    eligible_mass_scaled_interval: [u128; 2],
    share_lower_fraction: [u128; 2],
    share_upper_fraction: [u128; 2],
    share_display_only: [Share; 2],
    #[serde(skip_serializing_if = "Option::is_none")]
    next_mass_ratio_interval: Option<[[u128; 2]; 2]>,
}

#[derive(Serialize)]
struct Replay {
    floor: u64,
    exponent: &'static str,
    depth: u32,
    eligible_endpoint_minimum: u128,
    scale: String,
    tail_cutoff: u128,
    zeta_scaled_interval: [u128; 2],
    eligible_progression_scaled_interval: [u128; 2],
    rows: Vec<Row>,
    base_first_hitting_times: Vec<u32>,
    direct_forward_checks: u64,
    direct_forward_interval: [u64; 2],
    additional_direct_forward_samples: usize,
    no_claim_beyond_depth: u32,
    all_time_contraction_proved: bool,
}

fn finite_replay() -> Replay {
    let (zeta, progression) = infinite_totals();
    let mut cone: HashMap<u64, u32> = (1..=FLOOR).map(|n| (n, 0)).collect();
    let mut frontier: HashSet<u64> = cone.keys().copied().collect();
    let (mut absorbed, mut qabsorbed, mut qabsorbed_count) = (0u128, 0u128, 0u128);
    let mut rows: Vec<Row> = Vec::new();
    let mut larger_samples: HashSet<u64> = HashSet::new();
    for k in 0..=DEPTH {
        let mut digest = Sha256::new();
        let mut ordered: Vec<u64> = frontier.iter().copied().collect();
        ordered.sort_unstable();
        for &n in &ordered {
            let a = weight_floor(u128::from(n));
            absorbed += a;
            if u128::from(n) >= ODD_ENDPOINT && n % 3 == 2 {
                qabsorbed += a;
                qabsorbed_count += 1;
            }
            assert!(1 <= n && n <= (1u64 << k) * FLOOR);
            digest.update(format!("{n}\n").as_bytes());
        }
        // Samples at every level include high sources outside the direct scan.
        if !ordered.is_empty() {
            let stride = (ordered.len() / 256).max(1);
            larger_samples.extend(ordered.iter().copied().step_by(stride));
            larger_samples.insert(*ordered.last().unwrap());
        }
        let cone_len = u128::try_from(cone.len()).unwrap();
        let mass_lo = zeta.0.checked_sub(absorbed).and_then(|x| x.checked_sub(cone_len)).expect("positive");
        let mass_hi = zeta.1.checked_sub(absorbed).expect("positive");
        let q_lo = progression.0.checked_sub(qabsorbed).and_then(|x| x.checked_sub(qabsorbed_count)).expect("nonnegative");
        let q_hi = progression.1.checked_sub(qabsorbed).expect("nonnegative");
        assert!(0 < mass_lo && mass_lo <= mass_hi);
        assert!(q_lo <= q_hi && q_hi < mass_hi);
        // The weaker proposed bound is certified only at these finite depths.
        assert!(200 * q_hi < 69 * mass_lo);
        if k < 19 {
            assert!(3 * q_hi < mass_lo);
        }
        if k == 19 {
            assert!(3 * q_lo > mass_hi);
        }
        let share = [divide(q_lo, mass_hi), divide(q_hi, mass_lo)];
        if [0, 19, 24, 30, 34, DEPTH].contains(&k) {
            println!("depth={k} cone={} share in [{:.10}, {:.10}]", cone.len(), share[0].0, share[1].0);
        }
        rows.push(Row {
            k,
            cone_count: cone.len(),
            frontier_count: frontier.len(),
            frontier_sha256_sorted_decimal_lines: hex(&digest.finalize()),
            mass_scaled_interval: [mass_lo, mass_hi],
            eligible_mass_scaled_interval: [q_lo, q_hi],
            share_lower_fraction: [q_lo, mass_hi],
            share_upper_fraction: [q_hi, mass_lo],
            share_display_only: share,
            next_mass_ratio_interval: None,
        });
        if k == DEPTH {
            break;
        }
        let mut new: HashSet<u64> = HashSet::new();
        for &y in &frontier {
            let even = y.checked_mul(2).expect("no overflow");
            if !cone.contains_key(&even) {
                new.insert(even);
            }
            if y % 3 == 2 {
                let odd = (2 * y - 1) / 3;
                assert!(odd > 0 && odd % 2 == 1 && step(u128::from(odd)) == u128::from(y));
                if !cone.contains_key(&odd) {
                    new.insert(odd);
                }
            }
        }
        cone.extend(new.iter().map(|&n| (n, k + 1)));
        frontier = new;
    }

    for i in 0..rows.len() - 1 {
        let [lo, hi] = rows[i].mass_scaled_interval;
        let [next_lo, next_hi] = rows[i + 1].mass_scaled_interval;
        assert!(next_hi < lo);
        // Direct numerical enclosures corroborate the written conditional bound.
        assert!(1000 * next_hi < 993 * lo);
        rows[i].next_mass_ratio_interval = Some([[next_lo, hi], [next_hi, lo]]);
    }

    let limit = 1u64 << 18;
    let mut checks = check_forward(&cone, 1..=limit);
    larger_samples.retain(|n| !(1..=limit).contains(n));
    let mut rest: Vec<u64> = larger_samples.iter().copied().collect();
    rest.sort_unstable();
    checks += check_forward(&cone, rest.into_iter());

    let mut base_times = Vec::new();
    for n in 1..=FLOOR {
        let mut x = u128::from(n);
        let mut found = false;
        for j in 0..72u32 {
            if x == 1 {
                base_times.push(j);
                found = true;
                break;
            }
            x = step(x);
        }
        assert!(found, "Base convergence not established for {n}");
    }
    assert!(*base_times.iter().max().unwrap() == 71);

    Replay {
        floor: FLOOR,
        exponent: "3/2",
        depth: DEPTH,
        eligible_endpoint_minimum: ODD_ENDPOINT,
        scale: SCALE.to_string(),
        tail_cutoff: TAIL_CUTOFF,
        zeta_scaled_interval: [zeta.0, zeta.1],
        eligible_progression_scaled_interval: [progression.0, progression.1],
        rows,
        base_first_hitting_times: base_times,
        direct_forward_checks: checks,
        direct_forward_interval: [1, limit],
        additional_direct_forward_samples: larger_samples.len(),
        no_claim_beyond_depth: DEPTH,
        all_time_contraction_proved: false,
    }
}

#[derive(Serialize)]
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
    let directory = temp_dir("collatz-weighted-survivors-");
    for source in ["CollatzContradiction.lean", "lean/WeightedSurvivors.lean"] {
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
        assert!(!text.contains("sorryAx") && !text.contains("ofReduceBool"));
        assert!(!text.contains("warning:"));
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
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 6],
    python_scope: [&'static str; 3],
    written_scope: [&'static str; 6],
    not_proved: [&'static str; 4],
    source_lead: &'static str,
    source_role: &'static str,
    foreign_code_executed: bool,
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
    let replay = finite_replay();
    fs::write(root(&format!("{OUT_DIR}/replay.json")), pretty(&replay) + "\n").unwrap();
    // The Python script listed itself here; the Rust program lists this file in its place. The
    // shared module is listed by the verifiers that imported from the script, not here.
    let mut files: Vec<String> = ["lean/WeightedSurvivors.lean", "CollatzContradiction.lean"].map(str::to_owned).to_vec();
    files.extend([SELF_PATH, "docs/WEIGHTED-SURVIVORS.md", "results/weighted-survivors/replay.json"].map(str::to_owned));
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
            "exact killed predecessor characterization",
            "complete finite inverse-cone membership and height bound",
            "all n > 2^k H survive k steps",
            "convergence of every positive n <= 64",
            "full Collatz equivalent to eventual absorption below 65",
            "integer inequalities for the conditional contraction factor",
        ],
        python_scope: [
            "37 complete inverse cones through depth 36",
            "integer square-root enclosures with analytic integral tails",
            "independent direct forward checks and base hitting times",
        ],
        written_scope: [
            "infinite weighted transport identity",
            "mass tends to zero iff all starts reach the certified floor",
            "exponential mass envelope iff a uniform logarithmic hitting bound",
            "obstruction to power-comparable pointwise supersolutions",
            "conditional aggregate contraction and persistent-bias criterion",
            "integral inequalities enclosing infinite tails",
        ],
        not_proved: [
            "all-time or eventual survivor residue-share bound",
            "exponential mass decay",
            "any universal hitting-time upper bound",
            "Collatz for every positive integer",
        ],
        source_lead: "https://github.com/GettysburgResearch/collatz/blob/main/research/astra-three-routes/ROUTE1_MELLIN.md",
        source_role: "independently reconstructed definitions, conditional target, and finite test",
        foreign_code_executed: false,
        lean_version: String::from_utf8(lean.stdout).unwrap().trim().to_owned(),
        builds,
        sha256: Digests(sha256),
    };
    fs::write(root(&format!("{OUT_DIR}/verification.json")), pretty(&record) + "\n").unwrap();
    println!("Finite weighted checks passed. No all-time contraction or Collatz proof.");
}
