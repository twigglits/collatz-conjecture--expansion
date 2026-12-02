//! Exact arithmetic checks for the sharp canonical-residue continuation window: a fresh Lean
//! build and axiom audit of `lean/HorizonTransfer.lean`, exact replays of the progression
//! counts, the transfer of the mixing error to binary digits, the threshold certificates and
//! finite integer-class counts. The asymptotic statements are written deductions from Tao's
//! external L1 mixing estimate; no Collatz convergence theorem is asserted.
//!
//! Reproduces the output of the Python script `verify_horizon_transfer.py`, which it replaces.

#[path = "../syracuse_collision.rs"]
mod syracuse_collision;

use collatz_search::python_float::{PyFloat, quotient, round};
use num_bigint::BigInt;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};
use syracuse_collision::{Frac, forward_laws, pow2, pow3};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/horizon-transfer";
const SOURCE: &str = "lean/HorizonTransfer.lean";
const SELF_PATH: &str = "src/bin/verify-horizon-transfer.rs";
const SHARED_PATH: &str = "src/syracuse_collision.rs";
const ROOTS: [&str; 14] = [
    "odd_lift_properties", "odd_lift_unique", "odd_progression",
    "progression_decomposition", "coprime_powers", "progression_residue_cancel",
    "quotient_remainder_count", "total_variation_numerator", "remainder_quadratic_bound",
    "ones_numerator_identity", "ones_numerator_congruence", "spike_lower_bound",
    "binary_class_partition", "translated_class_cutoff",
];
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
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

/// The text with the line ends that Python's text mode gives.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

/// Python's `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s, re.M)`.
fn axiom_roots(output: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < output.len() {
        let line = &output[at..];
        let next = line.find('\n').map_or(output.len(), |i| at + i + 1);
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
                }
            } else if tail.starts_with("does not depend on any axioms") {
                found.push((name, String::new()));
            }
        }
        at = next;
    }
    found
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = fs::read_to_string(root(SOURCE)).unwrap();
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("horizon-transfer-");
        let olean = tmp.0.join("HorizonTransfer.olean");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(&olean)
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let audit = tmp.0.join("Audit.lean");
        let body: String = ROOTS.iter().map(|name| format!("#print axioms HorizonTransfer.{name}\n")).collect();
        fs::write(&audit, format!("import HorizonTransfer\n{body}")).unwrap();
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
    let mut axioms = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap().to_string();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _): &(String, Vec<String>)| *k == short) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((short, used)),
        }
    }
    let mut names: Vec<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    names.sort();
    let mut roots = ROOTS.to_vec();
    roots.sort();
    assert!(names == roots);
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: ROOTS.len(),
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// Adds `x` to the entry of `map` at `key`, like a `defaultdict(Fraction)`.
fn add<K: Ord>(map: &mut BTreeMap<K, Frac>, key: K, x: &Frac) {
    let slot = map.entry(key).or_insert_with(|| Frac::int(0));
    *slot = slot.clone() + x.clone();
}

/// `n/d` for machine integers.
fn frac(n: u128, d: u128) -> Frac {
    Frac::new(BigInt::from(n), BigInt::from(d))
}

fn odd_lift(q: u64, r: u64) -> u64 {
    if r % 2 == 1 { r } else { r + q }
}

fn abs_diff(a: Frac, b: Frac) -> Frac {
    if a >= b { a - b } else { b - a }
}

/// Total variation distance from the uniform law on `modulus` atoms.
fn uniform_tv<K>(prob: &BTreeMap<K, Frac>, modulus: u128) -> Frac {
    assert!(Frac::sum(prob.values().cloned()) == Frac::int(1));
    let uniform = frac(1, modulus);
    Frac::int(1) - Frac::sum(prob.values().map(|p| (*p.min(&uniform)).clone()))
}

/// Total variation distance from the product of the coarse law and the uniform law.
fn product_tv(prob: &BTreeMap<(u64, u64), Frac>, coarse: &[Frac], modulus: u128) -> Frac {
    assert!(Frac::sum(prob.values().cloned()) == Frac::int(1) && Frac::sum(coarse.iter().cloned()) == Frac::int(1));
    let m = Frac::int(modulus);
    Frac::int(1)
        - Frac::sum(prob.iter().map(|((a, _), p)| {
            let bound = coarse[usize::try_from(*a).unwrap()].clone() / m.clone();
            (*p.min(&bound)).clone()
        }))
}

#[derive(Serialize)]
struct Counts {
    progression_rows: u64,
    coarse_moduli: [u64; 4],
    fibre_sizes: [u64; 4],
    binary_widths: [u64; 2],
}

fn count_checks() -> Counts {
    let mut rows = 0u64;
    for u in [1u64, 3, 9, 27] {
        for v in [1u64, 3, 9, 27] {
            let q = u * v;
            for y in (1..2 * u).step_by(2) {
                let ys: Vec<u64> = (0..v).map(|k| y + 2 * u * k).collect();
                assert!(ys == (1..2 * q).step_by(2).filter(|x| x % u == y % u).collect::<Vec<_>>());
                let mut residues: Vec<u64> = ys.iter().map(|x| x % q).collect();
                residues.sort();
                assert!(residues == (y % u..q).step_by(usize::try_from(u).unwrap()).collect::<Vec<_>>());
                for bits in 0..11u32 {
                    let modulus = 1u64 << bits;
                    let mut counts: BTreeMap<u64, u64> = BTreeMap::new();
                    for x in &ys {
                        *counts.entry(((x - 1) / 2) % modulus).or_insert(0) += 1;
                    }
                    let (d, r) = (v / modulus, v % modulus);
                    assert!(counts.values().all(|c| *c == d || *c == d + 1));
                    assert!(u64::try_from(counts.values().filter(|c| **c == d + 1).count()).unwrap() == r);
                    if d > 0 {
                        assert!(u64::try_from(counts.len()).unwrap() == modulus);
                    }
                    let prob: BTreeMap<u64, Frac> = counts.iter().map(|(j, c)| (*j, frac(u128::from(*c), u128::from(v)))).collect();
                    let (m, vv) = (u128::from(modulus), u128::from(v));
                    let tv = uniform_tv(&prob, m);
                    let exact = frac(u128::from(r) * (m - u128::from(r)), m * vv);
                    assert!(tv == exact && exact <= frac(m, 4 * vv));
                    let worst = counts
                        .values()
                        .map(|c| abs_diff(frac(u128::from(*c), vv), frac(1, m)))
                        .max()
                        .unwrap();
                    assert!(worst <= frac(1, vv));
                    rows += 1;
                }
            }
        }
    }
    Counts { progression_rows: rows, coarse_moduli: [1, 3, 9, 27], fibre_sizes: [1, 3, 9, 27], binary_widths: [0, 10] }
}

#[derive(Serialize, Clone)]
struct TransferCounts {
    joint_transfer: u64,
    marginal_transfer: u64,
    exact_smoothing_error: u64,
    single_atom_bounds: u64,
    spike_lower_bounds: u64,
}

#[derive(Serialize)]
struct Example {
    n: usize,
    m: usize,
    #[serde(rename = "L")]
    l: u32,
    actual_tv: String,
    joint_tv: String,
    mixing_error: String,
    rounding_error: String,
    upper_bound: String,
    actual_tv_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct Transfer {
    exact_levels: usize,
    counts: TransferCounts,
    examples: Vec<Example>,
}

fn transfer_checks(laws: &[Vec<Frac>]) -> Transfer {
    let mut counts = TransferCounts {
        joint_transfer: 0,
        marginal_transfer: 0,
        exact_smoothing_error: 0,
        single_atom_bounds: 0,
        spike_lower_bounds: 0,
    };
    let mut examples = Vec::new();
    for n in 1..laws.len() {
        let (q, law) = (3u64.pow(u32::try_from(n).unwrap()), &laws[n]);
        assert!(law[usize::try_from(q - 1).unwrap()] >= frac(1, 1u128 << n));
        let mut widths: BTreeSet<u32> = (0..u32::try_from(2 * n + 2).unwrap()).collect();
        widths.extend([32, 64]);
        for m in 1..=n {
            let (u, size) = (3u64.pow(u32::try_from(m).unwrap()), 3u64.pow(u32::try_from(n - m).unwrap()));
            let coarse = &laws[m];
            let smooth: Vec<Frac> =
                (0..q).map(|r| coarse[usize::try_from(r % u).unwrap()].clone() / Frac::int(size)).collect();
            let epsilon = Frac::sum(law.iter().zip(&smooth).map(|(p, s)| abs_diff(p.clone(), s.clone())))
                / Frac::int(2);
            for &bits in &widths {
                let modulus = 1u128 << bits;
                let low = |x: u64| u64::try_from(u128::from(x) % modulus).unwrap();
                let mut marginal: BTreeMap<u64, Frac> = BTreeMap::new();
                let mut joint: BTreeMap<(u64, u64), Frac> = BTreeMap::new();
                let mut sjoint: BTreeMap<(u64, u64), Frac> = BTreeMap::new();
                for (r, (p, s)) in law.iter().zip(&smooth).enumerate() {
                    if p.is_zero() && s.is_zero() {
                        continue;
                    }
                    let r = u64::try_from(r).unwrap();
                    let b = low((odd_lift(q, r) - 1) / 2);
                    add(&mut marginal, b, p);
                    add(&mut joint, (r % u, b), p);
                    add(&mut sjoint, (r % u, b), s);
                }
                let (s128, rem) = (u128::from(size), u128::from(size) % modulus);
                let rounding = frac(rem * (modulus - rem), modulus * s128);
                assert!(product_tv(&sjoint, coarse, modulus) == rounding);
                let tvj = product_tv(&joint, coarse, modulus);
                let tv = uniform_tv(&marginal, modulus);
                assert!(tvj <= epsilon.clone() + rounding.clone() && tv <= tvj);
                assert!(tv <= epsilon.clone() + frac(modulus, 4 * s128));
                counts.exact_smoothing_error += 1;
                counts.joint_transfer += 1;
                counts.marginal_transfer += 1;
                for p in marginal.values() {
                    assert!(abs_diff(p.clone(), frac(1, modulus)) <= epsilon.clone() + frac(1, s128));
                    counts.single_atom_bounds += 1;
                }
                // A whole coarse cylinder has at most size distinct binary images.
                let y0 = odd_lift(u, u - 1);
                let image: BTreeSet<u64> = (0..size).map(|k| low((y0 + 2 * u * k - 1) / 2)).collect();
                assert!(u128::try_from(image.len()).unwrap() == s128.min(modulus));
                let event_mass =
                    Frac::sum(image.iter().map(|b| marginal.get(b).cloned().unwrap_or_else(|| Frac::int(0))));
                let spike = coarse[usize::try_from(u - 1).unwrap()].clone();
                assert!(event_mass >= spike);
                assert!(tv.clone() >= spike - frac(s128, modulus));
                assert!(tv.clone() >= frac(1, 1u128 << m) - frac(s128, modulus));
                counts.spike_lower_bounds += 1;
                if n == laws.len() - 1 && (m == 1 || m == n / 2 || m == n) && [4, 8, 10].contains(&bits) {
                    examples.push(Example {
                        n,
                        m,
                        l: bits,
                        actual_tv: tv.to_string(),
                        joint_tv: tvj.to_string(),
                        mixing_error: epsilon.to_string(),
                        rounding_error: rounding.to_string(),
                        upper_bound: (epsilon.clone() + rounding).to_string(),
                        actual_tv_decimal_illustration: PyFloat(quotient(tv.numerator(), tv.denominator())),
                    });
                }
            }
        }
    }
    Transfer { exact_levels: laws.len() - 1, counts, examples }
}

#[derive(Serialize)]
struct Threshold {
    #[serde(rename = "K")]
    k: u64,
    m: u64,
    uniform_lower_tv: String,
}

fn threshold_certificates() -> Vec<Threshold> {
    let mut rows = Vec::new();
    for k in 1..65u64 {
        let mut m = 1u64;
        while pow3(m) < BigInt::from(k) * pow2(m + 1) {
            m += 1;
        }
        let lower = Frac::new(1.into(), pow2(m)) - Frac::new(k.into(), pow3(m));
        let half = Frac::new(1.into(), pow2(m + 1));
        assert!(lower >= half && half.is_positive());
        rows.push(Threshold { k, m, uniform_lower_tv: half.to_string() });
    }
    rows
}

fn shortcut(x: u64) -> u64 {
    if x % 2 == 1 { (x.checked_mul(3).expect("no overflow") + 1) / 2 } else { x / 2 }
}

#[derive(Serialize)]
struct IntegerRow {
    s: u32,
    #[serde(rename = "L")]
    l: u32,
    odd_starts: u64,
    deviation_above_one_quarter: u64,
}

#[derive(Serialize)]
struct Integers {
    actual_integer_class_checks: u64,
    rare_event_counting_checks: usize,
    nonzero_rare_event_counts: u64,
    rows: Vec<IntegerRow>,
    scope: &'static str,
}

/// Whether the number of odd steps among `length` steps deviates from `length/2` by more than a quarter.
fn deviates(ones: u64, length: u64) -> bool {
    2 * (2 * ones).abs_diff(length) > length
}

fn integer_transfer_checks(laws: &[Vec<Frac>]) -> Integers {
    let (mut cases, mut rows) = (0u64, Vec::new());
    let mut grouped: BTreeMap<(u32, usize, usize, u64), u64> = BTreeMap::new();
    for s in 2..15u32 {
        let length = u64::from((s / 2).max(1));
        let mut bad = 0u64;
        for start in (1..1u64 << s).step_by(2) {
            let mut orbit = vec![start];
            for _ in 0..u64::from(s) + length {
                orbit.push(shortcut(*orbit.last().unwrap()));
            }
            let su = usize::try_from(s).unwrap();
            let times: Vec<usize> = (0..su).filter(|i| orbit[*i] % 2 == 1).collect();
            let (n, t) = (times.len() - 1, *times.last().unwrap());
            let (modulus, classes) = (1u64 << (t + 1), 1u64 << (su - t - 1));
            let (base, k) = (start % modulus, start / modulus);
            assert!(0 < base && base < modulus && k < classes);
            assert!(classes * modulus == 1 << s);
            assert!(classes * (1 << t) == 1 << (s - 1));
            let mut canonical = base;
            for _ in 0..t {
                canonical = shortcut(canonical);
            }
            let q3 = 3u64.pow(u32::try_from(n).unwrap());
            assert!(canonical % 2 == 1 && canonical < 2 * q3);
            assert!(orbit[t] == canonical + 2 * q3 * k);
            let width = usize::try_from(length).unwrap();
            let ones: u64 = orbit[su..su + width].iter().map(|x| x % 2).sum();
            let is_bad = deviates(ones, length);
            bad += u64::from(is_bad);
            if s <= 8 && n < laws.len() {
                *grouped.entry((s, n, t, k)).or_insert(0) += u64::from(is_bad);
            }
            cases += 1;
        }
        rows.push(IntegerRow { s, l: u32::try_from(length).unwrap(), odd_starts: 1 << (s - 1), deviation_above_one_quarter: bad });
    }
    let mut positive = 0u64;
    for ((s, n, t, k), bad_count) in &grouped {
        let length = u64::from((s / 2).max(1));
        let mut prob = Frac::int(0);
        let q = 3u64.pow(u32::try_from(*n).unwrap());
        for (r, mass) in laws[*n].iter().enumerate() {
            if mass.is_zero() {
                continue;
            }
            let mut x = odd_lift(q, u64::try_from(r).unwrap()) + 2 * q * k;
            for _ in 0..(usize::try_from(*s).unwrap() - t) {
                x = shortcut(x);
            }
            let mut ones = 0u64;
            for _ in 0..length {
                ones += x % 2;
                x = shortcut(x);
            }
            if deviates(ones, length) {
                prob = prob + mass.clone();
            }
        }
        // Drop the restrictions A=t and "last odd before s" in the complete word law.
        assert!(frac(u128::from(*bad_count), 1u128 << t) <= prob);
        positive += u64::from(*bad_count > 0);
    }
    Integers {
        actual_integer_class_checks: cases,
        rare_event_counting_checks: grouped.len(),
        nonzero_rare_event_counts: positive,
        rows,
        scope: "Finite integer identities and event-count comparisons, not an asymptotic certificate.",
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    parent_hashes_authenticated: usize,
    kernel: Kernel,
    counts: Counts,
    transfer: Transfer,
    threshold_certificates: Vec<Threshold>,
    integers: Integers,
    sha256: Ordered<String>,
    verified_at_utc: String,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    new_kernel_roots: usize,
    progression_rows: u64,
    transfer_checks: &'a TransferCounts,
    explicit_threshold_certificates: usize,
    integer_class_checks: u64,
    integer_rare_event_checks: usize,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads) = (None, 16i64);
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--lean" {
            lean = Some(args.next().expect("--lean needs a value"));
        } else if let Some(v) = arg.strip_prefix("--lean=") {
            lean = Some(v.to_string());
        } else if arg == "--threads" {
            threads = args.next().expect("--threads needs a value").parse().expect("--threads needs an integer");
        } else if let Some(v) = arg.strip_prefix("--threads=") {
            threads = v.parse().expect("--threads needs an integer");
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    let pin = fs::read_to_string(root("lean-toolchain")).unwrap().trim().replace('/', "--").replace(':', "---");
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/{pin}/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let parent: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root("results/syracuse-energy/verification.json")).unwrap()).unwrap();
    assert!(parent["status"] == "passed");
    let hashes = parent["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
    }
    let laws = forward_laws(6);
    let kernel = kernel(&lean, threads);
    let counts = count_checks();
    let transfer = transfer_checks(&laws);
    let thresholds = threshold_certificates();
    let integers = integer_transfer_checks(&laws);
    let paths = [
        SOURCE, SELF_PATH, "lean/ProfiniteErgodicity.lean", SHARED_PATH, "docs/PROFINITE-ERGODICITY.md",
        "results/syracuse-energy/verification.json", "results/horizon-transfer/axioms.txt",
    ];
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel finite arithmetic and exact finite Python checks. The asymptotic \
                continuation window and rare-event bound for uniform integers are written \
                and use Tao 1.14; no Tao 1.17 input is needed.",
        parent_hashes_authenticated: hashes.len(),
        kernel,
        counts,
        transfer,
        threshold_certificates: thresholds,
        integers,
        sha256: Ordered(paths.iter().map(|p| (p.to_string(), digest(&root(p)))).collect()),
        verified_at_utc: utc_now(),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: report.status,
            new_kernel_roots: ROOTS.len(),
            progression_rows: report.counts.progression_rows,
            transfer_checks: &report.transfer.counts,
            explicit_threshold_certificates: report.threshold_certificates.len(),
            integer_class_checks: report.integers.actual_integer_class_checks,
            integer_rare_event_checks: report.integers.rare_event_counting_checks,
        })
    );
}
