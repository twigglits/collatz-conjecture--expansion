//! Exact finite support for the written descending tilted-record singularity: a fresh Lean build and
//! axiom audit of `lean/RecordTiltSingularity.lean` (with two reused roots), the exact constant
//! checks for the depth-2^20 statement (the population at that depth is not enumerated), the
//! enumeration of all valuation words through total clock 16, the binomial/negative-binomial cover
//! checks and the exact retained-mark bridge laws. No Collatz proof is claimed.
//!
//! Reproduces the output of the Python script `verify_record_tilt_singularity.py`, which it replaces.

#[path = "../record_scale_mixing.rs"]
mod record_scale_mixing;
#[path = "../record_stationarity.rs"]
mod record_stationarity;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use record_scale_mixing::shape_recurrence;
use record_stationarity::compositions;
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Number;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-tilt-singularity";
const SOURCE: &str = "lean/RecordTiltSingularity.lean";
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn sha(path: &Path) -> String {
    hex(&fs::read(path).unwrap())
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

#[derive(Serialize)]
struct Parent {
    manifest_entries: usize,
    record_sha256: String,
}

/// The nine parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in [
        "record-scale-mixing",
        "record-height-transport",
        "record-stationarity",
        "record-renewal",
        "record-waiting-law",
        "record-correction-tail",
        "horizon-transfer",
        "coefficient-stopping",
        "syracuse-energy",
    ] {
        let path = root(&format!("results/{name}/verification.json"));
        let p: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        assert!(p["status"] == "passed");
        let pinned = p["sha256"].as_object().expect("sha256 is a map");
        for (file, digest) in pinned {
            assert!(sha(&root(file)) == digest.as_str().unwrap(), "{name} {file}");
        }
        parents.push((name.to_string(), Parent { manifest_entries: pinned.len(), record_sha256: sha(&path) }));
    }
    Ordered(parents)
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    new_roots: usize,
    reused_roots_audited: [&'static str; 2],
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    fresh_modules: [&'static str; 3],
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 18);
    let modules = [
        ("lean/RecordCorrectionTail.lean", "RecordCorrectionTail"),
        ("lean/SyracuseEnergy.lean", "SyracuseEnergy"),
        ("lean/RecordTiltSingularity.lean", "RecordTiltSingularity"),
    ];
    for (file, _) in modules {
        let contents = text(fs::read(root(file)).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{file} {token}");
        }
    }
    let reused = ["SyracuseEnergy.fixed_total_injective", "RecordCorrectionTail.record_from_coarse_bounds"];
    let names: Vec<String> =
        roots.iter().map(|name| format!("RecordTiltSingularity.{name}")).chain(reused.iter().map(|r| r.to_string())).collect();
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-tilt-singularity-");
        for (file, module) in modules {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{module}.olean")))
                .arg(root(file))
                .current_dir(ROOT)
                .env("LEAN_PATH", &tmp.0)
                .output()
                .expect("could not start lean");
            let (out, err) = (text(build.stdout), text(build.stderr));
            assert!(build.status.code() == Some(0) && err.is_empty() && out.trim().is_empty(), "{out}{err}");
        }
        let body: String = names.iter().map(|name| format!("#print axioms {name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordTiltSingularity\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == name) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((name, used)),
        }
    }
    let found: BTreeSet<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    assert!(found == names.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        new_roots: roots.len(),
        reused_roots_audited: reused,
        axioms: Ordered(axioms),
        native_evaluation: false,
        fresh_modules: ["RecordCorrectionTail", "SyracuseEnergy", "RecordTiltSingularity"],
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn int(n: i64) -> Fraction {
    Fraction::from(n)
}

/// `base ** exponent` for small non-negative integers.
fn pw(base: i64, exponent: u32) -> BigInt {
    BigInt::from(base).pow(exponent)
}

fn big(n: i64) -> BigInt {
    BigInt::from(n)
}

/// The bias `P = 5/8`.
fn p() -> Fraction {
    fr(5, 8)
}

/// The bias `Q = 3/8`.
fn q() -> Fraction {
    fr(3, 8)
}

fn rho() -> Fraction {
    fr(9999, 10000)
}

/// `ALPHA = F(5^3*3^5*13^13, 2^63)`.
fn alpha() -> Fraction {
    fr(pw(5, 3) * pw(3, 5) * pw(13, 13), pw(2, 63))
}

/// `BETA = F(2^39, 5^8*3^13)`.
fn beta() -> Fraction {
    fr(pw(2, 39), pw(5, 8) * pw(3, 13))
}

/// Python's `math.comb(n, k)` (zero for `k > n`).
fn comb(n: u64, k: u64) -> BigUint {
    if k > n {
        return BigUint::zero();
    }
    let k = k.min(n - k);
    let mut result = BigUint::one();
    for i in 1..=k {
        result = result * (n - k + i) / i;
    }
    result
}

fn number(n: &BigUint) -> Number {
    n.to_str_radix(10).parse().unwrap()
}

#[derive(Serialize)]
struct Explicit {
    word_depth: u64,
    margin_depth: u64,
    cover_blocks: u64,
    coarse_depth: u64,
    actual_record_loss_upper: String,
    actual_record_mass_lower: String,
    fine_lift_tv_lower: &'static str,
    arithmetic_loss_upper: String,
    scope: &'static str,
}

#[derive(Serialize)]
struct Constants {
    root_denominator: u64,
    root_three_upper_numerator: u64,
    root_two_lower_numerator: u64,
    fractional_moment_upper: String,
    geometric_majorant_checks: u64,
    rho: String,
    coefficient_record_mass_lower: &'static str,
    alpha: String,
    beta: String,
    explicit_instance: Explicit,
}

fn constant_checks() -> Constants {
    let den = pw(10, 12);
    let (u3, l2) = (big(1034927767080), big(1021897148654));
    assert!(big(3) * den.pow(32) < u3.pow(32) && l2.pow(32) < big(2) * den.pow(32));
    let ratio = fr(big(5) * &u3, big(8) * &l2 - big(3) * &den);
    assert!(ratio < rho());
    assert!(big(3) * pw(120, 32) < big(4) * pw(119, 32));
    assert!(fr(15, 64) * (int(1) - fr(119, 120)) == fr(1, 512));
    assert!(pw(3, 5) < pw(2, 8) && pw(2, 24) < pw(5, 5) * pw(3, 8));
    let (a, b) = (alpha(), beta());
    assert!(a == fr(25, 24).pow(8) / fr(40, 39).pow(13) && a < fr(399, 400));
    assert!(b < fr(9, 10));
    assert!(p() * fr(40, 39) / (int(1) - q() * fr(40, 39)) == fr(25, 24));
    // Exact rational majorant for the fractional-moment geometric series.
    let first = fr(big(5) * &u3, big(8) * &l2);
    let common = fr(big(3) * &den, big(8) * &l2);
    let mut geometric_checks = 0u64;
    for cutoff in [1i64, 2, 8, 32, 128] {
        let mut partial = Fraction::zero();
        for j in 0..cutoff {
            partial += &first * common.pow(j);
        }
        let remainder = &first * common.pow(cutoff) / (int(1) - &common);
        assert!(partial + remainder == ratio);
        geometric_checks += 1;
    }
    assert!(rho().pow(256) < fr(39, 40) && fr(39, 40).pow(64) < fr(1, 4));
    assert!(fr(399, 400).pow(256) < fr(8, 15) && fr(8, 15).pow(16) < fr(1, pw(2, 14)));
    assert!(int(3) * fr(9, 10).pow(16) < fr(9, 16) && fr(9, 16).pow(8) < fr(1, pw(2, 6)));
    let n: u64 = 1 << 20;
    let (s, bl, m) = (n / 2, n / 8, n / 128);
    assert!(s == 32 * (256 * 64) && bl == 32 * (256 * 16) && bl == 16 * m && m == 8 * 1024);
    assert!(4 * u128::from(n + 1).pow(2) < 1u128 << 44 && s > 108);
    // Use block inequalities, without expanding powers of order n.
    let record_loss = fr(20001, pw(2, 64));
    assert!(record_loss < fr(1, 1024));
    let actual_mass_lower = fr(1, 512) - &record_loss;
    assert!(actual_mass_lower > fr(1, 1024));
    let fine_loss = fr(1, pw(2, 438)) + fr(1, pw(2, 6144));
    assert!(fine_loss < fr(1, pw(2, 400)));
    Constants {
        root_denominator: 1_000_000_000_000,
        root_three_upper_numerator: 1034927767080,
        root_two_lower_numerator: 1021897148654,
        fractional_moment_upper: ratio.to_string(),
        geometric_majorant_checks: geometric_checks,
        rho: rho().to_string(),
        coefficient_record_mass_lower: "1/512",
        alpha: a.to_string(),
        beta: b.to_string(),
        explicit_instance: Explicit {
            word_depth: n,
            margin_depth: s,
            cover_blocks: bl,
            coarse_depth: m,
            actual_record_loss_upper: record_loss.to_string(),
            actual_record_mass_lower: actual_mass_lower.to_string(),
            fine_lift_tv_lower: "1-2^-400",
            arithmetic_loss_upper: fine_loss.to_string(),
            scope: "Written probability/counting argument with exact constant checks; this population is not enumerated",
        },
    }
}

/// `pow(a, -1, m)` for `a` coprime to `m`.
fn modinv(a: i128, m: i128) -> i128 {
    let (mut old_r, mut r) = (a.rem_euclid(m), m);
    let (mut old_s, mut s) = (1i128, 0i128);
    while r != 0 {
        let quotient = old_r / r;
        (old_r, r) = (r, old_r - quotient * r);
        (old_s, s) = (s, old_s - quotient * s);
    }
    assert!(old_r == 1, "not invertible");
    old_s.rem_euclid(m)
}

fn p2(e: u32) -> i128 {
    2i128.pow(e)
}

fn p3(e: u32) -> i128 {
    3i128.pow(e)
}

#[derive(Serialize)]
struct SmallCover {
    word_depth: u32,
    total_cap: u32,
    words: u64,
    distinct_ternary_residues: usize,
    actual_record_words: u64,
    haar_mass: String,
}

#[derive(Serialize)]
struct AtomRow {
    word_depth: usize,
    distinct_record_endpoints: usize,
    truncated_record_mass: String,
    largest_truncated_atom: String,
    full_series_atom_bound: String,
}

#[derive(Serialize)]
struct WordChecks {
    max_total_clock: u32,
    valuation_words: u64,
    fixed_length_total_injection_cells: usize,
    coefficient_record_words: u64,
    actual_record_words: u64,
    actual_odd_trajectory_shortcut_steps: u64,
    record_fibres_checked: usize,
    pointwise_atom_depths: usize,
    record_margin_checks: u64,
    sufficient_margin_witnesses: u64,
    complete_first_record_block_sequences: u64,
    independent_mark_convolution_cells: usize,
    small_cover: SmallCover,
    atom_rows: Vec<AtomRow>,
    scope: &'static str,
}

/// Fibres keyed by (records, clock, odd count); each maps a residue to its number of words.
type Fibres = BTreeMap<(usize, u32, usize), BTreeMap<i128, u64>>;

fn word_checks() -> (WordChecks, Fibres) {
    const T: u32 = 16;
    let mut all_numerators: BTreeMap<(usize, u32), BTreeSet<i128>> = BTreeMap::new();
    let mut record_fibres: BTreeMap<(usize, u32, i128), u64> = BTreeMap::new();
    let mut record_depth_order: Vec<usize> = Vec::new();
    let mut mark_fibres: Fibres = BTreeMap::new();
    let mut cap_residues: BTreeSet<i128> = BTreeSet::new();
    let (mut cap_words, mut cap_records) = (0u64, 0u64);
    let (mut words, mut steps, mut records, mut actual, mut complete) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut margin_checks, mut margin_witnesses) = (0u64, 0u64);
    for total in 1..=T {
        for word in compositions(total) {
            let word: Vec<u32> = word.iter().map(|a| u32::try_from(*a).unwrap()).collect();
            let n = word.len();
            let n32 = u32::try_from(n).unwrap();
            let (mut a_sum, mut b_sum) = (0u32, 0i128);
            let mut pieces: Vec<(u32, u32, i128)> = Vec::new();
            let (mut seg_a, mut seg_b, mut seg_k) = (0u32, 0i128, 0u32);
            for &a in &word {
                b_sum = 3 * b_sum + p2(a_sum);
                a_sum += a;
                seg_b = 3 * seg_b + p2(seg_a);
                seg_a += a;
                seg_k += 1;
                if p3(seg_k) < p2(seg_a) {
                    pieces.push((seg_k, seg_a, seg_b));
                    (seg_a, seg_b, seg_k) = (0, 0, 0);
                }
            }
            let (clock, numerator) = (a_sum, b_sum);
            assert!(clock == total);
            assert!(all_numerators.entry((n, clock)).or_default().insert(numerator));
            let modulus = p2(clock + 1);
            let x = ((p2(clock) - numerator) * modinv(p3(n32), modulus)).rem_euclid(modulus);
            let y = (p3(n32) * x + numerator) / p2(clock);
            assert!(0 < x && x < modulus && x % 2 == 1 && 0 < y && y < 2 * p3(n32) && y % 2 == 1);
            assert!(p2(clock) * y == p3(n32) * x + numerator);
            let mut z = x;
            let mut is_actual = true;
            for &a in &word {
                is_actual = is_actual && y < z;
                let v = 3 * z + 1;
                assert!(v % p2(a) == 0 && (v / p2(a)) % 2 == 1);
                z = v / p2(a);
                steps += u64::from(a);
            }
            assert!(z == y);
            let mut reverse_total = 0u32;
            let mut suffixes: Vec<(u32, u32)> = Vec::new();
            for (j, &a) in word.iter().rev().enumerate() {
                reverse_total += a;
                suffixes.push((u32::try_from(j + 1).unwrap(), reverse_total));
            }
            let is_record = suffixes.iter().all(|&(j, t)| p3(j) < p2(t));
            assert!(!is_actual || is_record);
            if is_record {
                assert!(3 * numerator <= i128::from(n32) * p2(clock));
                if !record_fibres.keys().any(|k| k.0 == n) {
                    record_depth_order.push(n);
                }
                *record_fibres.entry((n, clock, y)).or_insert(0) += 1;
                records += 1;
                for s in 0..=n32 {
                    let sufficient = y > 2 * i128::from(n32) * p3(s)
                        && suffixes.iter().all(|&(j, t)| !(j > s) || 2 * p3(j) <= p2(t));
                    assert!(!sufficient || is_actual);
                    margin_checks += 1;
                    margin_witnesses += u64::from(sufficient);
                }
            }
            if is_actual {
                actual += 1;
            }
            if n == 8 && clock <= 13 {
                cap_words += 1;
                cap_residues.insert(y % p3(8));
                cap_records += u64::from(is_actual);
            }
            if seg_k == 0 {
                let r = pieces.len();
                assert!(r > 0 && n >= r && clock >= 2 * u32::try_from(r).unwrap());
                let q = p3(u32::try_from(r).unwrap());
                let (mut z0, mut z1) = (0i128, 1i128);
                for &(k, a, c) in &pieces {
                    let inv = modinv(p2(a), q);
                    z0 = ((p3(k) * z0 + c) * inv).rem_euclid(q);
                    z1 = ((p3(k) * z1 + c) * inv).rem_euclid(q);
                }
                assert!(z0 == z1 && z1 == (numerator * modinv(p2(clock), q)).rem_euclid(q));
                if r <= 4 {
                    *mark_fibres.entry((r, clock, n)).or_default().entry(z0).or_insert(0) += 1;
                }
                complete += 1;
            }
            words += 1;
        }
    }
    assert!(words == (1u64 << T) - 1 && BigUint::from(cap_words) == comb(13, 8));
    assert!(fr(i64::try_from(cap_residues.len()).unwrap(), pw(3, 8)) <= beta());
    let mut weighted: BTreeMap<usize, BTreeMap<i128, Fraction>> = BTreeMap::new();
    for (&(n, clock, y), &count) in &record_fibres {
        let n32 = u32::try_from(n).unwrap();
        assert!(big(3) * pw(3, n32) * BigInt::from(count) <= big(3) * pw(3, n32) + BigInt::from(n) * pw(2, clock));
        let weight = int(i64::try_from(count).unwrap()) * p().pow(i64::from(n32)) * q().pow(i64::from(clock - n32));
        *weighted.entry(n).or_default().entry(y).or_insert_with(Fraction::zero) += weight;
    }
    let mut atom_rows = Vec::new();
    for n in record_depth_order {
        let atoms = &weighted[&n];
        let n32 = u32::try_from(n).unwrap();
        let h = i64::try_from(pw(3, n32).bits()).unwrap();
        let bound = (p() / q()).pow(i64::from(n32))
            * (q().pow(h) / (int(1) - q())
                + fr(i64::try_from(n).unwrap(), big(3) * pw(3, n32)) * (int(2) * q()).pow(h) / (int(1) - int(2) * q()));
        let coefficient = fr(8, 5) + fr(8 * i64::try_from(n).unwrap(), 3);
        assert!(&bound * &bound <= &coefficient * &coefficient * fr(75, 512).pow(i64::from(n32)));
        let largest = atoms.values().max().unwrap();
        assert!(*largest <= bound);
        let mass: Fraction = atoms.values().sum();
        atom_rows.push(AtomRow {
            word_depth: n,
            distinct_record_endpoints: atoms.len(),
            truncated_record_mass: mass.to_string(),
            largest_truncated_atom: largest.to_string(),
            full_series_atom_bound: bound.to_string(),
        });
    }
    // Independent shape recurrence and convolution of block mark counts.
    let shapes = shape_recurrence(u64::from(T));
    let mut blocks: BTreeMap<(u64, u64), BigUint> = BTreeMap::new();
    for (k, h, even, odd) in &shapes {
        for a in *h..=u64::from(T) {
            blocks.insert((a, *k), even + odd);
        }
    }
    let mut dp: BTreeMap<(u64, u64), BigUint> = BTreeMap::from([((0, 0), BigUint::one())]);
    let mut convolution_checks = 0usize;
    for r in 1..5usize {
        let mut next: BTreeMap<(u64, u64), BigUint> = BTreeMap::new();
        for (&(a_sum, k_sum), count) in &dp {
            for (&(a, k), count_block) in &blocks {
                if a_sum + a <= u64::from(T) {
                    *next.entry((a_sum + a, k_sum + k)).or_insert_with(BigUint::zero) += count * count_block;
                }
            }
        }
        let mut expected: BTreeMap<(u64, u64), BigUint> = BTreeMap::new();
        for (&(rr, a, k), counts) in &mark_fibres {
            if rr == r {
                let total: u64 = counts.values().sum();
                *expected.entry((u64::from(a), u64::try_from(k).unwrap())).or_insert_with(BigUint::zero) +=
                    BigUint::from(total);
            }
        }
        let nonzero = |m: &BTreeMap<(u64, u64), BigUint>| -> BTreeMap<(u64, u64), BigUint> {
            m.iter().filter(|(_, v)| !v.is_zero()).map(|(k, v)| (*k, v.clone())).collect()
        };
        assert!(nonzero(&next) == nonzero(&expected));
        convolution_checks += expected.len();
        dp = next;
    }
    let info = WordChecks {
        max_total_clock: T,
        valuation_words: words,
        fixed_length_total_injection_cells: all_numerators.len(),
        coefficient_record_words: records,
        actual_record_words: actual,
        actual_odd_trajectory_shortcut_steps: steps,
        record_fibres_checked: record_fibres.len(),
        pointwise_atom_depths: atom_rows.len(),
        record_margin_checks: margin_checks,
        sufficient_margin_witnesses: margin_witnesses,
        complete_first_record_block_sequences: complete,
        independent_mark_convolution_cells: convolution_checks,
        small_cover: SmallCover {
            word_depth: 8,
            total_cap: 13,
            words: cap_words,
            distinct_ternary_residues: cap_residues.len(),
            actual_record_words: cap_records,
            haar_mass: fr(i64::try_from(cap_residues.len()).unwrap(), pw(3, 8)).to_string(),
        },
        atom_rows,
        scope: "All positive compositions through total clock 16; no infinite trajectory classified",
    };
    (info, mark_fibres)
}

#[derive(Serialize)]
struct CoverRow {
    cover_blocks: u32,
    word_depth: u32,
    total_cap: u32,
    valuation_word_count: Number,
    total_tail_probability: String,
    markov_tail_bound: String,
    haar_count_bound: String,
    entropy_cover_bound: String,
}

#[derive(Serialize)]
struct Covers {
    binomial_negative_binomial_matches: usize,
    max_word_depth: u32,
    exact_count_and_cover_checks: usize,
    rows: Vec<CoverRow>,
}

fn binomial_cover_checks() -> Covers {
    const MAX_B: u32 = 64;
    let (alpha, beta) = (alpha(), beta());
    let mut rows = Vec::new();
    for b in 1..=MAX_B {
        let (n, cap) = (8 * b, 13 * b);
        let count = comb(u64::from(cap), u64::from(n));
        let min_word_weight = p().pow(i64::from(n)) * q().pow(i64::from(cap - n));
        assert!(fr(BigInt::from(count.clone()), 1) * min_word_weight <= int(1));
        assert!(fr(BigInt::from(count.clone()), pw(3, n)) <= beta.pow(i64::from(b)));
        let mut numerator = BigUint::zero();
        for k in 0..n {
            numerator += comb(u64::from(cap), u64::from(k)) * BigUint::from(5u8).pow(k) * BigUint::from(3u8).pow(cap - k);
        }
        let tail = fr(BigInt::from(numerator), pw(8, cap));
        assert!(tail <= alpha.pow(i64::from(b)));
        // Independent coefficient sum for the complementary negative-binomial event.
        let mut mass = Fraction::zero();
        for t in n..=cap {
            let top = comb(u64::from(t - 1), u64::from(n - 1)) * BigUint::from(5u8).pow(n) * BigUint::from(3u8).pow(t - n);
            mass += fr(BigInt::from(top), pw(8, t));
        }
        assert!(mass + &tail == int(1));
        rows.push(CoverRow {
            cover_blocks: b,
            word_depth: n,
            total_cap: cap,
            valuation_word_count: number(&count),
            total_tail_probability: tail.to_string(),
            markov_tail_bound: alpha.pow(i64::from(b)).to_string(),
            haar_count_bound: fr(BigInt::from(count), pw(3, n)).to_string(),
            entropy_cover_bound: beta.pow(i64::from(b)).to_string(),
        });
    }
    Covers {
        binomial_negative_binomial_matches: rows.len(),
        max_word_depth: 8 * MAX_B,
        exact_count_and_cover_checks: rows.len(),
        rows,
    }
}

/// Total variation distance of the fine lift of a residue law from its coarse marginal (`coarse_depth` 1).
fn fine_tv(counts: &BTreeMap<i128, u64>, depth: u32) -> Fraction {
    let total: i128 = counts.values().map(|c| i128::from(*c)).sum();
    let (q, l) = (3i128, p3(depth - 1));
    let mut coarse: BTreeMap<i128, i128> = BTreeMap::new();
    let mut occupied: BTreeMap<i128, i128> = BTreeMap::new();
    for (&z, &count) in counts {
        *coarse.entry(z % q).or_insert(0) += i128::from(count);
        *occupied.entry(z % q).or_insert(0) += 1;
    }
    let mut numerator = 0i128;
    for (&z, &count) in counts {
        numerator += (l * i128::from(count) - coarse[&(z % q)]).abs();
    }
    for (a, &count) in &coarse {
        numerator += (l - occupied[a]) * count;
    }
    fr(BigInt::from(numerator), BigInt::from(2 * l * total))
}

#[derive(Serialize)]
struct BridgeRow {
    records: usize,
    clock: u32,
    odd_count: usize,
    word_tuples: u64,
    conditional_fine_lift_tv: String,
    biased_cell_mass: String,
    fair_cell_mass: String,
    high_odd_frequency_region: bool,
}

#[derive(Serialize)]
struct MixtureRow {
    records: usize,
    completed_clock_mass: String,
    truncated_biased_mixture_fine_tv: String,
    average_conditional_fine_tv: String,
    fair_truncated_high_frequency_mass: String,
}

#[derive(Serialize)]
struct Bridges {
    conditional_mark_fibres: usize,
    conditional_residue_cells: u64,
    high_frequency_mark_fibres: u64,
    convexity_checks: usize,
    rows: Vec<BridgeRow>,
    mixtures: Vec<MixtureRow>,
    scope: &'static str,
}

fn bridge_checks(fibres: &Fibres) -> Bridges {
    let mut rows = Vec::new();
    let mut mixtures: BTreeMap<usize, BTreeMap<i128, Fraction>> = BTreeMap::new();
    let mut normalizations: BTreeMap<usize, Fraction> = BTreeMap::new();
    let mut conditional_average: BTreeMap<usize, Fraction> = BTreeMap::new();
    let mut fair_rare_mass: BTreeMap<usize, Fraction> = BTreeMap::new();
    let (mut cells, mut rare_cells) = (0u64, 0u64);
    for (&(r, a_clock, k_odd), counts) in fibres {
        if r < 2 {
            continue;
        }
        let total: u64 = counts.values().sum();
        let n_total = int(i64::try_from(total).unwrap());
        let fair = fr(1, pw(2, a_clock));
        let biased = p().pow(i64::try_from(k_odd).unwrap()) * q().pow(i64::from(a_clock) - i64::try_from(k_odd).unwrap());
        for &count in counts.values() {
            let c = int(i64::try_from(count).unwrap());
            let share = fr(i64::try_from(count).unwrap(), i64::try_from(total).unwrap());
            assert!(&c * &fair / (&n_total * &fair) == share && &c * &biased / (&n_total * &biased) == share);
            cells += 1;
        }
        let distance = fine_tv(counts, u32::try_from(r).unwrap());
        let weight = &n_total * &biased;
        *normalizations.entry(r).or_insert_with(Fraction::zero) += &weight;
        *conditional_average.entry(r).or_insert_with(Fraction::zero) += &weight * &distance;
        let law = mixtures.entry(r).or_default();
        for (&z, &count) in counts {
            *law.entry(z).or_insert_with(Fraction::zero) += int(i64::try_from(count).unwrap()) * &biased;
        }
        let rare = 5 * k_odd >= 3 * usize::try_from(a_clock).unwrap();
        if rare {
            let ratio = &biased / &fair;
            assert!(ratio.pow(5) >= fr(1125, 1024).pow(i64::from(a_clock)));
            assert!(a_clock >= 2 * u32::try_from(r).unwrap());
            *fair_rare_mass.entry(r).or_insert_with(Fraction::zero) += &n_total * &fair;
            rare_cells += 1;
        }
        rows.push(BridgeRow {
            records: r,
            clock: a_clock,
            odd_count: k_odd,
            word_tuples: total,
            conditional_fine_lift_tv: distance.to_string(),
            biased_cell_mass: weight.to_string(),
            fair_cell_mass: (&n_total * &fair).to_string(),
            high_odd_frequency_region: rare,
        });
    }
    let mut mixture_rows = Vec::new();
    for (&r, law) in &mixtures {
        let mass = &normalizations[&r];
        assert!(int(0) < *mass && *mass < int(1) && law.values().sum::<Fraction>() == *mass);
        let mut coarse: BTreeMap<i128, Fraction> = BTreeMap::new();
        for (&z, prob) in law {
            *coarse.entry(z % 3).or_insert_with(Fraction::zero) += prob;
        }
        let r32 = u32::try_from(r).unwrap();
        let denominator = mass * Fraction::from_int(pw(3, r32 - 1));
        let mut sum = Fraction::zero();
        for z in 0..p3(r32) {
            let lz = law.get(&z).cloned().unwrap_or_else(Fraction::zero);
            let cz = coarse.get(&(z % 3)).cloned().unwrap_or_else(Fraction::zero);
            sum += (lz / mass - cz / &denominator).abs();
        }
        let distance = sum / int(2);
        let average = &conditional_average[&r] / mass;
        assert!(distance <= average);
        let rare_mass = fair_rare_mass.get(&r).cloned().unwrap_or_else(Fraction::zero);
        assert!(rare_mass.pow(5) * Fraction::from_int(pw(1125, 2 * r32)) <= Fraction::from_int(pw(1024, 2 * r32)));
        mixture_rows.push(MixtureRow {
            records: r,
            completed_clock_mass: mass.to_string(),
            truncated_biased_mixture_fine_tv: distance.to_string(),
            average_conditional_fine_tv: average.to_string(),
            fair_truncated_high_frequency_mass: rare_mass.to_string(),
        });
    }
    Bridges {
        conditional_mark_fibres: rows.len(),
        conditional_residue_cells: cells,
        high_frequency_mark_fibres: rare_cells,
        convexity_checks: mixture_rows.len(),
        rows,
        mixtures: mixture_rows,
        scope: "Exact fibres and mixtures restricted to completed total clock at most 16; not an infinite-limit estimate",
    }
}

#[derive(Serialize)]
struct Finite<'a> {
    constants: &'a Constants,
    word_and_actual_checks: &'a WordChecks,
    binomial_cover_checks: &'a Covers,
    retained_mark_bridges: &'a Bridges,
}

#[derive(Serialize)]
struct Summary {
    new_kernel_roots: usize,
    reused_kernel_roots_audited: usize,
    valuation_words: u64,
    coefficient_record_words: u64,
    actual_record_words: u64,
    record_margin_checks: u64,
    independent_mark_convolution_cells: usize,
    binomial_cover_checks: usize,
    conditional_mark_fibres: usize,
    conditional_residue_cells: u64,
    explicit_word_depth: u64,
    explicit_coarse_depth: u64,
    explicit_depth_scope: &'static str,
}

#[derive(Serialize)]
struct Report<'a> {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: &'a Summary,
    written_claims: [&'static str; 5],
    analytic_dependencies: [&'static str; 4],
    external_mixing_used: bool,
    not_kernel_formalized: [&'static str; 5],
    not_proved: [&'static str; 4],
    finite_evidence_limits: [&'static str; 3],
    commands: [String; 1],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Printed<'a> {
    status: &'static str,
    finite_summary: &'a Summary,
    manifest_entries: usize,
    conjecture_status: &'static str,
}

/// Python's `json.dumps(value, indent=2)`: pretty text with every non-ASCII character as `\uXXXX`.
fn pretty<T: Serialize>(value: &T) -> String {
    let text = serde_json::to_string_pretty(value).unwrap();
    let mut out = String::new();
    for c in text.chars() {
        if c.is_ascii() {
            out.push(c);
        } else {
            let mut units = [0u16; 2];
            for unit in c.encode_utf16(&mut units) {
                out.push_str(&format!("\\u{unit:04x}"));
            }
        }
    }
    out
}

fn main() {
    let (mut lean, mut threads) = (None, 16i64);
    let mut args = env::args().skip(1);
    let number = |v: String, name: &str| -> i64 { v.parse().unwrap_or_else(|_| panic!("{name} needs an integer")) };
    while let Some(arg) = args.next() {
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| panic!("{name} needs a value"));
        match name.as_str() {
            "--lean" => lean = Some(value()),
            "--threads" => threads = number(value(), "--threads"),
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let inputs = authenticate();
    let build = kernel(&lean, threads);
    let constants = constant_checks();
    println!("Kernel roots, reused injection/margin roots and explicit-depth arithmetic passed.");
    let (words, fibres) = word_checks();
    let covers = binomial_cover_checks();
    let bridges = bridge_checks(&fibres);
    let finite = Finite {
        constants: &constants,
        word_and_actual_checks: &words,
        binomial_cover_checks: &covers,
        retained_mark_bridges: &bridges,
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let summary = Summary {
        new_kernel_roots: build.new_roots,
        reused_kernel_roots_audited: build.reused_roots_audited.len(),
        valuation_words: words.valuation_words,
        coefficient_record_words: words.coefficient_record_words,
        actual_record_words: words.actual_record_words,
        record_margin_checks: words.record_margin_checks,
        independent_mark_convolution_cells: words.independent_mark_convolution_cells,
        binomial_cover_checks: covers.exact_count_and_cover_checks,
        conditional_mark_fibres: bridges.conditional_mark_fibres,
        conditional_residue_cells: bridges.conditional_residue_cells,
        explicit_word_depth: constants.explicit_instance.word_depth,
        explicit_coarse_depth: constants.explicit_instance.coarse_depth,
        explicit_depth_scope: "Constants checked; population not enumerated",
    };
    let mut files: Vec<String> = [
        "docs/RECORD-TILT-SINGULARITY.md",
        "lean/RecordTiltSingularity.lean",
        "src/bin/verify-record-tilt-singularity.rs",
        "lean/RecordCorrectionTail.lean",
        "lean/SyracuseEnergy.lean",
        "src/record_stationarity.rs",
        "src/record_scale_mixing.rs",
        "docs/RECORD-CORRECTION-TAIL.md",
        "docs/RECORD-STATIONARITY.md",
        "docs/RECORD-SCALE-MIXING.md",
        "docs/PROFINITE-ERGODICITY.md",
        "results/record-tilt-singularity/axioms.txt",
        "results/record-tilt-singularity/finite-checks.json",
    ]
    .iter()
    .map(|f| f.to_string())
    .collect();
    files.extend(inputs.0.iter().map(|(name, _)| format!("results/{name}/verification.json")));
    let rec = Report {
        status: "passed",
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel: build,
        authenticated_inputs: inputs,
        finite_summary: &summary,
        written_claims: [
            "Strictly descending biased record process with stationary singular ternary law",
            "Pointwise atom bound and exponential coefficient/actual-record transfer at bias 5/8",
            "Explicit actual canonical biased law has fine-lift TV greater than 1-2^-400 at the stated depths",
            "Exact fixed-clock/count bridge laws are invariant under the bias change",
            "Nearly maximal fine-lift failure occurs in exponentially rare fair-model retained histories",
        ],
        analytic_dependencies: [
            "Previous written maximum-split stationarity",
            "Written finite-stopping and geometric-tail arguments",
            "Kernel numerator injection and record-margin arithmetic",
            "Written counting, conditioning and strong-law assembly",
        ],
        external_mixing_used: false,
        not_kernel_formalized: [
            "Infinite stopping and stationarity",
            "Counting bounds as probability inequalities",
            "Singularity and actual-law approximation",
            "The complete explicit-depth TV theorem",
            "Rare-mark probability limits",
        ],
        not_proved: [
            "Typical fair-mark fine-scale restart",
            "A law for every deterministic orbit",
            "Nonconvergence of any constructed source",
            "Exclusion of all cycles or divergence",
        ],
        finite_evidence_limits: [
            "No enumeration of the depth-2^20 population",
            "Truncated word and bridge populations are reported with their finite scope",
            "The singular biased law is not uniform interval sampling and is not a counterexample to Collatz",
        ],
        commands: [format!("cargo run --release --locked --bin verify-record-tilt-singularity -- --threads {threads}")],
        sha256: Ordered(files.iter().map(|f| (f.clone(), sha(&root(f)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&rec) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Printed {
            status: "passed",
            finite_summary: &summary,
            manifest_entries: files.len(),
            conjecture_status: "unresolved",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Values of Python's `math.comb` and `pow(a, -1, m)`.
    #[test]
    fn helpers_match_python() {
        assert_eq!(comb(13, 8), BigUint::from(1287u32));
        assert_eq!(comb(5, 7), BigUint::zero());
        assert_eq!(comb(52, 5), BigUint::from(2_598_960u32));
        assert_eq!(modinv(3, 8), 3);
        assert_eq!(modinv(16, 6561), 6151);
        assert_eq!(modinv(-5, 9), 7);
    }
}
