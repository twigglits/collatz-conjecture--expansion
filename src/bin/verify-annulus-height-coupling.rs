//! Exact actual-annulus height arithmetic and count-return transport: for every clock t below 20
//! the even annulus [2^t, 2^(t+1)) is replayed pair by pair (affine identities, mass and count
//! identities, height-gap bound), first count-return prefixes are enumerated and their lifted
//! progression energies transported exactly, a finite progression-bias witness is checked, prior
//! records are authenticated and the Lean sources are rebuilt fresh. The logarithm columns are
//! floating diagnostics only. It reproduces the output of the Python script
//! `verify_annulus_height_coupling.py`.
//!
//! Floating point: `f64::ln` calls the C library's `log`, as Python's `math.log` does, so on one
//! machine the bits agree (this holds on the machine where the two were compared). Every logarithm
//! argument is an integer below 2^53, which Python converts to the same double.

use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-annulus-height-coupling.rs";
const OUT_DIR: &str = "results/annulus-height-coupling";
const SOURCE: &str = "lean/AnnulusHeightCoupling.lean";
const SOURCES: [&str; 5] = [
    "CollatzAffine.lean", "lean/CoalescenceTail.lean", "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean", SOURCE,
];
const PRIOR: &str = "results/count-return-control/verification.json";
const THEOREMS: [&str; 12] = [
    "height_affine_identity", "height_lift", "height_annulus_lower", "height_gap_lift",
    "height_gap_bound", "total_constant", "total_interleave", "annulus_height_gap_mass",
    "weight_children", "parity_mass_recurrence", "signed_even_count_mass",
    "annulus_signed_count_mass",
];

/// An ordered map, like a Python dict.
#[derive(Clone, Default)]
struct Ordered<T>(Vec<(String, T)>);

impl<T: Serialize> Serialize for Ordered<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

impl Ordered<u64> {
    /// Counts in the order of their first increment, like a Python `Counter`.
    fn add(&mut self, key: &str) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 = entry.1.checked_add(1).expect("no overflow"),
            None => self.0.push((key.to_owned(), 1)),
        }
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

/// Python's `repr` of a float: shortest round-trip digits, exponent form below 1e-4 or from 1e16.
fn py_repr(x: f64) -> String {
    assert!(x.is_finite());
    let mut sci = format!("{x:e}");
    // Among shortest digit strings Python takes the one nearest the exact value (ties to even);
    // Rust's exact formatting does that, so prefer it when it reads back to the same double.
    let digit_count = sci.split_once('e').unwrap().0.chars().filter(char::is_ascii_digit).count();
    let exact = format!("{:.*e}", digit_count - 1, x);
    if exact.parse::<f64>() == Ok(x) {
        sci = exact;
    }
    let (mantissa, exponent) = sci.split_once('e').unwrap();
    let exponent: i32 = exponent.parse().unwrap();
    let (sign, mantissa) = match mantissa.strip_prefix('-') {
        Some(m) => ("-", m),
        None => ("", mantissa),
    };
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    if !(-4..16).contains(&exponent) && x != 0.0 {
        let fraction = if digits.len() > 1 { format!(".{}", &digits[1..]) } else { String::new() };
        let esign = if exponent < 0 { '-' } else { '+' };
        return format!("{sign}{}{fraction}e{esign}{:02}", &digits[..1], exponent.abs());
    }
    let body = if exponent < 0 {
        format!("0.{}{digits}", "0".repeat(usize::try_from(-exponent - 1).unwrap()))
    } else {
        let point = usize::try_from(exponent).unwrap() + 1;
        let padded = format!("{digits:0<point$}");
        let fraction = if padded.len() > point { &padded[point..] } else { "0" };
        format!("{}.{fraction}", &padded[..point])
    };
    format!("{sign}{body}")
}

/// A float written as Python's `json.dumps` writes it.
struct PyFloat(f64);

impl Serialize for PyFloat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&py_repr(self.0)).unwrap().serialize(serializer)
    }
}

/// An integer of any size as a JSON number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn j(v: i128) -> J {
    J(BigInt::from(v))
}

/// An exact rational, reduced with a positive denominator, like `Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Fr {
    n: BigInt,
    d: BigInt,
}

fn gcd(a: BigUint, b: BigUint) -> BigUint {
    let (mut a, mut b) = (a, b);
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Fr {
    fn new(n: BigInt, d: BigInt) -> Fr {
        assert!(!d.is_zero());
        let g = BigInt::from(gcd(n.magnitude().clone(), d.magnitude().clone()));
        let (mut n, mut d) = if g.is_zero() { (n, d) } else { (n / &g, d / &g) };
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Fr { n, d }
    }
    fn of(n: i128, d: i128) -> Fr {
        Fr::new(BigInt::from(n), BigInt::from(d))
    }
    fn add(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn le(&self, o: &Fr) -> bool {
        &self.n * &o.d <= &o.n * &self.d
    }
    fn ratio(&self) -> [J; 2] {
        [J(self.n.clone()), J(self.d.clone())]
    }
}

// Machine integers below: every operation is checked, since release builds wrap silently.
fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}

fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("no overflow")
}

fn sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b).expect("no overflow")
}

fn p3(e: u32) -> i128 {
    3_i128.checked_pow(e).expect("no overflow")
}

fn p2(e: u32) -> i128 {
    1_i128.checked_shl(e).filter(|v| *v > 0).expect("no overflow")
}

/// An integer below 2^53 as the double Python's `math.log` would convert it to.
fn fl(x: i128) -> f64 {
    assert!(x.abs() < 1 << 53);
    x as f64
}

fn step(n: i128) -> i128 {
    if n & 1 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

fn direct(t: u32, mut n: i128) -> (i128, u32) {
    let mut a = 0;
    for _ in 0..t {
        a += u32::try_from(n & 1).unwrap();
        n = step(n);
    }
    (n, a)
}

fn f(t: u32, n: i128) -> Fr {
    let (x, a) = direct(t, n);
    assert!(x > 0);
    Fr::new(BigInt::from(3).pow(a), BigInt::from(2).pow(t) * BigInt::from(x))
}

#[derive(Serialize)]
struct LogDiagnostics {
    mean_log_ratio: PyFloat,
    mean_absolute_log_ratio: PyFloat,
    mean_absolute_log_residual: PyFloat,
}

#[derive(Serialize)]
struct AnnulusRow {
    clock: u32,
    source_annulus: [J; 2],
    even_pair_count: J,
    normalized_height_gap_mean: [J; 2],
    normalized_height_gap_bound: [J; 2],
    signed_count_gap_mean: [J; 2],
    absolute_count_gap_mean: [J; 2],
    balanced_pairs: u64,
    floating_log_diagnostics_not_certificate: LogDiagnostics,
}

fn annulus_checks(counts: &mut Ordered<u64>) -> Vec<AnnulusRow> {
    let mut rows = Vec::new();
    for t in 1..20_u32 {
        let (n_, three) = (p2(t), p3(t));
        let (mut gap_sum, mut correction_sum, mut signed_count, mut absolute_count) = (0, 0, 0, 0);
        let mut balanced = 0_u64;
        let (mut log_sum, mut abs_log_sum, mut log_error_sum) = (0.0_f64, 0.0_f64, 0.0_f64);
        for r in 0..n_ / 2 {
            let m = add(n_, 2 * r);
            let (xx, a) = direct(t, m);
            let (yy, b) = direct(t, m + 1);
            let (hx, hy) = (mul(p3(t - a), xx), mul(p3(t - b), yy));
            let qx = mul(p3(t - a), sub(mul(n_, xx), mul(p3(a), m)));
            let qy = mul(p3(t - b), sub(mul(n_, yy), mul(p3(b), m + 1)));
            assert!(qx >= 0 && qy >= 0 && hx >= three && hy >= three);
            assert!(mul(n_, hx) == add(mul(three, m), qx) && mul(n_, hy) == add(mul(three, m + 1), qy));
            assert!(mul(n_, (hy - hx).abs()) <= add(add(three, qx), qy));
            gap_sum = add(gap_sum, (hy - hx).abs());
            correction_sum = add(correction_sum, add(qx, qy));
            let diff = i128::from(b) - i128::from(a);
            signed_count += diff;
            absolute_count += diff.abs();
            balanced += u64::from(xx == yy && a == b);
            counts.add("actual_even_annulus_pairs");
            // Diagnostic output only; these floats make no verification decisions.
            let logarithm = fl(yy).ln() - fl(xx).ln();
            log_sum += logarithm;
            abs_log_sum += logarithm.abs();
            log_error_sum += (logarithm - fl(diff) * 3.0_f64.ln()).abs();
            if r < 4 {
                let residue = 2 * r;
                let (x0, a0) = direct(t, residue);
                let (y0, b0) = direct(t, residue + 1);
                for q in [0, 1, 7, (1 << 32) + 1] {
                    let (x, aa) = direct(t, add(mul(n_, q), residue));
                    let (y, bb) = direct(t, add(mul(n_, q), residue + 1));
                    assert!((x, aa) == (add(mul(p3(a0), q), x0), a0));
                    assert!((y, bb) == (add(mul(p3(b0), q), y0), b0));
                    let lhs = sub(mul(p3(t - bb), y), mul(p3(t - aa), x)).abs();
                    assert!(lhs == sub(mul(p3(t - b0), y0), mul(p3(t - a0), x0)).abs());
                    counts.add("height_gap_quotient_lifts");
                }
            }
        }
        assert!(add(mul(2, correction_sum), p2(t) * p3(t)) == p2(3 * t));
        assert!(mul(mul(2, n_), gap_sum) <= p2(3 * t));
        assert!(signed_count == n_ / 2);
        let mean_gap = Fr::of(mul(2, gap_sum), mul(n_, three));
        let bound = Fr::of(p2(t), three);
        assert!(mean_gap.le(&bound));
        let count_ratio = |c: i128| Fr::of(mul(2, c), n_).ratio();
        rows.push(AnnulusRow {
            clock: t,
            source_annulus: [j(n_), j(2 * n_)],
            even_pair_count: j(n_ / 2),
            normalized_height_gap_mean: mean_gap.ratio(),
            normalized_height_gap_bound: bound.ratio(),
            signed_count_gap_mean: count_ratio(signed_count),
            absolute_count_gap_mean: count_ratio(absolute_count),
            balanced_pairs: balanced,
            floating_log_diagnostics_not_certificate: LogDiagnostics {
                mean_log_ratio: PyFloat(2.0 * log_sum / fl(n_)),
                mean_absolute_log_ratio: PyFloat(2.0 * abs_log_sum / fl(n_)),
                mean_absolute_log_residual: PyFloat(2.0 * log_error_sum / fl(n_)),
            },
        });
        counts.add("exact_annulus_mass_and_count_identities");
        println!("Exact actual-annulus height comparison passed: {t}");
    }
    rows
}

/// (clock, residue, count, endpoint of n, endpoint of n+1)
type Prefix = (u32, i128, u32, i128, i128);

fn first_returns(counts: &mut Ordered<u64>) -> (Vec<Prefix>, Vec<Prefix>) {
    // Condition on an initial even input; expose higher source bits fairly.
    let mut live: Vec<(i128, i128, i128, u32, u32)> = vec![(0, 0, 2, 0, 1)];
    let mut returns = Vec::new();
    for t in 1..14_u32 {
        let mut next = Vec::new();
        for (r, x, y, a, b) in live {
            assert!(a < b);
            for bit in [0, 1] {
                let rr = add(r, mul(bit, p2(t)));
                let (mut xx, mut yy) = (add(x, mul(bit, p3(a))), add(y, mul(bit, p3(b))));
                let aa = a + u32::try_from(xx & 1).unwrap();
                let bb = b + u32::try_from(yy & 1).unwrap();
                (xx, yy) = (step(xx), step(yy));
                if aa == bb {
                    assert!(yy <= xx);
                    assert!(direct(t + 1, rr) == (xx, aa));
                    assert!(direct(t + 1, rr + 1) == (yy, bb));
                    returns.push((t + 1, rr, aa, xx, yy));
                    counts.add("enumerated_first_count_return_prefixes");
                } else {
                    assert!(aa < bb);
                    next.push((rr, xx, yy, aa, bb));
                }
                counts.add("first_return_tree_edges");
            }
        }
        live = next;
    }
    let nonfused: Vec<Prefix> = returns.iter().filter(|row| row.3 != row.4).copied().collect();
    assert!(!nonfused.is_empty());
    let selected = nonfused.into_iter().take(64).collect();
    (returns, selected)
}

#[derive(Serialize)]
struct TransportRow {
    prefix_clock: u32,
    residue: J,
    common_count: u32,
    base_endpoints: [J; 2],
    source_level: u32,
    later_offset: u32,
    progression_step: J,
    source_energy: [J; 2],
    progression_energy: [J; 2],
    exact_transport_multiplier: [J; 2],
    binary_branch_mass: [J; 2],
}

#[derive(Serialize)]
struct Transport {
    first_returns_through_depth: u32,
    all_return_prefix_count: usize,
    nonfused_prefixes_used: usize,
    selected_nonzero_transports: Vec<TransportRow>,
    scope: &'static str,
}

fn transport_checks(counts: &mut Ordered<u64>) -> Transport {
    let (all_returns, selected) = first_returns(counts);
    let mut rows = Vec::new();
    for &(tau, r, a, x0, y0) in &selected {
        assert!(r % 2 == 0 && 0 < r && r < p2(tau) && x0 > y0 && y0 > 0);
        let lam = Fr::of(p3(a), p2(tau));
        for extra in [0_u32, 2] {
            let (k, q_) = (tau + extra, p2(extra));
            let (aa, mm) = (p2(k), mul(p3(a), q_));
            assert!(Fr::of(mm, 1) == lam.mul(&Fr::of(aa, 1)));
            for offset in [0_u32, 3, 8] {
                let (h, t) = (k + offset - tau, k + offset);
                let (mut source_energy, mut progression_energy) = (Fr::of(0, 1), Fr::of(0, 1));
                for q in q_..2 * q_ {
                    let n = add(mul(p2(tau), q), r);
                    let (xx, yy) = (add(mul(p3(a), q), x0), add(mul(p3(a), q), y0));
                    assert!(aa <= n && n + 1 < 2 * aa);
                    assert!(add(mm, x0) <= xx && xx < add(mul(2, mm), x0) && (xx - x0) % p3(a) == 0);
                    assert!(direct(tau, n) == (xx, a) && direct(tau, n + 1) == (yy, a));
                    let original = f(t, n).sub(&f(t, n + 1));
                    let induced = f(h, xx).sub(&f(h, yy));
                    assert!(original == lam.mul(&induced));
                    source_energy = source_energy.add(&Fr::of(aa, 1).mul(&original.mul(&original)));
                    progression_energy =
                        progression_energy.add(&Fr::of(mm, 1).mul(&induced.mul(&induced)));
                    counts.add("exact_lifted_weight_factorizations");
                }
                assert!(source_energy == lam.mul(&progression_energy));
                assert!(lam.mul(&Fr::of(1, p3(a))) == Fr::of(1, p2(tau)));
                counts.add("exact_progression_energy_transports");
                if rows.len() < 12 && !source_energy.n.is_zero() {
                    rows.push(TransportRow {
                        prefix_clock: tau,
                        residue: j(r),
                        common_count: a,
                        base_endpoints: [j(x0), j(y0)],
                        source_level: k,
                        later_offset: offset,
                        progression_step: j(p3(a)),
                        source_energy: source_energy.ratio(),
                        progression_energy: progression_energy.ratio(),
                        exact_transport_multiplier: lam.ratio(),
                        binary_branch_mass: Fr::of(1, p2(tau)).ratio(),
                    });
                }
            }
        }
    }
    Transport {
        first_returns_through_depth: 14,
        all_return_prefix_count: all_returns.len(),
        nonfused_prefixes_used: selected.len(),
        selected_nonzero_transports: rows,
        scope: "Progression averages retained exactly. No interval averaging estimate is asserted.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-annulus-height-')`.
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
    let path = env::temp_dir().join(format!("collatz-annulus-height-{suffix}"));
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
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(roots.len() == THEOREMS.len());
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (_, axioms) in &roots {
                assert!(axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            }
        }
        // `round(seconds, 3)`: the exact binary value rounded to three decimals.
        let elapsed: f64 = format!("{:.3}", start.elapsed().as_secs_f64()).parse().unwrap();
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
struct Witness {
    prefix_clock: u32,
    residue: u32,
    common_count: u32,
    continuation_clock: u32,
    progression_pair: [u32; 2],
    containing_interval: [u32; 2],
    progression_spacing: u32,
    required_multiplier: [J; 2],
    scope: &'static str,
}

fn progression_bias_witness(counts: &mut Ordered<u64>) -> Witness {
    let (tau, residue, common_count, h) = (10_u32, 200_i128, 4_u32, 128_u32);
    for t in 1..tau {
        assert!(direct(t, residue).1 != direct(t, residue + 1).1);
    }
    assert!(direct(tau, residue) == (17, common_count));
    assert!(direct(tau, residue + 1) == (16, common_count));
    assert!(direct(tau, p2(tau) + residue) == (98, common_count));
    assert!(direct(tau, p2(tau) + residue + 1) == (97, common_count));
    let mut numerators = std::collections::BTreeMap::new();
    for n in 97..179_i128 {
        let (endpoint, a) = direct(h, n);
        assert!(endpoint == 1 || endpoint == 2);
        let value = BigInt::from(2 / endpoint) * BigInt::from(3).pow(a);
        assert!(Fr::new(value.clone(), BigInt::from(2).pow(h + 1)) == f(h, n));
        numerators.insert(n, value);
        counts.add("progression_bias_cycle_endpoints");
    }
    let top = BigInt::from(81) * (&numerators[&98] - &numerators[&97]).pow(2);
    let bottom: BigInt = (98..179_i128).map(|x| (&numerators[&x] - &numerators[&(x - 1)]).pow(2)).sum();
    let required = Fr::new(top, bottom);
    assert!(required == Fr::of(10453976883, 926254009) && required.n > BigInt::from(11) * &required.d);
    Witness {
        prefix_clock: tau,
        residue: 200,
        common_count,
        continuation_clock: h,
        progression_pair: [98, 97],
        containing_interval: [98, 179],
        progression_spacing: 81,
        required_multiplier: required.ratio(),
        scope: "Exact finite counterexample to C<=11 for this progression comparison, not to all finite C.",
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
    annulus_checks: Vec<AnnulusRow>,
    return_transport: Transport,
    progression_bias_witness: Witness,
    counts: Ordered<u64>,
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 6],
    finite_scope: Ordered<u64>,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: Value = serde_json::from_str(&fs::read_to_string(root(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(*expected == digest(&root(path)).as_str(), "{PRIOR} {path}");
    }
    let (version, builds) = build_lean();
    let mut counts = Ordered::default();
    let annulus = annulus_checks(&mut counts);
    let transport = transport_checks(&mut counts);
    let witness = progression_bias_witness(&mut counts);
    let replay = Replay {
        annulus_checks: annulus,
        return_transport: transport,
        progression_bias_witness: witness,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([
        SELF_PATH, "docs/ANNULUS-HEIGHT-COUPLING.md", "docs/COUNT-RETURN-CONTROL.md", PRIOR,
        "results/annulus-height-coupling/replay.json",
    ].map(str::to_owned));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(vec![(PRIOR.to_owned(), hashes.len())]),
        kernel_scope: [
            "Scaled endpoint affine identity, lower bound, gap periodicity, and cross-multiplied gap bound.",
            "All-depth actual-annulus normalized-height difference mass bound.",
            "Two-child odd-count identity, parity mass recurrence, and exact signed count mean one on the even annulus.",
        ],
        written_scope: [
            "Actual-annulus mean |log(Y/X)-(b-a)*log(3)| <=(2/3)^t.",
            "Actual logarithmic height separation has bounded first moment and a uniform integrated threshold-disagreement budget.",
            "Signed logarithmic height mean tends to log(3); combined with earlier coalescence, first-mean convergence and uniform integrability fail.",
            "Every fractional logarithmic height moment of order below one tends to zero at the stated rate.",
            "Expected sum of D_j^(1/16) over all Haar count-return cycles <=(512/3)*(1+6404*C_star).",
            "Exact continuation factorization transports a source residue to a progression of spacing 3^a, retaining multiplier 3^a/2^tau.",
        ],
        finite_scope: counts,
        floating_scope: "Logarithm table columns are diagnostic only; they make no verification decisions.",
        external_scope: "No new external theorem or package. Probability consequences reuse the previous written count-return proof.",
        not_proved: [
            "A uniform bound comparing the actual progression energies to interval energies.",
            "Control at arbitrary later clocks from the source-boundary logarithmic estimate alone.",
            "A bounded energy subsequence, absence of escape, other-cycle exclusion, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("PASS: actual-annulus height coupling; weighted progression control and Collatz remain open.");
}

#[cfg(test)]
mod tests {
    /// `(bits, text)`: the double with these bits and Python's `repr` of it, recorded on 2026-12-02
    /// with Python 3.15.2. Six of them (near 1.1e15 to 2.3e15, ending in .2 or .8) are exact ties
    /// between two equally short digit strings, where Python takes the even digit.
    const CASES: &[(u64, &str)] = &[
        (0x0000000000000000, "0.0"),
        (0x8000000000000000, "-0.0"),
        (0x3ff0000000000000, "1.0"),
        (0xbff0000000000000, "-1.0"),
        (0x3fb999999999999a, "0.1"),
        (0x3fe0000000000000, "0.5"),
        (0x4008000000000000, "3.0"),
        (0x3fd3333333333333, "0.3"),
        (0x3fe5555555555555, "0.6666666666666666"),
        (0x4059000000000000, "100.0"),
        (0x4132d68700000000, "1234567.0"),
        (0x40fe240c9fbe76c9, "123456.789"),
        (0x3ee4f8b588e368f1, "1e-05"),
        (0x3e8421f5f40d8376, "1.5e-07"),
        (0x3f1a36e2eb1c432d, "0.0001"),
        (0x3f202e4b6ce5dc68, "0.00012345"),
        (0x3f1a36371ea531a8, "9.999e-05"),
        (0x3f1a36e2eb1c432f, "0.00010000000000000003"),
        (0x430c6bf526340000, "1000000000000000.0"),
        (0x430c6bf52633ffff, "999999999999999.9"),
        (0x4341c37937e07fff, "9999999999999998.0"),
        (0x4341c37937e08000, "1e+16"),
        (0x434aa535d3d0c000, "1.5e+16"),
        (0x437b69b4ba630f35, "1.2345678901234568e+17"),
        (0x4480f0cf064dd592, "1e+22"),
        (0x44b52d02c7e14af6, "1e+23"),
        (0x442b1ae4d6e2ef50, "2.5e+20"),
        (0x54b249ad2594c37d, "1e+100"),
        (0x0000000000000001, "5e-324"),
        (0x0010000000000000, "2.2250738585072014e-308"),
        (0x7fefffffffffffff, "1.7976931348623157e+308"),
        (0x400921fb54442d18, "3.141592653589793"),
        (0xc005bf0a8b145769, "-2.718281828459045"),
        (0x3ff9c041f7ed8d33, "1.6094379124341003"),
        (0x3fe058aefa811450, "0.5108256237659905"),
        (0x3fe058aefa811450, "0.5108256237659905"),
        (0x401a6e26593cfa21, "6.607568163248772"),
        (0x4340000000000000, "9007199254740992.0"),
        (0x4330000000000000, "4503599627370496.0"),
        (0x4330000000000002, "4503599627370498.0"),
        (0x43198b89d6da1b75, "1797574637291229.2"),
        (0x43198b89d6da1b77, "1797574637291229.8"),
        (0x4310000000000005, "1125899906842625.2"),
        (0x431ffffffffffffb, "2251799813685246.8"),
        (0xc31550f7dca70001, "-1500000000000000.2"),
        (0x431550f7dca70007, "1500000000000001.8"),
        (0x32f2addc314b697d, "2.8379047992714515e-63"),
        (0x53f587887673a06f, "2.8741609274213563e+96"),
        (0x13cbc3427ab93ca2, "2.5771239179302936e-213"),
        (0x45d5ec17d9385f65, "2.713841728444778e+28"),
        (0x5f1c1146003c67f7, "1.4355594846962841e+150"),
        (0x0e477cd4b1cb37c1, "7.04486191415594e-240"),
        (0x2f1210ccdecc4483, "5.951606438356829e-82"),
        (0x4115fb42bac464fe, "360144.68238981056"),
        (0x74e274b5452dc9f4, "1.0824836875338284e+255"),
        (0x5756bc395c168caf, "5.467617619795597e+112"),
        (0x78fd353dfe09d716, "6.320297823713143e+274"),
        (0x4508595218c8d997, "3.6795030883321297e+24"),
        (0x3ec0e0723425a784, "2.011864496488779e-06"),
        (0x6acbd09072f25e0a, "2.790625070890396e+206"),
    ];

    #[test]
    fn py_repr_matches_python() {
        for (bits, want) in CASES {
            assert_eq!(super::py_repr(f64::from_bits(*bits)), *want, "{bits:016x}");
        }
    }
}
