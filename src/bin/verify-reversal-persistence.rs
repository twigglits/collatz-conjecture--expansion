//! Endpoint retention, persistent reversals and finite annulus charges: exact rational replays of
//! the retention inequalities, the persistence family and the finite annulus comparisons, the
//! checks of the earlier ordered-weight-drift record, and fresh Lean builds of five files. The real
//! asymptotic deductions are written arguments; a uniform annulus charge and full Collatz remain
//! open. It reproduces the output of the Python script `verify_reversal_persistence.py`.

use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Sub};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-reversal-persistence.rs";
const SOURCE: &str = "lean/ReversalPersistence.lean";
const SOURCES: [&str; 5] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean", "lean/OrderedWeightDrift.lean", SOURCE];
const PRIOR: &str = "results/ordered-weight-drift/verification.json";
const THEOREMS: [&str; 8] = ["reciprocal_retention", "shifted_retention", "half_value_arithmetic",
    "retained_half", "family_horizon", "family_persistent_half", "family_child_ceiling",
    "family_reversal_persists"];

/// A map whose entries keep the order they were inserted in, like a Python dict.
#[derive(Clone)]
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

/// A Python `Counter`: a key keeps the place of its first use.
fn bump(counts: &mut Ordered<u64>, key: &str) {
    match counts.0.iter_mut().find(|(k, _)| k == key) {
        Some((_, v)) => *v += 1,
        None => counts.0.push((key.to_owned(), 1)),
    }
}

/// A JSON integer of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// A JSON float written as Python's `repr`.
struct Flt(f64);

impl Serialize for Flt {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&py_repr(self.0)).unwrap().serialize(serializer)
    }
}

/// Python's `repr(float)`.
fn py_repr(x: f64) -> String {
    assert!(x.is_finite() && x >= 0.0, "unexpected float");
    if x == 0.0 {
        return "0.0".to_string();
    }
    let mut text = format!("{x:e}");
    // Rust breaks an exact tie between two shortest candidates upward, Python to even digits: take
    // the correctly rounded string of the same length (exact, half to even) when it reads back.
    let places = text.split_once('e').unwrap().0.chars().filter(char::is_ascii_digit).count() - 1;
    let exact = format!("{x:.places$e}");
    if exact.parse::<f64>().unwrap() == x {
        text = exact;
    }
    let (mantissa, exp) = text.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    let len = i32::try_from(digits.len()).unwrap();
    if (-4..16).contains(&exp) {
        if exp < 0 {
            format!("0.{}{digits}", "0".repeat(usize::try_from(-exp - 1).unwrap()))
        } else if len <= exp + 1 {
            format!("{digits}{}.0", "0".repeat(usize::try_from(exp + 1 - len).unwrap()))
        } else {
            let point = usize::try_from(exp + 1).unwrap();
            format!("{}.{}", &digits[..point], &digits[point..])
        }
    } else {
        let head = if len == 1 { digits.clone() } else { format!("{}.{}", &digits[..1], &digits[1..]) };
        format!("{head}e{}{:02}", if exp < 0 { '-' } else { '+' }, exp.abs())
    }
}

/// Python's `float(Fraction(n, d))` for positive n, d: the correctly rounded quotient.
fn to_f64(n: &BigInt, d: &BigInt) -> f64 {
    assert!(n.is_positive() && d.is_positive());
    let s = 56 + i64::try_from(d.bits()).unwrap() - i64::try_from(n.bits()).unwrap();
    let num = n << usize::try_from(s.max(0)).unwrap();
    let den = d << usize::try_from((-s).max(0)).unwrap();
    let (q, r) = (&num / &den, &num % &den);
    let sticky = !r.is_zero();
    let shift = q.bits() - 53;
    let mut mant = &q >> shift;
    let rem = &q - (&mant << shift);
    let half = BigInt::one() << (shift - 1);
    let up = match rem.cmp(&half) {
        Ordering::Greater => true,
        Ordering::Equal => sticky || mant.bit(0),
        Ordering::Less => false,
    };
    let mut exp = i64::try_from(shift).unwrap() - s;
    if up {
        mant += 1;
    }
    if mant == BigInt::one() << 53usize {
        mant >>= 1usize;
        exp += 1;
    }
    let mant = mant.to_u64().unwrap();
    let biased = exp + 52 + 1023;
    assert!((1..2047).contains(&biased), "float out of the normal range");
    f64::from_bits((u64::try_from(biased).unwrap() << 52) | (mant & ((1 << 52) - 1)))
}

/// An exact rational, reduced with a positive denominator, like `Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Fr {
    n: BigInt,
    d: BigInt,
}

fn big(x: i64) -> BigInt {
    BigInt::from(x)
}

fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut a, mut b) = (a.abs(), b.abs());
    while !b.is_zero() {
        (a, b) = (b.clone(), a % &b);
    }
    a
}

impl Fr {
    fn new(n: BigInt, d: BigInt) -> Fr {
        assert!(!d.is_zero(), "division by zero");
        let g = gcd(&n, &d);
        let sign = if d.is_negative() { big(-1) } else { big(1) };
        Fr { n: &sign * (n / &g), d: sign * (d / g) }
    }

    fn int(x: BigInt) -> Fr {
        Fr { n: x, d: BigInt::one() }
    }

    fn of(n: i64, d: i64) -> Fr {
        Fr::new(big(n), big(d))
    }

    fn pair(&self) -> [Big; 2] {
        [Big(self.n.clone()), Big(self.d.clone())]
    }
}

impl Add for Fr {
    type Output = Fr;
    fn add(self, o: Fr) -> Fr {
        Fr::new(&self.n * &o.d + &o.n * &self.d, self.d * o.d)
    }
}

impl Sub for Fr {
    type Output = Fr;
    fn sub(self, o: Fr) -> Fr {
        Fr::new(&self.n * &o.d - &o.n * &self.d, self.d * o.d)
    }
}

impl Mul for Fr {
    type Output = Fr;
    fn mul(self, o: Fr) -> Fr {
        Fr::new(self.n * o.n, self.d * o.d)
    }
}

impl Div for Fr {
    type Output = Fr;
    fn div(self, o: Fr) -> Fr {
        Fr::new(self.n * o.d, self.d * o.n)
    }
}

impl PartialOrd for Fr {
    fn partial_cmp(&self, o: &Fr) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Fr {
    fn cmp(&self, o: &Fr) -> Ordering {
        (&self.n * &o.d).cmp(&(&o.n * &self.d))
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn precision() -> BigInt {
    BigInt::one() << 64usize
}

fn pow(base: i64, e: usize) -> BigInt {
    num_traits::pow(big(base), e)
}

fn two_pow(e: usize) -> BigInt {
    BigInt::one() << e
}

fn is_odd(x: &BigInt) -> bool {
    x.bit(0)
}

fn step(n: &BigInt) -> BigInt {
    if is_odd(n) { (n * 3 + 1) >> 1usize } else { n >> 1usize }
}

fn direct(t: usize, mut n: BigInt) -> (BigInt, u64) {
    let mut a = 0;
    for _ in 0..t {
        a += u64::from(is_odd(&n));
        n = step(&n);
    }
    (n, a)
}

/// Adds the lower and upper 2^-64 grid enclosures of a nonnegative value.
fn enclose(acc: &mut [BigInt; 2], value: &Fr) {
    assert!(!value.n.is_negative());
    let prec = precision();
    let (q, r) = (&value.n * &prec / &value.d, &value.n * &prec % &value.d);
    acc[0] += &q;
    acc[1] += q + i64::from(!r.is_zero());
}

#[derive(Serialize)]
struct Enclosure {
    lower: [Big; 2],
    upper: [Big; 2],
}

fn show_enclosure(acc: &[BigInt; 2]) -> Enclosure {
    Enclosure {
        lower: Fr::new(acc[0].clone(), precision()).pair(),
        upper: Fr::new(acc[1].clone(), precision()).pair(),
    }
}

#[derive(Serialize)]
struct RetentionChecks {
    source_range: [u32; 2],
    extra_clock_range: [u32; 2],
}

fn retention_checks(counts: &mut Ordered<u64>) -> RetentionChecks {
    for n in 1..=4096_i64 {
        let (mut x, mut p, mut two) = (big(n), BigInt::one(), BigInt::one());
        for _ in 0..=128 {
            assert!(&two * 3 * &x + &p <= &p * (3 * n + &two));
            assert!(&two * (&x + 1) <= &p * (n + &two));
            assert!(&p * n <= &two * &x);
            if 4 * &two <= big(n) && 4 * n - 1 >= 26 {
                assert!(&two * &x * 32 <= &p * (4 * n - 1) * 9);
                bump(counts, "retained_half_cross_products");
            }
            bump(counts, "direct_endpoint_retention_clocks");
            if is_odd(&x) {
                p *= 3;
            }
            x = step(&x);
            two *= 2;
        }
    }
    RetentionChecks { source_range: [1, 4096], extra_clock_range: [0, 128] }
}

#[derive(Serialize)]
struct FamilyRow {
    j: usize,
    level: usize,
    initial_offset: u32,
    extra_horizon: usize,
    parent_endpoint_bits: u64,
    parent: [Big; 2],
    child: [Big; 2],
    accumulated_negative_enclosure: Enclosure,
    accumulated_negative_lower: [Big; 2],
    accumulated_energy_lower: [Big; 2],
    all_future_parent_charge_upper: [Big; 2],
    charge_to_horizon: [Big; 2],
    charge_to_horizon_upper: [Big; 2],
    initial_negative_over_horizon_charge: [Big; 2],
    required_full_future_multiplier_lower: [Big; 2],
}

#[derive(Serialize)]
struct FamilyChecks {
    rows: Vec<FamilyRow>,
    guaranteed_rectangle_measure_written_formula: [Big; 2],
    scope: &'static str,
}

fn family_checks(counts: &mut Ordered<u64>) -> FamilyChecks {
    let one = || Fr::of(1, 1);
    let mut rows = Vec::new();
    for j in (2..130_usize).step_by(2) {
        let n: BigInt = (pow(64, j) - 1) * 8 / 9;
        let k = 6 * j - 1;
        let r = pow(3, 3 * j - 1);
        let horizon = 3 * j - 5;
        let xx = (&r + 1) >> 2usize;
        let (mut x, a) = direct(k + 6, n.clone());
        let (mut y, b) = direct(k + 6, &n * 3 + 2);
        assert!(x == xx && a == 3 * j as u64 + 1 && y == BigInt::one() && b == 2);
        assert!(a > 1 + b && two_pow(k) <= n && n < two_pow(k + 1));
        let fx = Fr::int(xx.clone());
        let parent = Fr::new(&r * 9, (&r + 1) * 16);
        let child = Fr::of(27, 64);
        let z = parent.clone() * fx.clone() / (fx.clone() + one());
        let mut total_negative = [BigInt::zero(), BigInt::zero()];
        let mut total_energy = [BigInt::zero(), BigInt::zero()];
        let (mut p, mut q, mut two) = (pow(3, usize::try_from(a).unwrap()), pow(3, 1 + usize::try_from(b).unwrap()), big(64));
        let initial_negative = parent.clone() * (parent.clone() - child.clone());
        let (mut horizon_loss, mut horizon_upper) = (one(), one());
        for h in 0..=horizon {
            let av = Fr::new(p.clone(), &two * &x);
            let c = Fr::new(q.clone(), &two * &y);
            let shifted = av.clone() * Fr::int(x.clone()) / Fr::int(&x + 1);
            let pow_h = Fr::int(two_pow(h));
            assert!(two_pow(h) * 4 <= xx);
            assert!(av >= Fr::of(1, 2) && c <= child);
            let diff = av.clone() - c;
            let neg = av.clone() * diff.clone();
            let energy = diff.clone() * diff;
            assert!(neg >= Fr::of(5, 128) && energy >= Fr::of(25, 4096));
            let loss = Fr::of(3, 1) * (parent.clone() - av.clone()) + Fr::of(2, 1) * (z.clone() - shifted.clone());
            let hm1 = pow_h.clone() - one();
            let upper_loss = Fr::of(3, 1) * parent.clone() * hm1.clone() / fx.clone();
            assert!(Fr::of(0, 1) <= loss && loss <= upper_loss);
            let d1 = parent.clone() - av;
            assert!(Fr::of(0, 1) <= d1 && d1 <= parent.clone() * hm1.clone() / (Fr::of(3, 1) * fx.clone()));
            let d2 = z.clone() - shifted;
            assert!(Fr::of(0, 1) <= d2
                && d2 <= parent.clone() * fx.clone() * hm1 / ((fx.clone() + one()) * (fx.clone() + pow_h)));
            enclose(&mut total_negative, &neg);
            enclose(&mut total_energy, &energy);
            bump(counts, "persistent_family_offset_cells");
            if h == horizon {
                horizon_loss = loss;
                horizon_upper = upper_loss;
            }
            if is_odd(&x) {
                p *= 3;
            }
            if is_odd(&y) {
                q *= 3;
            }
            x = step(&x);
            y = step(&y);
            two *= 2;
        }
        let jj = i64::try_from(j).unwrap();
        let negative_lower = Fr::new(total_negative[0].clone(), precision());
        assert!(negative_lower >= Fr::of(5 * (3 * jj - 4), 128));
        assert!(Fr::new(total_energy[0].clone(), precision()) >= Fr::of(25 * (3 * jj - 4), 4096));
        let full_budget_upper = Fr::of(3, 1) * parent.clone() + Fr::of(2, 1) * z;
        assert!(full_budget_upper < Fr::of(45, 16));
        assert!(negative_lower / full_budget_upper.clone() > Fr::of(3 * jj - 4, 72));
        bump(counts, "family_members");
        if [2, 4, 8, 16, 32, 64, 128].contains(&j) {
            rows.push(FamilyRow {
                j,
                level: k,
                initial_offset: 6,
                extra_horizon: horizon,
                parent_endpoint_bits: xx.bits(),
                parent: parent.pair(),
                child: child.pair(),
                accumulated_negative_enclosure: show_enclosure(&total_negative),
                accumulated_negative_lower: Fr::of(5 * (3 * jj - 4), 128).pair(),
                accumulated_energy_lower: Fr::of(25 * (3 * jj - 4), 4096).pair(),
                all_future_parent_charge_upper: full_budget_upper.pair(),
                charge_to_horizon: horizon_loss.pair(),
                charge_to_horizon_upper: horizon_upper.pair(),
                initial_negative_over_horizon_charge: (initial_negative / horizon_loss.clone()).pair(),
                required_full_future_multiplier_lower: Fr::of(3 * jj - 4, 72).pair(),
            });
        }
    }
    let qgeom = Fr::of(1, 4096);
    let rectangle_mass = Fr::of(2, 1) * qgeom.clone() * (one() + Fr::of(2, 1) * qgeom.clone())
        / ((one() - qgeom.clone()) * (one() - qgeom));
    let mut partial = Fr::of(0, 1);
    for m in 0..64_usize {
        partial = partial + Fr::new(big(6 * m as i64 + 2), two_pow(12 * m + 12));
    }
    assert!(Fr::of(0, 1) < partial && partial < rectangle_mass && rectangle_mass < Fr::of(1, 2000));
    FamilyChecks {
        rows,
        guaranteed_rectangle_measure_written_formula: rectangle_mass.pair(),
        scope: "Every listed orbit segment is computed exactly; all-parameter conclusions use the kernel and written proof, not extrapolation.",
    }
}

#[derive(Serialize)]
struct Level {
    level: usize,
    largest_ratio_upper: [Big; 2],
    at_offset: usize,
    float_display_only: Flt,
}

#[derive(Serialize)]
struct Witness {
    level: usize,
    offset: usize,
    negative: [Big; 2],
    charge: [Big; 2],
    ratio: [Big; 2],
    float_display_only: Flt,
}

#[derive(Serialize)]
struct AnnulusChecks {
    max_level: usize,
    max_offset: usize,
    tested_constant: u32,
    precision_denominator: Big,
    levels: Vec<Level>,
    #[serde(rename = "C6_counterexample")]
    c6_counterexample: Witness,
    scope: &'static str,
}

fn annulus_checks(counts: &mut Ordered<u64>) -> AnnulusChecks {
    let (max_level, max_offset) = (10_usize, 96_usize);
    let mut levels = Vec::new();
    let mut exact_witness = None;
    for k in 0..=max_level {
        let size = 1_i64 << k;
        let zero2 = || [BigInt::zero(), BigInt::zero()];
        let mut cells: Vec<([BigInt; 2], [BigInt; 2])> = (0..=max_offset).map(|_| (zero2(), zero2())).collect();
        let (mut exact_negative, mut exact_charge) = (Fr::of(0, 1), Fr::of(0, 1));
        for n in size..2 * size {
            let (mut x, mut y) = (big(n), big(3 * n + 2));
            let (mut a, mut b) = (0_u64, 1_u64);
            let (mut p, mut q) = (BigInt::one(), big(3));
            let mut reversed = false;
            for t in 0..=(k + max_offset) {
                if t >= k {
                    let s = t - k;
                    let av = Fr::new(p.clone(), two_pow(s) * &x);
                    let bv = Fr::new(q.clone(), two_pow(s) * &y);
                    let negative = if reversed {
                        let d = av.clone() - bv;
                        let m = if d > Fr::of(0, 1) { d } else { Fr::of(0, 1) };
                        av.clone() * m
                    } else {
                        Fr::of(0, 1)
                    };
                    let charge = if is_odd(&x) {
                        Fr::of(3, 1) * av / Fr::int(&x * 3 + 1)
                    } else {
                        Fr::of(2, 1) * av * Fr::int(x.clone()) / Fr::int((&x + 1) * (&x + 2))
                    };
                    enclose(&mut cells[s].0, &negative);
                    enclose(&mut cells[s].1, &charge);
                    if (k, s) == (5, 46) {
                        exact_negative = exact_negative + negative;
                        exact_charge = exact_charge + charge;
                    }
                    bump(counts, "exact_annulus_weight_cells");
                }
                a += u64::from(is_odd(&x));
                b += u64::from(is_odd(&y));
                if is_odd(&x) {
                    p *= 3;
                }
                if is_odd(&y) {
                    q *= 3;
                }
                x = step(&x);
                y = step(&y);
                reversed = reversed || a > b;
            }
        }
        let (mut maximum, mut max_at) = (Fr::of(0, 1), 0);
        for (s, (negative, charge)) in cells.iter().enumerate() {
            assert!(charge[0].is_positive());
            assert!(negative[1] <= &charge[0] * 8, "{k} {s}");
            let ratio_upper = Fr::new(negative[1].clone(), charge[0].clone());
            if ratio_upper > maximum {
                maximum = ratio_upper;
                max_at = s;
            }
            bump(counts, "finite_C8_annulus_inequalities");
        }
        levels.push(Level {
            level: k,
            largest_ratio_upper: maximum.pair(),
            at_offset: max_at,
            float_display_only: Flt(float_of(&maximum)),
        });
        if k == 5 {
            let r = exact_negative.clone() / exact_charge.clone();
            assert!(Fr::of(6, 1) < r && r < Fr::of(7, 1));
            let two_size = Fr::of(2 * size, 1);
            exact_witness = Some(Witness {
                level: 5,
                offset: 46,
                negative: (exact_negative / two_size.clone()).pair(),
                charge: (exact_charge / two_size).pair(),
                ratio: r.pair(),
                float_display_only: Flt(float_of(&r)),
            });
        }
        println!("Exact finite annulus comparisons passed: {k}");
    }
    AnnulusChecks {
        max_level,
        max_offset,
        tested_constant: 8,
        precision_denominator: Big(precision()),
        levels,
        c6_counterexample: exact_witness.expect("witness"),
        scope: "Finite rectangle only. No uniform charge constant, escape exclusion, or cycle exclusion follows.",
    }
}

fn float_of(f: &Fr) -> f64 {
    if f.n.is_zero() { 0.0 } else { to_f64(&f.n, &f.d) }
}

#[derive(Serialize)]
struct Replay {
    retention_checks: RetentionChecks,
    persistence_family: FamilyChecks,
    annulus_checks: AnnulusChecks,
    counts: Ordered<u64>,
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: Flt,
    fresh_build: bool,
    native_computation_used: bool,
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
        .stderr(Stdio::inherit())
        .output()
        .expect("could not start lean");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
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
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let roots = axiom_roots(&text);
            assert!(roots.len() == THEOREMS.len());
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReversalPersistence.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root.join(source)),
            command,
            returncode,
            elapsed_seconds: Flt(elapsed),
            fresh_build: true,
            native_computation_used: false,
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Record {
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
    external_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).expect("fits in i64"), now.subsec_micros());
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

fn run() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/reversal-persistence");
    fs::create_dir_all(&out).unwrap();
    let prior: serde_json::Value = serde_json::from_slice(&fs::read(root.join(PRIOR)).unwrap()).unwrap();
    assert!(prior["status"] == "passed");
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{PRIOR} {path}");
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-reversal-persistence-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Ordered(Vec::new());
    let retention_checks = retention_checks(&mut counts);
    let persistence_family = family_checks(&mut counts);
    let annulus_checks = annulus_checks(&mut counts);
    let replay = Replay { retention_checks, persistence_family, annulus_checks, counts: counts.clone() };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/REVERSAL-PERSISTENCE.md", PRIOR, "results/reversal-persistence/replay.json"].map(String::from));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(vec![(PRIOR.to_string(), hashes.len())]),
        kernel_scope: [
            "All-clock original and shifted endpoint retention inequalities.",
            "Integer arithmetic for a parent value at least one half.",
            "All-parameter horizon h<=6m+1, persistent parent lower bound, child upper bound, and historical reversal.",
        ],
        written_scope: [
            "Real weight factorization and bounds on parent losses over a block of future steps.",
            "At every family clock in the stated horizon, negative product >=5/128 and squared difference >=25/4096.",
            "No uniform pointwise charge to fixed future blocks, or to horizons with 2^h/X tending to zero.",
            "No uniform charge of one cell's accumulated negative drift to all of that parent's future losses.",
            "The guaranteed persistence rectangles have finite total source/offset measure; no all-time family integrability is asserted.",
            "A uniform whole-annulus charge with constant C would imply limsup Cesaro energy <=1/2+121*C/10.",
        ],
        finite_scope: counts,
        external_scope: "No new external input adopted or replayed. Only the conditional escape implication reuses the earlier packing/rigidity/PLD route.",
        not_proved: [
            "Any whole-annulus charge constant valid at all offsets and levels.",
            "Bounded late-offset energies or reversal Cesaro means.",
            "Exclusion of escape, additional positive cycles, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: reversal persistence; integrated charge and Collatz remain open.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(numerator, denominator, text)`: the text is Python's `repr(float(Fraction(numerator, denominator)))`,
    /// recorded on 2026-12-02 with Python 3.15.2. The last six are exact ties between two equally
    /// short digit strings, where Python takes the even digit.
    const CASES: &[(&str, &str, &str)] = &[
        ("1", "3", "0.3333333333333333"),
        ("2", "3", "0.6666666666666666"),
        ("1", "10", "0.1"),
        ("22", "7", "3.142857142857143"),
        ("1", "1", "1.0"),
        ("3", "1", "3.0"),
        ("5", "2", "2.5"),
        ("1", "1024", "0.0009765625"),
        ("123456789", "1000", "123456.789"),
        ("1", "10000", "0.0001"),
        ("1", "100000", "1e-05"),
        ("9999", "100000000", "9.999e-05"),
        ("1000000000000000", "1", "1000000000000000.0"),
        ("10000000000000000", "1", "1e+16"),
        ("123456789012345678", "1", "1.2345678901234568e+17"),
        ("10000000000000000000000", "1", "1e+22"),
        ("100000000000000000000000", "1", "1e+23"),
        ("10000000000000000000000000000000000000001", "300000000000000000000", "3.333333333333333e+19"),
        ("1000000000000000000000000000000", "7", "1.4285714285714285e+29"),
        ("7", "1000000000000000000000000000000", "7e-30"),
        ("9007199254740993", "1", "9007199254740992.0"),
        ("9007199254740995", "1", "9007199254740996.0"),
        ("18014398509481986", "1", "1.8014398509481984e+16"),
        ("18014398509481990", "1", "1.801439850948199e+16"),
        ("9007199254740993", "1152921504606846976", "0.0078125"),
        ("1152921504606846975", "1152921504606846976", "1.0"),
        ("9007199254740991", "9007199254740992", "0.9999999999999999"),
        ("9007199254740991", "18014398509481984", "0.49999999999999994"),
        ("1", "3541774862152233910272", "2.8234431575143343e-22"),
        ("1606938044258990275541962092341162602522202993782792835301377", "1267650600228229401496703205376", "1.2676506002282294e+30"),
        ("147808829414345923316083210206383297601", "1237940039285380274899124224", "119399021538.77406"),
        ("1237940039285380274899124224", "147808829414345923316083210206383297601", "8.375278014110497e-12"),
        ("6607568163248772", "1000000000000000", "6.607568163248772"),
        ("943031", "370338", "2.546406255906766"),
        ("431070", "77506", "5.561762960286946"),
        ("2840337899951654563", "9909317588894716111", "0.2866330475808744"),
        ("1304430920580166574", "14111308267392956122", "0.09243869497162918"),
        ("1947146410468161", "1", "1947146410468161.0"),
        ("3643104348543791", "1", "3643104348543791.0"),
        ("2298781706642411", "1", "2298781706642411.0"),
        ("13246749996004529", "1", "1.3246749996004528e+16"),
        ("277361944029775839566949533001799539", "3645222057274358050", "7.608917637164955e+16"),
        ("1147760783975972329506868312666155838", "12184073805324043319", "9.420172614798494e+16"),
        ("13228416947542120006", "865203956605886756156246230049240880", "1.5289362521452107e-17"),
        ("18317884726891516278", "211798856545839348294541838000852563", "8.648717479231055e-17"),
        ("7190298549164917", "4", "1797574637291229.2"),
        ("7190298549164919", "4", "1797574637291229.8"),
        ("4503599627370501", "4", "1125899906842625.2"),
        ("9007199254740987", "4", "2251799813685246.8"),
        ("6000000000000001", "4", "1500000000000000.2"),
        ("6000000000000007", "4", "1500000000000001.8"),
    ];

    #[test]
    fn float_conversion_and_text_match_python() {
        for (n, d, want) in CASES {
            let (n, d) = (BigInt::from_str(n).unwrap(), BigInt::from_str(d).unwrap());
            assert_eq!(py_repr(to_f64(&n, &d)), *want, "{n}/{d}");
        }
    }
}
