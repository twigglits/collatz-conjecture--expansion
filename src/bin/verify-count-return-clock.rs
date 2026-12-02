//! Exact arithmetic and finite-law checks for the written square-root clock bound: valuation and
//! wait-cost identities, exact holding-time expectations, independent rational walk systems and
//! clock envelopes, stopped prefixes of actual integer paths, the integer horizon comparison, an
//! exact replay of the expanding return family, authentication of prior records, and a fresh
//! standalone Lean build with a fifteen-root axiom audit. No floating arithmetic is used in
//! verification decisions. It reproduces the output of the Python script
//! `verify_count_return_clock.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-count-return-clock.rs";
const OUT_DIR: &str = "results/count-return-clock";
const SOURCE: &str = "lean/CountReturnClock.lean";
const PRIOR: [&str; 3] = [
    "results/count-return-control/verification.json",
    "results/coalescence-energy-caps/verification.json",
    "results/annulus-height-coupling/verification.json",
];
const THEOREMS: [&str; 15] = [
    "odd_power_mod_eight", "odd_exponent_cofactor", "first_square_cofactor",
    "square_cofactor_step", "dyadic_exponent_cofactor", "odd_cofactor_not_next_power",
    "halve_mass_zero", "halve_mass_rec", "halve_mass_lt", "halve_mass_le", "cost_mass_bound",
    "green_boundaries", "green_equation", "green_cap", "stopped_clock_budget",
];

/// An integer of any size as a JSON number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// `rational(x)`: `[numerator, denominator]`.
fn rational(x: &Fraction) -> [J; 2] {
    [J(x.numerator().clone()), J(x.denominator().clone())]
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

fn pow3(n: u64) -> BigUint {
    BigUint::from(3u32).pow(u32::try_from(n).unwrap())
}

fn two_pow(n: u64) -> BigUint {
    BigUint::one() << n
}

/// 2-adic valuation of a positive integer.
fn v2(n: u64) -> u64 {
    assert!(n != 0);
    u64::from(n.trailing_zeros())
}

fn coefficient_v(d: u64) -> u64 {
    assert!(d > 0);
    if d % 2 == 1 { 1 } else { 2 + v2(d) }
}

fn step_u64(n: u64) -> u64 {
    if n & 1 == 1 { (3 * n + 1) / 2 } else { n / 2 }
}

fn step_big(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1u32 } else { n >> 1u32 }
}

fn isqrt(n: u64) -> u64 {
    let (mut low, mut high) = (0u64, 1u64 << 32);
    while high - low > 1 {
        let mid = (low + high) / 2;
        if mid * mid <= n { low = mid } else { high = mid }
    }
    low
}

fn arithmetic_checks(counts: &mut Counter) {
    let mut power = BigUint::one();
    for d in 1..=8192u64 {
        power *= 3u32;
        let minus = &power - 1u32;
        let actual = minus.trailing_zeros().unwrap();
        assert_eq!(actual, coefficient_v(d));
        let cofactor = &minus >> actual;
        assert!(cofactor.bit(0) && (two_pow(actual) * &cofactor) == minus);
        counts.add("exact_coefficient_valuations", 1);
    }
    for j in 0..11u64 {
        for u in (1..64u64).step_by(2) {
            let exponent = (1u64 << (j + 1)) * u;
            let value = pow3(exponent) - 1u32;
            assert!((&value % two_pow(j + 3)).is_zero());
            assert!((&value >> (j + 3)).bit(0));
            counts.add("dyadic_odd_cofactors", 1);
        }
    }
    let (mut valuation_sum, mut cost_sum) = (0u64, 0u64);
    for n in 1..=65536u64 {
        valuation_sum += v2(n);
        cost_sum += coefficient_v(n) + 2;
        let (mut q, mut halved) = (n, 0u64);
        while q != 0 {
            q /= 2;
            halved += q;
        }
        assert!(valuation_sum == halved && halved < n);
        assert_eq!(cost_sum, 3 * n + n / 2 + halved);
        assert!(2 * cost_sum <= 9 * n);
        counts.add("exact_valuation_mass_identities", 1);
    }
    println!("Exact coefficient valuations and summed wait costs passed.");
}

#[derive(Serialize)]
struct Holding {
    largest_checked_wait_expectation: [J; 2],
    gap_range: [u64; 2],
    offset_range: [i64; 2],
    scope: &'static str,
}

fn holding_checks(counts: &mut Counter) -> Holding {
    // Count each linear congruence exactly, then sum its finite prefix and
    // explicit geometric remainder. This checks the wait expectation itself.
    let mut largest = Fraction::zero();
    for d in 1..=64u64 {
        let coefficient = pow3(d) - 1u32;
        let v = coefficient_v(d);
        let coefficient_valuation = coefficient.trailing_zeros().unwrap();
        for c in -128i64..=128 {
            let mut truncated = Fraction::one();
            for h in 1..=12u64 {
                let modulus = 1i64 << h;
                // gcd(coefficient, 2^h) is a power of two.
                let divisor = 1i64 << coefficient_valuation.min(h);
                let solutions = if c % divisor == 0 { divisor } else { 0 };
                truncated += Fraction::new(solutions, modulus);
                counts.add("exact_holding_congruence_counts", 1);
            }
            let expected;
            if c % (1i64 << v) == 0 {
                expected = &truncated + Fraction::new(1i64 << v, 1i64 << 12);
                assert!(expected == Fraction::from(i64::try_from(v + 2).unwrap()));
            } else {
                expected = truncated;
                assert!(expected == Fraction::from(i64::try_from(v2(c.unsigned_abs()) + 1).unwrap()));
            }
            assert!(expected <= Fraction::from(i64::try_from(v + 2).unwrap()));
            if expected > largest {
                largest = expected;
            }
            counts.add("exact_wait_expectations", 1);
        }
    }
    Holding {
        largest_checked_wait_expectation: rational(&largest),
        gap_range: [1, 64],
        offset_range: [-128, 128],
        scope: "Exact congruence probabilities with exact geometric remainder.",
    }
}

fn solve_walk_system(rhs: &[Fraction]) -> Vec<Fraction> {
    // Solve 2*x_j-x_(j-1)-x_(j+1)=rhs_j with zero boundaries.
    // Independent rational tridiagonal elimination, not the proposed formula.
    let n = rhs.len();
    let (mut upper, mut answer): (Vec<Fraction>, Vec<Fraction>) = (Vec::new(), Vec::new());
    for i in 0..n {
        let d = if i == 0 { Fraction::from(2) } else { Fraction::from(2) + &upper[i - 1] };
        let r = if i == 0 { rhs[i].clone() } else { &rhs[i] + &answer[i - 1] };
        upper.push(Fraction::from(-1) / &d);
        answer.push(r / d);
    }
    for i in (0..n.saturating_sub(1)).rev() {
        let next = &upper[i] * &answer[i + 1];
        answer[i] -= next;
    }
    answer
}

#[derive(Serialize)]
struct WalkRow {
    height_boundary: u64,
    expected_clock_under_wait_envelope: [J; 2],
    linear_bound: u64,
}

fn green_checks(counts: &mut Counter) -> Vec<WalkRow> {
    let mut rows = Vec::new();
    let heights = (1..=128u64).chain([256, 512, 1024, 4096]);
    for k in heights {
        let green: Vec<Fraction> = (1..k).map(|d| Fraction::new(2 * (k - d), k)).collect();
        let costs: Vec<u64> = (1..k).map(|d| coefficient_v(d) + 2).collect();
        let weighted: Fraction =
            green.iter().zip(&costs).map(|(g, c)| g * Fraction::from(i64::try_from(*c).unwrap())).sum();
        let envelope = Fraction::one() + weighted;
        let cost_total: u64 = costs.iter().sum();
        let doubled = Fraction::from(i64::try_from(1 + 2 * cost_total).unwrap());
        assert!(envelope <= doubled);
        assert!(1 + 2 * cost_total <= 9 * k - 8);
        if k <= 128 {
            let kk = usize::try_from(k).unwrap();
            let zero = Fraction::zero;
            let solved_green = if k > 1 {
                let mut rhs = vec![Fraction::from(2)];
                rhs.extend((0..kk - 2).map(|_| zero()));
                solve_walk_system(&rhs)
            } else {
                Vec::new()
            };
            assert!(solved_green == green);
            let solved_exit = if k > 1 {
                let mut rhs: Vec<Fraction> = (0..kk - 2).map(|_| zero()).collect();
                rhs.push(Fraction::one());
                solve_walk_system(&rhs)
            } else {
                Vec::new()
            };
            let exits: Vec<Fraction> = (1..k).map(|d| Fraction::new(d, k)).collect();
            assert!(solved_exit == exits);
            let rhs: Vec<Fraction> =
                costs.iter().map(|c| Fraction::from(i64::try_from(2 * c).unwrap())).collect();
            let solved_cost = solve_walk_system(&rhs);
            let value = if k > 1 { Fraction::one() + &solved_cost[0] } else { Fraction::one() };
            assert!(value == envelope);
            counts.add("independent_rational_walk_systems", 3);
        }
        for (index, g) in green.iter().enumerate() {
            let d = index + 1;
            let left = if d > 1 { green[d - 2].clone() } else { Fraction::zero() };
            let right = if u64::try_from(d).unwrap() + 1 < k { green[d].clone() } else { Fraction::zero() };
            let source = if d == 1 { 2 } else { 0 };
            assert!(g * Fraction::from(2) == left + right + Fraction::from(source));
            assert!(*g >= Fraction::zero() && *g <= Fraction::from(2));
            counts.add("exact_green_equations", 1);
        }
        counts.add("stopped_clock_envelope_bounds", 1);
        if [1, 2, 3, 8, 16, 64, 128, 1024, 4096].contains(&k) {
            rows.push(WalkRow {
                height_boundary: k,
                expected_clock_under_wait_envelope: rational(&envelope),
                linear_bound: 9 * k - 8,
            });
        }
    }
    println!("Independent rational walk systems and clock envelopes passed.");
    rows
}

#[derive(Serialize)]
struct PrefixRow {
    initial_separation: u64,
    height_boundary: u64,
    source_period_depth: u64,
    denominator: u64,
    upper_exit_mass: u64,
    lower_exit_mass: u64,
    surviving_gap_mass: u64,
    truncated_clock_mean: [J; 2],
}

fn actual_prefix_checks(counts: &mut Counter) -> Vec<PrefixRow> {
    let mut rows = Vec::new();
    let (h, denominator) = (12u64, 1u64 << 12);
    for dd in [1u64, 3, 5, 17, 257, 8191] {
        for k in [2u64, 3, 4, 8] {
            let (mut clock_sum, mut high_hits, mut low_hits, mut survivor_gap) = (0u64, 0u64, 0u64, 0u64);
            let mut visits = vec![0u64; usize::try_from(k).unwrap() + 1];
            for r in 0..denominator {
                let (mut x, mut y, mut a, mut b) = (r, r + dd, 0u64, 0u64);
                let mut previous_gap = 0u64;
                let mut t = 1u64;
                let mut d = 0u64;
                let mut broke = false;
                while t <= h {
                    a += x & 1;
                    b += y & 1;
                    x = step_u64(x);
                    y = step_u64(y);
                    d = a.abs_diff(b);
                    if t == 1 {
                        assert_eq!(d, 1);
                    }
                    if d == 0 || d == k {
                        high_hits += u64::from(d == k);
                        low_hits += u64::from(d == 0);
                        broke = true;
                        break;
                    }
                    if d != previous_gap {
                        visits[usize::try_from(d).unwrap()] += 1;
                    }
                    previous_gap = d;
                    t += 1;
                }
                if !broke {
                    survivor_gap += d;
                    t = h;
                }
                clock_sum += t;
                counts.add("actual_stopped_residue_paths", 1);
            }
            assert_eq!(k * high_hits + survivor_gap, denominator);
            assert!(high_hits * k <= denominator);
            assert!(clock_sum <= (9 * k - 8) * denominator);
            let mut predictable_envelope = denominator;
            for d in 1..k {
                let seen = visits[usize::try_from(d).unwrap()];
                assert!(k * seen <= 2 * (k - d) * denominator);
                predictable_envelope += seen * (coefficient_v(d) + 2);
            }
            assert!(clock_sum <= predictable_envelope);
            counts.add("exact_stopped_prefix_laws", 1);
            rows.push(PrefixRow {
                initial_separation: dd,
                height_boundary: k,
                source_period_depth: h,
                denominator,
                upper_exit_mass: high_hits,
                lower_exit_mass: low_hits,
                surviving_gap_mass: survivor_gap,
                truncated_clock_mean: rational(&Fraction::new(clock_sum, denominator)),
            });
        }
    }
    println!("Actual integer prefixes satisfy the stopped-walk accounting.");
    rows
}

fn horizon_checks(counts: &mut Counter) {
    for h in 1..=65536u64 {
        let k = isqrt(h) / 3 + 1;
        // Square both positive sides to check the exact proposed choice,
        // without a floating square root.
        let numerator = h + k * (9 * k - 8);
        assert!(numerator * numerator <= 49 * k * k * h);
        counts.add("integer_horizon_tail_comparisons", 1);
    }
}

#[derive(Serialize)]
struct Selected {
    parameter: u64,
    residue: J,
    clock: u64,
    common_count: u64,
    base_endpoint: J,
    separation: u64,
    multiplier: [J; 2],
}

#[derive(Serialize)]
struct ImageFamily {
    selected: Vec<Selected>,
    scope: &'static str,
}

fn image_family_checks(counts: &mut Counter) -> ImageFamily {
    let mut selected = Vec::new();
    for m in 0..=128u64 {
        let mut three_m = 1u64;
        for _ in 0..m {
            three_m = three_m * 3 % 128;
        }
        let inverse = (1..128u64).find(|i| i * three_m % 128 == 1).unwrap();
        let v = 125 * inverse % 128;
        let (tau, a) = (m + 8, m + 5);
        let r = (BigUint::from(v) << (m + 1)) - 2u32;
        assert!(!r.is_zero() && r < two_pow(tau) && !r.bit(0) && v % 2 == 1);
        let numer = pow3(a) * v + 601u32;
        assert!((&numer % 128u32).is_zero());
        let x0 = &numer / 128u32;
        let multiplier = Fraction::new(BigInt::from(pow3(a)), BigInt::from(two_pow(tau)));
        let m_i64 = i64::try_from(m).unwrap();
        assert!(multiplier == Fraction::new(243, 256) * Fraction::new(3, 2).pow(m_i64));
        for q in [0u32, 1, 3, 17] {
            let mut x = (two_pow(tau) * q) + &r;
            let mut y = &x + 1u32;
            let (mut ca, mut cb) = (0u64, 0u64);
            let (mut word_x, mut word_y) = (String::new(), String::new());
            for t in 1..=tau {
                let (px, py) = (u64::from(x.bit(0)), u64::from(y.bit(0)));
                word_x.push_str(&px.to_string());
                word_y.push_str(&py.to_string());
                ca += px;
                cb += py;
                x = step_big(&x);
                y = step_big(&y);
                if t < tau {
                    assert!(cb > ca);
                }
            }
            let ones = "1".repeat(usize::try_from(m).unwrap());
            assert_eq!(word_x, format!("0{ones}0011111"));
            assert_eq!(word_y, format!("1{ones}0110110"));
            assert!(ca == cb && cb == a);
            assert!(BigInt::from(x.clone()) - BigInt::from(y.clone()) == BigInt::from(4));
            let base = pow3(a) * q + &x0;
            assert!(x == base && &y + 4u32 == base);
            counts.add("actual_expanding_return_family_lifts", 1);
        }
        if [0, 1, 4, 16, 32, 64, 128].contains(&m) {
            selected.push(Selected {
                parameter: m,
                residue: J(BigInt::from(r)),
                clock: tau,
                common_count: a,
                base_endpoint: J(BigInt::from(x0)),
                separation: 4,
                multiplier: rational(&multiplier),
            });
        }
    }
    ImageFamily {
        selected,
        scope: "Finite exact replay of a written all-parameter family; not one of the new Lean roots.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-count-return-clock-')`.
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
    let path = env::temp_dir().join(format!("collatz-count-return-clock-{suffix}"));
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

fn build_lean() -> (String, Build) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n").trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let directory = temp_dir();
    let obj = directory.0.join("CountReturnClock.olean");
    let log = root(OUT_DIR).join("CountReturnClock.log");
    let command: Vec<String> =
        ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), SOURCE.to_owned()].to_vec();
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
    let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
    fs::write(&log, &text).unwrap();
    assert!(result.status.success(), "{text}");
    assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
    let roots = axiom_blocks(&text);
    assert!(roots.len() == THEOREMS.len());
    let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
    let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("CountReturnClock.{t}")).collect();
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
    // `round(seconds, 3)`.
    let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
    let build = Build {
        source: SOURCE.to_owned(),
        source_sha256: digest(&root(SOURCE)),
        command,
        returncode: 0,
        elapsed_seconds: PyFloat(elapsed),
        fresh_build: true,
        native_computation_used: false,
        log: format!("{OUT_DIR}/CountReturnClock.log"),
        log_sha256: digest(&log),
        olean_sha256: digest(&obj),
    };
    println!("Fresh standalone Lean build and fifteen-root audit passed.");
    (version, build)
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
    holding_expectations: Holding,
    finite_walks: Vec<WalkRow>,
    actual_stopped_prefixes: Vec<PrefixRow>,
    expanding_image_family: ImageFamily,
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
    written_scope: [&'static str; 8],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = OrderedMap::new();
    for prior in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{prior} {path}");
        }
        authenticated.insert(prior, hashes.len());
    }
    let (version, build) = build_lean();
    let mut counts = Counter::new();
    arithmetic_checks(&mut counts);
    let holding = holding_checks(&mut counts);
    let walks = green_checks(&mut counts);
    let prefixes = actual_prefix_checks(&mut counts);
    horizon_checks(&mut counts);
    let family = image_family_checks(&mut counts);
    let replay = Replay {
        holding_expectations: holding,
        finite_walks: walks,
        actual_stopped_prefixes: prefixes,
        expanding_image_family: family,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = [SOURCE, SELF_PATH, "docs/COUNT-RETURN-CLOCK.md",
        "docs/COUNT-RETURN-CONTROL.md", "docs/COALESCENCE-ENERGY-CAPS.md",
        "docs/ANNULUS-HEIGHT-COUPLING.md"].map(str::to_owned).to_vec();
    files.extend(PRIOR.map(str::to_owned));
    files.push("results/count-return-clock/replay.json".to_owned());
    files.push(build.log.clone());
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds: vec![build],
        prior_hashes_validated: authenticated,
        kernel_scope: [
            "Exact odd cofactors for odd and dyadically factored even exponents of three, and nondivisibility by the next power of two.",
            "Repeated-halving sum bound and integer holding-cost mass inequality.",
            "Finite Green-function boundaries, difference equation, cap, and stopped-clock linear budget.",
        ],
        written_scope: [
            "Haar first positive count-return tail <=7/sqrt(H), uniformly over initial separation.",
            "Predictable holding-time sum before embedded walk exits [0,K] has mean <=9K-8.",
            "Balanced noncoalescence <=14*C_star/sqrt(H), doubled when conditioned on either initial input parity.",
            "Actual refinement energy E_s <=28*C_star*sqrt(ceil(121*s/50))+23/4.",
            "The coalescence-only cap-plus-tail certificate, not the actual energy, has square-root growth order.",
            "Expected sum of D_j^beta over Haar return cycles is finite for every 0<beta<1/3.",
            "All-parameter first-return family of separation four has multiplier (243/256)*(3/2)^m; raw aggregate endpoint coefficients are unbounded.",
            "Raw ternary return-image density is integrable but has unbounded essential supremum.",
        ],
        finite_scope: counts,
        floating_scope: "None.",
        external_scope: "No new external theorem, package, or replay. Earlier written return-cycle budget and authenticated kernel annulus transport are reused.",
        not_proved: [
            "A bounded actual-energy subsequence or a uniform weighted progression comparison.",
            "A square-root lower bound on actual energy.",
            "Return-separation moments at exponent 1/3 or above.",
            "Escape exclusion, exclusion of additional cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("PASS: square-root count-return clock; bounded energy and full Collatz remain open.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_helpers_agree_with_the_definitions() {
        assert_eq!(isqrt(0), 0);
        assert_eq!(isqrt(15), 3);
        assert_eq!(isqrt(16), 4);
        assert_eq!(isqrt(65536), 256);
        assert_eq!((coefficient_v(1), coefficient_v(2), coefficient_v(4), coefficient_v(3)), (1, 3, 4, 1));
        assert_eq!((step_u64(7), step_u64(8)), (11, 4));
        let text = "'A.b' depends on axioms: [propext]\n'A.c' does not depend on any axioms\n";
        assert_eq!(axiom_blocks(text), vec![("A.b".into(), "propext".into()), ("A.c".into(), String::new())]);
    }

    #[test]
    fn the_walk_system_solves_the_green_function() {
        let solved = solve_walk_system(&[Fraction::from(2), Fraction::zero(), Fraction::zero()]);
        let expected: Vec<Fraction> = (1..4).map(|d| Fraction::new(2 * (4 - d), 4)).collect();
        assert!(solved == expected);
    }
}
