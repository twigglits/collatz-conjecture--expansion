//! Finite evidence for the record-correction tails: a fresh Lean build and axiom audit of
//! `lean/RecordCorrectionTail.lean`, the exact rational Lyapunov one-step checks, the complete
//! enumeration of gap words up to a total (selected coefficient records, actual strict records,
//! fibre, moment and target-split inequalities), and an independent dynamic-programming count of
//! the central record words and their correction moments. The analytic limits remain written.
//!
//! Reproduces the output of the Python script `verify_record_correction_tail.py`, which it replaces.

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-correction-tail";
const SOURCE: &str = "lean/RecordCorrectionTail.lean";
const SELF_PATH: &str = "src/bin/verify-record-correction-tail.rs";
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn sha(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

/// A non-negative integer of any size, written to JSON as a number with all its digits.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).expect("a JSON number").serialize(serializer)
    }
}

fn big(n: u128) -> BigUint {
    BigUint::from(n)
}

fn pow2(e: u64) -> BigUint {
    BigUint::one() << e
}

fn pow_big(base: u32, e: u64) -> BigUint {
    BigUint::from(base).pow(u32::try_from(e).unwrap())
}

fn frac(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn int(n: &BigUint) -> Fraction {
    Fraction::from_int(BigInt::from(n.clone()))
}

fn small(n: i64) -> Fraction {
    Fraction::from(n)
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

/// The three parent records must have passed and every file they pin must still match.
fn authenticate() -> OrderedMap<Parent> {
    let mut rows = OrderedMap::new();
    for name in ["central-bridge-density", "record-minimum-transfer", "syracuse-energy"] {
        let p = root(&format!("results/{name}/verification.json"));
        let rec: serde_json::Value = serde_json::from_str(&text(fs::read(&p).unwrap())).unwrap();
        assert!(rec["status"] == "passed");
        let pinned = rec["sha256"].as_object().expect("sha256 is a map");
        for (file, digest) in pinned {
            assert!(sha(&root(file)) == digest.as_str().unwrap(), "{name} {file}");
        }
        rows.insert(name, Parent { manifest_entries: pinned.len(), record_sha256: sha(&p) });
    }
    rows
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    axioms: OrderedMap<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 15);
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-correction-tail-");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(tmp.0.join("RecordCorrectionTail.olean"))
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let body: String = roots.iter().map(|name| format!("#print axioms RecordCorrectionTail.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordCorrectionTail\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms = OrderedMap::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        axioms.insert(short, used);
    }
    let names: BTreeSet<&str> = axioms.keys().collect();
    assert!(names == roots.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.values().all(|used| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: roots.len(),
        axioms,
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// The least rational with denominator `scale` that is at least the square root of `x`.
fn root_upper(x: &Fraction) -> Fraction {
    let scale = BigInt::from(1u8) << 80u32;
    let scaled = x.numerator() * &scale * &scale / x.denominator();
    let a = scaled.magnitude().sqrt();
    let a = BigInt::from(a);
    let exact = &a * &a * x.denominator() == x.numerator() * &scale * &scale;
    frac(if exact { a } else { a + 1 }, scale)
}

/// The least multiple of 2^-48 that is at least `x` (for positive `x`).
fn dyadic_upper(x: &Fraction) -> Fraction {
    frac(dyadic_numerator(x), BigInt::from(1u8) << 48u32)
}

/// The numerator of `dyadic_upper(x)` over 2^48, not reduced.
fn dyadic_numerator(x: &Fraction) -> BigInt {
    (x.numerator() * (BigInt::from(1u8) << 48u32) + x.denominator() - 1) / x.denominator()
}

#[derive(Serialize)]
struct StepRow {
    sqrt_state: String,
    rational_upper_bound: String,
    supersolution: String,
}

#[derive(Serialize)]
struct OneStep {
    states: usize,
    explicit_gaps_per_state: u64,
    infinite_gap_tail_bounded_geometrically: bool,
    rows: Vec<StepRow>,
}

fn one_step_checks() -> OneStep {
    let mut states: BTreeSet<Fraction> = (0..=64).map(|j| frac(j, 64)).collect();
    states.extend((1..=32).map(|j| frac(1, pow2(j))));
    let mut rows = Vec::new();
    let b = 32u64;
    for v in &states {
        let mut upper = Fraction::zero();
        for a in 1..=b {
            let z = frac(3, pow2(a)) * v * v;
            let factor = if z > small(1) {
                small(1)
            } else {
                let u = root_upper(&z);
                assert!(&u * &u >= z);
                (small(1) + &z / small(71)) * (small(1) + u)
            };
            upper += factor / int(&pow2(a));
        }
        // Exact upper bound for the omitted infinite gap tail, using
        // sqrt(3/2^a) <= (7/4)(5/7)^a and a geometric sum.
        upper += frac(1, pow2(b)) + frac(73, 71) * v * frac(35, 36) * frac(5, 14).pow(i64::try_from(b).unwrap());
        assert!(upper <= small(1) + v, "{v} {upper}");
        rows.push(StepRow {
            sqrt_state: v.to_string(),
            rational_upper_bound: upper.to_string(),
            supersolution: (small(1) + v).to_string(),
        });
    }
    OneStep { states: states.len(), explicit_gaps_per_state: b, infinite_gap_tail_bounded_geometrically: true, rows }
}

/// All compositions of `total` into `n` positive parts, in Python's generator order.
fn compositions(total: u64, n: u64) -> Vec<Vec<u64>> {
    if n == 1 {
        return vec![vec![total]];
    }
    let mut all = Vec::new();
    for a in 1..=total - n + 1 {
        for tail in compositions(total - a, n - 1) {
            let mut word = vec![a];
            word.extend(tail);
            all.push(word);
        }
    }
    all
}

fn p2(e: u64) -> u128 {
    1u128.checked_shl(u32::try_from(e).unwrap()).filter(|_| e < 100).expect("no overflow")
}

fn p3(e: u64) -> u128 {
    3u128.checked_pow(u32::try_from(e).unwrap()).expect("no overflow")
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

/// The inverse of the odd `a` modulo the power of two `m`, by Newton's iteration.
fn inverse_mod_pow2(a: u128, m: u128) -> u128 {
    let mut inv = 1u128;
    for _ in 0..8 {
        inv = inv.wrapping_mul(2u128.wrapping_sub(a.wrapping_mul(inv))) & (m - 1);
    }
    assert!(mul(a, inv) % m == 1);
    inv
}

struct WordData {
    selected: bool,
    actual: bool,
    b: u128,
    y: u128,
    prefixes: Vec<(u64, u64, u128)>,
}

fn word_data(word: &[u64]) -> WordData {
    let n = u64::try_from(word.len()).unwrap();
    let t: u64 = word.iter().sum();
    let (mut b, mut s) = (0u128, 0u64);
    let mut prefixes = Vec::new();
    let mut selected = true;
    for (j, a) in (1u64..).zip(word) {
        b = add(mul(p2(*a), b), p3(j - 1));
        s += a;
        selected = selected && p3(j) <= p2(s);
        prefixes.push((j, s, b));
    }
    let (mut g, mut total) = (0u128, 0u64);
    for a in word.iter().rev() {
        g = add(mul(3, g), p2(total));
        total += a;
    }
    assert!(g == b);
    let modulus = p2(t + 1);
    let numerator = i128::try_from(p2(t)).unwrap() - i128::try_from(b).unwrap();
    let reduced = u128::try_from(numerator.rem_euclid(i128::try_from(modulus).unwrap())).unwrap();
    let x = mul(reduced, inverse_mod_pow2(p3(n), modulus)) % modulus;
    assert!(0 < x && x < modulus && x % 2 == 1);
    let mut states = vec![x];
    for a in word.iter().rev() {
        let z = add(mul(3, *states.last().unwrap()), 1);
        assert!(z % p2(*a) == 0 && (z / p2(*a)) % 2 == 1);
        states.push(z / p2(*a));
    }
    let y = *states.last().unwrap();
    assert!(y < mul(2, p3(n)) && y % 2 == 1);
    assert!(mul(p2(t), y) == add(mul(p3(n), x), b));
    for (j, s, b) in &prefixes {
        let k = usize::try_from(n - j).unwrap();
        assert!(mul(p2(*s), y) == add(mul(p3(*j), states[k]), *b));
    }
    let actual = y < *states[..states.len() - 1].iter().min().unwrap();
    assert!(!actual || selected);
    if selected {
        assert!(mul(3, b) <= mul(u128::from(n), p2(t)));
    }
    WordData { selected, actual, b, y, prefixes }
}

#[derive(Serialize)]
struct Mismatch {
    word: Vec<u64>,
    endpoint: Big,
}

#[derive(Serialize)]
struct WordRow {
    n: u64,
    t: u64,
    coefficient_records: u64,
    actual_strict_records: u64,
    nonempty_fibres: usize,
    density_exponential_rational_upper: String,
}

#[derive(Serialize)]
struct Words {
    max_total: u64,
    words: u64,
    coefficient_records: u64,
    actual_strict_records: u64,
    actual_suffix_identities: u64,
    nonvacuous_actual_record_margins: u64,
    fibre_rank_checks: u64,
    target_split_checks: u64,
    coefficient_only_examples: Vec<Mismatch>,
    truncated_correction_exponential_upper: OrderedMap<String>,
    rows: Vec<WordRow>,
}

fn factorial(n: u64) -> BigUint {
    (1..=n).fold(BigUint::one(), |f, i| f * i)
}

fn exact_words(max_total: u64) -> (Words, HashMap<(u64, u64), Vec<BigUint>>) {
    let mut cross = HashMap::new();
    let mut rows = Vec::new();
    let (mut words, mut selected_count, mut actual_count, mut margins, mut suffixes) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut rank_checks, mut target_checks) = (0u64, 0u64);
    let mut mismatches = Vec::new();
    let mut exponential_by_length: OrderedMap<Fraction> = OrderedMap::new();
    for t in 1..=max_total {
        for n in 1..=t {
            let mut values: BTreeMap<u128, Vec<u128>> = BTreeMap::new();
            let mut powers = vec![BigUint::zero(); 5];
            let (mut actual_here, mut selected_here) = (0u64, 0u64);
            // The sum of the numerators of the exponential upper bounds, over 2^(48+t).
            let mut exponential = BigUint::zero();
            for word in compositions(t, n) {
                let WordData { selected, actual, b, y, prefixes } = word_data(&word);
                words += 1;
                suffixes += n;
                actual_count += u64::from(actual);
                actual_here += u64::from(actual);
                if !selected {
                    continue;
                }
                selected_count += 1;
                selected_here += 1;
                values.entry(y % p3(n)).or_default().push(b);
                let mut power = BigUint::one();
                for slot in powers.iter_mut() {
                    *slot += &power;
                    power *= big(b);
                }
                // C/24 < 1 in this finite range, so the geometric series
                // is a rigorous rational UPPER bound for exp(C/24).
                let z = frac(big(b), pow2(t) * 24u8);
                assert!(z < small(1));
                exponential += dyadic_numerator(&(small(1) / (small(1) - z))).magnitude();
                let mut ms = vec![0, 1, n / 2, n];
                ms.sort();
                ms.dedup();
                for m in ms {
                    let late_ok = prefixes.iter().all(|(j, s, _)| *j <= m || mul(2, p3(*j)) <= p2(*s));
                    if y > mul(mul(2, u128::from(n)), p3(m)) && late_ok {
                        assert!(actual);
                        margins += 1;
                    }
                }
                if !actual && mismatches.len() < 8 {
                    mismatches.push(Mismatch { word: word.clone(), endpoint: Big(big(y)) });
                }
            }
            cross.insert((n, t), powers);
            if selected_here == 0 {
                continue;
            }
            let key = n.to_string();
            let total = exponential_by_length.get(&key).cloned().unwrap_or_else(Fraction::zero);
            exponential_by_length
                .insert(&key, total + frac(BigInt::from(exponential), pow2(48 + t)));
            let (q, den) = (p3(n), p2(t));
            let counts: Vec<u128> = values.values().map(|v| u128::try_from(v.len()).unwrap()).collect();
            assert!(counts.iter().sum::<u128>() == u128::from(selected_here));
            for nums in values.values_mut() {
                nums.sort();
                assert!(nums.windows(2).all(|w| w[0] != w[1]));
                assert!(nums.iter().zip(0u128..).all(|(b, i)| mul(i, q) <= *b));
                rank_checks += 1;
            }
            for p in [2u64, 3, 4, 6] {
                let left = pow_big(3, n).pow(u32::try_from(p - 1).unwrap())
                    * counts.iter().map(|c| big(*c).pow(u32::try_from(p).unwrap())).sum::<BigUint>();
                let right = BigUint::from(p)
                    * values
                        .values()
                        .flatten()
                        .map(|b| big(add(q, *b)).pow(u32::try_from(p - 1).unwrap()))
                        .sum::<BigUint>();
                assert!(left <= right);
                let bound = BigUint::from(2u8) * factorial(p) * pow_big(25, p - 1) * pow2(t).pow(u32::try_from(p).unwrap());
                assert!(left <= bound);
            }
            let mut exp_upper = small(1);
            for c in &counts {
                let z = frac(big(mul(q, *c)), BigInt::from(50u8) * BigInt::from(pow2(t)));
                assert!(z < small(1));
                exp_upper += (dyadic_upper(&(small(1) / (small(1) - z))) - small(1)) / int(&big(q));
            }
            assert!(exp_upper <= frac(27, 25));
            // Q = qn/qd, so that comparisons with Q*den and (1+Q)*... are done on integers.
            for (qn, qd) in [(0u128, 1u128), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1)] {
                let high = values.values().flatten().filter(|b| mul(**b, qd) > mul(qn, den)).count();
                let high = u128::try_from(high).unwrap();
                for nums in values.values() {
                    let low = u128::try_from(nums.iter().filter(|b| mul(**b, qd) <= mul(qn, den)).count()).unwrap();
                    assert!(mul(mul(q, low), qd) <= mul(add(qd, qn), den));
                }
                let mut hits = 0u128;
                let mut sorted = counts.clone();
                sorted.sort_by(|a, b| b.cmp(a));
                for (size, c) in (1u128..).zip(sorted) {
                    hits += c;
                    assert!(
                        mul(mul(hits, q), qd) <= add(mul(mul(add(qd, qn), size), den), mul(mul(high, q), qd))
                    );
                    target_checks += 1;
                }
            }
            rows.push(WordRow {
                n,
                t,
                coefficient_records: selected_here,
                actual_strict_records: actual_here,
                nonempty_fibres: values.len(),
                density_exponential_rational_upper: exp_upper.to_string(),
            });
        }
    }
    assert!(words == (1u64 << max_total) - 1);
    assert!(exponential_by_length.values().all(|v| *v <= small(2)));
    assert!(!mismatches.is_empty() && margins > 0);
    let mut truncated = OrderedMap::new();
    for (k, v) in exponential_by_length.iter() {
        truncated.insert(k, v.to_string());
    }
    let result = Words {
        max_total,
        words,
        coefficient_records: selected_count,
        actual_strict_records: actual_count,
        actual_suffix_identities: suffixes,
        nonvacuous_actual_record_margins: margins,
        fibre_rank_checks: rank_checks,
        target_split_checks: target_checks,
        coefficient_only_examples: mismatches,
        truncated_correction_exponential_upper: truncated,
        rows,
    };
    (result, cross)
}

#[derive(Serialize)]
struct MomentRow {
    n: u64,
    central_record_words: Big,
    central_record_probability: String,
    central_restricted_correction_moments: Vec<String>,
}

#[derive(Serialize)]
struct Moments {
    max_depth: u64,
    total_cutoff: u64,
    moment_orders: Vec<u64>,
    independent_enumeration_cross_checks: u64,
    truncated_moment_bounds: u64,
    scope: &'static str,
    rows: Vec<MomentRow>,
}

fn comb(n: u64, k: u64) -> BigUint {
    (1..=k).fold(BigUint::one(), |r, i| r * (n - k + i) / i)
}

fn dynamic_moments(max_n: u64, cross: &HashMap<(u64, u64), Vec<BigUint>>, max_total: u64) -> Moments {
    // Independent DP: aggregate integer numerator powers after each gap.
    // Prefix sums over the previous total avoid enumerating gap words.
    let (t_max, order) = (2 * max_n, 4usize);
    let width = usize::try_from(t_max).unwrap() + 1;
    let mut prev = vec![vec![BigUint::zero(); width]; order + 1];
    prev[0][0] = BigUint::one();
    let mut rows = Vec::new();
    let (mut cross_checks, mut moment_checks) = (0u64, 0u64);
    for n in 1..=max_n {
        let mut cur = vec![vec![BigUint::zero(); width]; order + 1];
        let mut prefix = vec![Fraction::zero(); order + 1];
        let b = pow_big(3, n - 1);
        for t in 1..=t_max {
            let ti = usize::try_from(t).unwrap();
            for k in 0..=order {
                prefix[k] += frac(BigInt::from(prev[k][ti - 1].clone()), pow2((t - 1) * u64::try_from(k).unwrap()));
            }
            if pow2(t) < pow_big(3, n) {
                continue;
            }
            for k in 0..=order {
                let ku = u64::try_from(k).unwrap();
                let mut value = Fraction::zero();
                for j in 0..=ku {
                    let coefficient = comb(ku, j) * b.pow(u32::try_from(ku - j).unwrap()) * pow2(t * j);
                    value += int(&coefficient) * &prefix[usize::try_from(j).unwrap()];
                }
                assert!(value.denominator().is_one());
                cur[k][ti] = value.numerator().magnitude().clone();
            }
            if t <= max_total && n <= t {
                let expected = &cross[&(n, t)];
                assert!((0..=order).all(|k| cur[k][ti] == expected[k]));
                cross_checks += 1;
            }
        }
        for k in 0..=order {
            let ku = u64::try_from(k).unwrap();
            let truncated: Fraction = (n..=t_max)
                .map(|t| frac(BigInt::from(cur[k][usize::try_from(t).unwrap()].clone()), pow2(t * (ku + 1))))
                .sum();
            assert!(truncated <= int(&(BigUint::from(2u8) * factorial(ku) * pow_big(24, ku))));
            moment_checks += 1;
        }
        let den = comb(2 * n - 1, n - 1);
        let top = usize::try_from(2 * n).unwrap();
        if n <= 12 || n & (n - 1) == 0 {
            rows.push(MomentRow {
                n,
                central_record_words: Big(cur[0][top].clone()),
                central_record_probability: frac(BigInt::from(cur[0][top].clone()), BigInt::from(den.clone()))
                    .to_string(),
                central_restricted_correction_moments: (1..=order)
                    .map(|k| {
                        let scale = pow2(2 * n * u64::try_from(k).unwrap()) * &den;
                        frac(BigInt::from(cur[k][top].clone()), BigInt::from(scale)).to_string()
                    })
                    .collect(),
            });
        }
        prev = cur;
    }
    Moments {
        max_depth: max_n,
        total_cutoff: t_max,
        moment_orders: (0..=4).collect(),
        independent_enumeration_cross_checks: cross_checks,
        truncated_moment_bounds: moment_checks,
        scope: "Finite exact word counts and moments; omitted totals are not claimed absent",
        rows,
    }
}

#[derive(Serialize)]
struct Finite<'a> {
    one_step: &'a OneStep,
    words: &'a Words,
    moments: &'a Moments,
}

#[derive(Serialize)]
struct Summary {
    words: u64,
    coefficient_records: u64,
    actual_strict_records: u64,
    actual_suffix_identities: u64,
    nonvacuous_actual_record_margins: u64,
    fibre_rank_checks: u64,
    target_split_checks: u64,
    lyapunov_states: usize,
    moment_depth: i64,
    independent_moment_cross_checks: u64,
    truncated_moment_bounds: u64,
}

#[derive(Serialize)]
struct Conditional {
    all_total_density: &'static str,
    central_actual_records: &'static str,
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: OrderedMap<Parent>,
    finite_summary: Summary,
    written_unconditional: [&'static str; 3],
    written_conditional: Conditional,
    not_kernel_formalized: [&'static str; 4],
    not_proved: [&'static str; 4],
    commands: [String; 1],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Printed<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_summary: &'a Summary,
    manifest_entries: usize,
    conjecture_status: &'static str,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads, mut max_total, mut moment_depth) = (None, 16i64, 16i64, 128i64);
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
            "--max-total" => max_total = number(value(), "--max-total"),
            "--moment-depth" => moment_depth = number(value(), "--moment-depth"),
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    assert!((4..=20).contains(&max_total) && moment_depth >= max_total);
    let (max_total_u, depth) = (u64::try_from(max_total).unwrap(), u64::try_from(moment_depth).unwrap());
    fs::create_dir_all(root(OUT)).unwrap();
    let parents = authenticate();
    let build = kernel(&lean, threads);
    let steps = one_step_checks();
    let (words, cross) = exact_words(max_total_u);
    println!("Kernel, finite Lyapunov, word and actual-record checks passed.");
    let moments = dynamic_moments(depth, &cross, max_total_u);
    fs::write(root(OUT).join("finite-checks.json"), pretty(&Finite { one_step: &steps, words: &words, moments: &moments }) + "\n")
        .unwrap();
    let summary = Summary {
        words: words.words,
        coefficient_records: words.coefficient_records,
        actual_strict_records: words.actual_strict_records,
        actual_suffix_identities: words.actual_suffix_identities,
        nonvacuous_actual_record_margins: words.nonvacuous_actual_record_margins,
        fibre_rank_checks: words.fibre_rank_checks,
        target_split_checks: words.target_split_checks,
        lyapunov_states: steps.states,
        moment_depth,
        independent_moment_cross_checks: moments.independent_enumeration_cross_checks,
        truncated_moment_bounds: moments.truncated_moment_bounds,
    };
    let mut files: Vec<String> = [
        "docs/RECORD-CORRECTION-TAIL.md", "lean/RecordCorrectionTail.lean", SELF_PATH,
        "results/record-correction-tail/axioms.txt", "results/record-correction-tail/finite-checks.json",
        "docs/RECORD-MINIMUM-DESCENT.md", "docs/CENTRAL-BRIDGE-DENSITY.md", "docs/PROFINITE-ERGODICITY.md",
        "docs/INTEGER-HORIZON-TRANSITION.md",
    ]
    .iter()
    .map(|f| f.to_string())
    .collect();
    files.extend(parents.keys().map(|name| format!("results/{name}/verification.json")));
    let mut digests = OrderedMap::new();
    for file in &files {
        digests.insert(file, sha(&root(file)));
    }
    let report = Report {
        status: "passed",
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel: build,
        authenticated_inputs: parents,
        finite_summary: summary,
        written_unconditional: [
            "Exponential correction moment on coefficient-record words",
            "Uniform fixed-total exponential density bound and logarithmic target transfer",
            "Polynomial all-total Lp bounds and an integer test for actual records",
        ],
        written_conditional: Conditional {
            all_total_density: "All finite Lp limits, using Tao fine-scale mixing",
            central_actual_records: "All finite Lp limits and every target exponent eta<1, additionally using written premise (J)",
        },
        not_kernel_formalized: [
            "Probability law and square-root envelope interpretation",
            "Exponential and moment series, infinite sums and fibre ordering",
            "Tao input, joint premise (J), interpolation and density limits",
            "Canonical integer-mark probability assembly",
        ],
        not_proved: [
            "Uniform density bound at p=infinity",
            "Occurrence of the next actual record",
            "Transport over arbitrarily late passage times",
            "Exclusion of all cycles or divergent orbits",
        ],
        commands: [format!(
            "cargo run --release --locked --bin verify-record-correction-tail -- --threads {threads} --max-total {max_total} --moment-depth {moment_depth}"
        )],
        sha256: digests,
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Printed {
            status: "passed",
            kernel_roots: report.kernel.roots,
            finite_summary: &report.finite_summary,
            manifest_entries: files.len(),
            conjecture_status: "unresolved",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compositions_in_generator_order() {
        assert_eq!(compositions(3, 2), vec![vec![1, 2], vec![2, 1]]);
        assert_eq!(compositions(5, 3).len(), 6);
    }

    #[test]
    fn word_data_of_small_words() {
        let w = word_data(&[2, 2]);
        assert!(w.selected && w.b == 7 && w.y % 2 == 1);
        assert!(!word_data(&[1, 1]).selected);
    }

    #[test]
    fn roots_and_inverses() {
        assert_eq!(root_upper(&frac(1, 4)), frac(1, 2));
        assert!(root_upper(&frac(2, 1)) > frac(14142135623i64, 10000000000i64));
        assert_eq!(inverse_mod_pow2(3, 16), 11);
        assert_eq!(comb(6, 3), BigUint::from(20u8));
    }
}
