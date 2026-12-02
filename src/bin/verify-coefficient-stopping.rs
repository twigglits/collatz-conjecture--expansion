//! Replay of the finite coefficient-stopping certificate and its arithmetic: a Lean build and
//! axiom audit of `lean/CoefficientStopping.lean` (with an optional reusable build cache), exact
//! power comparisons for the cutoff, a replay of every start through the cutoff that stops at the
//! first actual descent, a direct check of the prefix numerator bound on short words, a word
//! count against the parent record, and the exact binomial density bound.
//!
//! Reproduces the output of the Python script `verify_coefficient_stopping.py`, which it replaces.

use collatz_search::python_decimal::quotient_text;
use collatz_search::python_float::{PyFloat, round};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::de::{MapAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs, io::Write};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/coefficient-stopping";
const SOURCE: &str = "lean/CoefficientStopping.lean";
const SELF_PATH: &str = "src/bin/verify-coefficient-stopping.rs";
const HORIZON: u64 = 19456;
const CUTOFF: u64 = 13814799;
const FUEL: usize = 1024;
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const NATIVE: [&str; 2] = ["cutoff_19456", "small_13814799"];
const DERIVED: [&str; 2] = ["CST_through_19456", "survivors_through_19456"];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn sha(path: &Path) -> String {
    hex(&fs::read(path).unwrap())
}

/// SHA-256 of the big-endian bytes of `n`, with no bytes at all for zero (Python's `to_bytes`).
fn integer_sha(n: &BigUint) -> String {
    hex(&if n.is_zero() { Vec::new() } else { n.to_bytes_be() })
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

impl<'de, V: Deserialize<'de>> Deserialize<'de> for Ordered<V> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Entries<V>(std::marker::PhantomData<V>);
        impl<'de, V: Deserialize<'de>> Visitor<'de> for Entries<V> {
            type Value = Ordered<V>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a map")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Ordered<V>, A::Error> {
                let mut entries = Vec::new();
                while let Some(entry) = map.next_entry()? {
                    entries.push(entry);
                }
                Ok(Ordered(entries))
            }
        }
        deserializer.deserialize_map(Entries(std::marker::PhantomData))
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

/// `math.comb(n, k)`, exactly.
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

/// `bisect_left(table, x)` for a sorted table.
fn bisect_left(table: &[BigUint], x: &BigUint) -> usize {
    table.partition_point(|y| y < x)
}

/// A number written in JSON exactly as the integer prints, however large.
fn json_integer(n: &BigUint) -> serde_json::Number {
    serde_json::Number::from_str(&n.to_string()).unwrap()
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

/// The parent record must have passed and every file it pins must still match.
fn authenticate() -> serde_json::Value {
    let path = root("results/conditional-fourier/verification.json");
    let p: serde_json::Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    assert!(p["status"] == "passed");
    for (name, digest) in p["sha256"].as_object().expect("sha256 is a map") {
        assert!(sha(&root(name)) == digest.as_str().unwrap(), "{name}");
    }
    p
}

#[derive(Serialize, Deserialize)]
struct Receipt {
    version: String,
    inputs: Ordered<String>,
    objects: Ordered<String>,
    successful_sequential_builds: Vec<String>,
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    kernel_only_roots: i64,
    native_certificate_roots: Vec<&'static str>,
    derived_native_roots: Vec<&'static str>,
    axioms: Ordered<Vec<String>>,
    authenticated_build_reuse: bool,
    build_receipt: Receipt,
    elapsed_seconds: PyFloat,
}

fn lean_check(lean: &str, threads: i64, cache: Option<&str>) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    for token in ["sorry", "admit", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.iter().collect::<BTreeSet<_>>().len() == roots.len());
    let tmp = if cache.is_none() { Some(TempDir::new("coefficient-stopping-")) } else { None };
    let folder = match (&tmp, cache) {
        (Some(t), _) => t.0.clone(),
        (None, c) => PathBuf::from(c.unwrap()),
    };
    fs::create_dir_all(&folder).unwrap();
    let receipt_path = folder.join("coefficient-build-receipt.json");
    let inputs = vec![
        ("CollatzAffine.lean".to_string(), sha(&root("CollatzAffine.lean"))),
        (SOURCE.to_string(), sha(&root(SOURCE))),
    ];
    let started = Instant::now();
    let mut reused = false;
    if receipt_path.exists() {
        let previous: Receipt = serde_json::from_str(&text(fs::read(&receipt_path).unwrap())).unwrap();
        assert!(previous.version == version);
        let same: BTreeMap<_, _> = previous.inputs.0.iter().cloned().collect();
        assert!(same == inputs.iter().cloned().collect::<BTreeMap<_, _>>() && same.len() == previous.inputs.0.len());
        for (name, digest) in &previous.objects.0 {
            assert!(&sha(&folder.join(name)) == digest, "{name}");
        }
        reused = true;
    } else {
        let mut logs = Vec::new();
        for (name, source) in [("CollatzAffine", root("CollatzAffine.lean")), ("CoefficientStopping", root(SOURCE))] {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(folder.join(format!("{name}.olean")))
                .arg(source)
                .current_dir(ROOT)
                .env("LEAN_PATH", &folder)
                .output()
                .expect("could not start lean");
            let (out, err) = (text(build.stdout), text(build.stderr));
            assert!(build.status.code() == Some(0) && err.is_empty(), "{out}{err}");
            assert!(!out.contains("warning:") && !out.contains("error:"), "{out}");
            logs.push(name.to_string());
        }
        let receipt = Receipt {
            version: version.clone(),
            inputs: Ordered(inputs),
            objects: Ordered(
                ["CollatzAffine", "CoefficientStopping"]
                    .iter()
                    .map(|n| (format!("{n}.olean"), sha(&folder.join(format!("{n}.olean")))))
                    .collect(),
            ),
            successful_sequential_builds: logs,
        };
        fs::write(&receipt_path, pretty(&receipt) + "\n").unwrap();
    }
    let body: String = roots.iter().map(|name| format!("#print axioms CoefficientStopping.{name}\n")).collect();
    let audit = folder.join("CoefficientAudit.lean");
    fs::write(&audit, format!("import CoefficientStopping\n{body}")).unwrap();
    let result = Command::new(lean)
        .arg(&audit)
        .current_dir(&folder)
        .env("LEAN_PATH", &folder)
        .output()
        .expect("could not start lean");
    let stdout = text(result.stdout);
    assert!(result.status.code() == Some(0) && result.stderr.is_empty(), "{stdout}");
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap().to_string();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == short) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((short, used)),
        }
    }
    let names: BTreeSet<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    assert!(names == roots.iter().map(String::as_str).collect::<BTreeSet<_>>());
    for (name, used) in &axioms {
        let extras: Vec<&String> = used.iter().filter(|a| !ALLOWED.contains(&a.as_str())).collect();
        if NATIVE.contains(&name.as_str()) || DERIVED.contains(&name.as_str()) {
            assert!(
                !extras.is_empty() && extras.iter().all(|a| a.contains("native_decide") || a.contains("Lean.ofReduceBool")),
                "{name} {used:?}"
            );
        } else {
            assert!(extras.is_empty(), "{name} {used:?}");
        }
    }
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    let build_receipt: Receipt = serde_json::from_str(&text(fs::read(&receipt_path).unwrap())).unwrap();
    let native_derived = i64::try_from(NATIVE.len() + DERIVED.len()).unwrap();
    Kernel {
        version,
        roots: roots.len(),
        kernel_only_roots: i64::try_from(roots.len()).unwrap() - native_derived,
        native_certificate_roots: NATIVE.to_vec(),
        derived_native_roots: DERIVED.to_vec(),
        axioms: Ordered(axioms),
        authenticated_build_reuse: reused,
        build_receipt,
        elapsed_seconds: PyFloat(round(started.elapsed().as_secs_f64(), 3)),
    }
}

/// Powers of three up to the first one that is at least `2^HORIZON`.
fn powers_of_three() -> Vec<BigUint> {
    let mut p3 = vec![BigUint::one()];
    let bound = BigUint::one() << HORIZON;
    while *p3.last().unwrap() < bound {
        let next = p3.last().unwrap() * 3u8;
        p3.push(next);
    }
    p3
}

#[derive(Serialize)]
struct Record {
    time: u64,
    odd_count: usize,
    cutoff: u64,
}

#[derive(Serialize)]
struct Cutoffs {
    time_rows: u64,
    monotonicity_pairs: u64,
    maximum_cutoff: u64,
    record_rows: Vec<Record>,
    scope: &'static str,
}

/// Independent binary searches in a table of powers, not the Lean sweep.
fn cutoff_replay() -> Cutoffs {
    let p3 = powers_of_three();
    let mut best = 0u64;
    let mut records = Vec::new();
    let limit = BigUint::from(3u8) * (CUTOFF + 1);
    for t in 1..=HORIZON {
        let p = BigUint::one() << t;
        let j = bisect_left(&p3, &p) - 1;
        let q = &p3[j];
        assert!(*q < p && p <= q * 3u8);
        let gap = &p - q;
        let bound = u64::try_from(j * q / (BigUint::from(3u8) * &gap)).expect("fits");
        assert!(j * q < &limit * &gap);
        if bound > best {
            best = bound;
            records.push(Record { time: t, odd_count: j, cutoff: bound });
        }
    }
    assert!(best == CUTOFF);
    // Check monotonic reduction to the largest eligible exponent separately.
    let mut pairs = 0u64;
    for t in 1..=256u64 {
        let p = BigUint::one() << t;
        let j = bisect_left(&p3, &p) - 1;
        let upper = j * &p3[j] / (BigUint::from(3u8) * (&p - &p3[j]));
        for a in 0..=j {
            assert!(a * &p3[a] / (BigUint::from(3u8) * (&p - &p3[a])) <= upper);
            pairs += 1;
        }
    }
    Cutoffs {
        time_rows: HORIZON,
        monotonicity_pairs: pairs,
        maximum_cutoff: best,
        record_rows: records,
        scope: "Exact finite power comparisons, not an all-horizon CST claim.",
    }
}

#[derive(Serialize)]
struct HistogramRow {
    time: usize,
    odd_count: usize,
    count: u64,
}

#[derive(Serialize)]
struct Actual {
    starts: u64,
    inclusive_range: [u64; 2],
    shortcut_steps: u64,
    max_first_descent: usize,
    first_start_attaining_max: u64,
    fuel_limit: usize,
    coefficient_actual_disagreements: u64,
    histogram: Vec<HistogramRow>,
    elapsed_seconds: PyFloat,
}

/// Stop on actual descent; detect any earlier coefficient drop explicitly.
fn actual_descent_replay() -> Actual {
    let start_time = Instant::now();
    let p3: Vec<BigUint> = (0..=FUEL).scan(BigUint::one(), |p, _| Some(std::mem::replace(p, &*p * 3u8))).collect();
    let p2: Vec<BigUint> = (0..=FUEL).map(|t| BigUint::one() << t).collect();
    // Small powers fit in u128, which keeps the comparison below cheap; larger ones use the tables.
    let small3: Vec<u128> = (0..=80u32).map(|j| 3u128.pow(j)).collect();
    let small2: Vec<u128> = (0..=127u32).map(|t| 1u128 << t).collect();
    let at_least = |j: usize, t: usize| match (small3.get(j), small2.get(t)) {
        (Some(a), Some(b)) => a >= b,
        _ => p3[j] >= p2[t],
    };
    let mut histogram: BTreeMap<(usize, usize), u64> = BTreeMap::new();
    let mut steps = 0u64;
    let mut max_time = (0usize, 0u64);
    for n in 2..=CUTOFF {
        let (mut x, mut j, mut t) = (n, 0usize, 0usize);
        while x >= n {
            assert!(t < FUEL, "fuel exhausted {n} {t}");
            if x & 1 == 1 {
                x = x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2;
                j += 1;
            } else {
                x /= 2;
            }
            t += 1;
            // Failure here would be a genuine counterexample to the finite equivalence, even if
            // the trajectory later descended.
            if x >= n {
                assert!(at_least(j, t), "early coefficient drop {n} {t} {j} {x}");
            }
        }
        assert!(!at_least(j, t), "descent with noncontracting slope {n} {t} {j}");
        *histogram.entry((t, j)).or_insert(0) += 1;
        steps = steps.checked_add(u64::try_from(t).unwrap()).expect("no overflow");
        if t > max_time.0 {
            max_time = (t, n);
        }
        if n % 2000000 == 0 {
            let digits = n.to_string();
            let grouped: Vec<String> = digits
                .as_bytes()
                .rchunks(3)
                .rev()
                .map(|c| String::from_utf8(c.to_vec()).unwrap())
                .collect();
            println!("Python first-descent replay: checked through {}", grouped.join(","));
            std::io::stdout().flush().unwrap();
        }
    }
    assert!(histogram.values().sum::<u64>() == CUTOFF - 1);
    Actual {
        starts: CUTOFF - 1,
        inclusive_range: [2, CUTOFF],
        shortcut_steps: steps,
        max_first_descent: max_time.0,
        first_start_attaining_max: max_time.1,
        fuel_limit: FUEL,
        coefficient_actual_disagreements: 0,
        histogram: histogram.into_iter().map(|((time, odd_count), count)| HistogramRow { time, odd_count, count }).collect(),
        elapsed_seconds: PyFloat(round(start_time.elapsed().as_secs_f64(), 3)),
    }
}

#[derive(Serialize)]
struct WordRow {
    time: u64,
    coefficient_surviving_words: serde_json::Number,
}

#[derive(Serialize)]
struct Words {
    direct_prefix_cases: u64,
    first_crossings: u64,
    excluded_start_one_failure: Vec<(u64, u64)>,
    dp_depth: u64,
    earlier_census_comparisons: usize,
    rows: Vec<WordRow>,
}

fn word_and_law_checks(parent: &serde_json::Value) -> Words {
    // Check the prefix numerator bound directly on every canonical word through length 16,
    // independently of its Lean induction.
    let mul = |a: u128, b: u128| a.checked_mul(b).expect("no overflow");
    let (mut cases, mut crossing, mut failures) = (0u64, 0u64, Vec::new());
    for n in 1..1u128 << 16 {
        let (mut x, mut j, mut b, mut p, mut q) = (n, 0u128, 0u128, 1u128, 1u128);
        for t in 1..=16u64 {
            if x & 1 == 1 {
                x = (3 * x + 1) / 2;
                b = 3 * b + p;
                q *= 3;
                j += 1;
            } else {
                x /= 2;
            }
            p *= 2;
            assert!(mul(p, x) == mul(q, n) + b);
            assert!(3 * b <= mul(j, q));
            cases += 1;
            if q < p {
                crossing += 1;
                if x >= n {
                    assert!(mul(mul(3, p - q), n) <= mul(j, q));
                    failures.push((u64::try_from(n).unwrap(), t));
                }
                break;
            }
        }
    }
    assert!(failures == [(1, 2)]);
    // The word DP is independent of the actual-integer census retained in the previous record.
    let mut dp: BTreeMap<usize, BigUint> = BTreeMap::from([(0, BigUint::one())]);
    let p3: Vec<BigUint> = (0..=256u32).map(|j| BigUint::from(3u8).pow(j)).collect();
    let mut rows = Vec::new();
    let expected: BTreeMap<u64, BigUint> = parent["binary_survivors"]["rows"]
        .as_array()
        .expect("rows is a list")
        .iter()
        .map(|r| (r["s"].as_u64().unwrap(), r["actual_survivors"].to_string().parse().unwrap()))
        .collect();
    for t in 1..=256u64 {
        let bound = BigUint::one() << t;
        let mut next: BTreeMap<usize, BigUint> = BTreeMap::new();
        for (&j, v) in &dp {
            for a in [j, j + 1] {
                if p3[a] >= bound {
                    *next.entry(a).or_default() += v;
                }
            }
        }
        dp = next;
        let total: BigUint = dp.values().sum();
        let j0 = u64::try_from(bisect_left(&p3, &bound)).unwrap();
        // Rotation at a minimum partial sum supplies the lower count; endpoint odd count supplies the upper count.
        assert!(comb(t, j0) <= &total * t);
        assert!(total <= (j0..=t).map(|j| comb(t, j)).sum::<BigUint>());
        if let Some(census) = expected.get(&t) {
            assert!(&total == census);
        }
        if expected.contains_key(&t) || [32, 64, 128, 256].contains(&t) {
            rows.push(WordRow { time: t, coefficient_surviving_words: json_integer(&total) });
        }
    }
    Words {
        direct_prefix_cases: cases,
        first_crossings: crossing,
        excluded_start_one_failure: failures,
        dp_depth: 256,
        earlier_census_comparisons: expected.len(),
        rows,
    }
}

#[derive(Serialize)]
struct Density {
    horizon: u64,
    minimum_endpoint_odd_count: u64,
    binomial_tail_numerator_sha256: String,
    denominator_power_of_two: u64,
    strict_upper_power_of_ten: i64,
    decimal_illustration: String,
    scope: &'static str,
}

fn density_bound() -> Density {
    let p = BigUint::one() << HORIZON;
    let (mut j, mut q) = (0u64, BigUint::one());
    while q < p {
        q *= 3u8;
        j += 1;
    }
    let mut c = comb(HORIZON, j);
    let mut tail = c.clone();
    for a in j..HORIZON {
        let top = c * (HORIZON - a);
        c = &top / (a + 1);
        assert!(&c * (a + 1) == top);
        tail += &c;
    }
    let (mut d, mut scaled) = (0u32, tail.clone());
    while &scaled * 10u8 < p {
        d += 1;
        scaled *= 10u8;
    }
    let ten = BigUint::from(10u8);
    assert!(d == 295 && ten.pow(d) * &tail < p && p <= ten.pow(d + 1) * &tail);
    Density {
        horizon: HORIZON,
        minimum_endpoint_odd_count: j,
        binomial_tail_numerator_sha256: integer_sha(&tail),
        denominator_power_of_two: HORIZON,
        strict_upper_power_of_ten: -i64::from(d),
        decimal_illustration: quotient_text(&tail, &p, 30),
        scope: "Written periodic-density deduction from the finite Lean theorem; exact Python binomial sum. Positive density bound is not zero.",
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    kernel_and_native: Kernel,
    cutoff_replay: Cutoffs,
    independent_python: Actual,
    word_checks: Words,
    density_bound: Density,
    parent_hashes_authenticated: usize,
    asymptotic_scope: &'static str,
    verified_at_utc: String,
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    horizon: u64,
    python_starts: u64,
    python_steps: u64,
    max_first_descent: usize,
    density_upper: &'static str,
    collatz: &'static str,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads, mut cache) = (None, 16i64, None);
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
        } else if arg == "--cache" {
            cache = Some(args.next().expect("--cache needs a value"));
        } else if let Some(v) = arg.strip_prefix("--cache=") {
            cache = Some(v.to_string());
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let parent = authenticate();
    let kernel = lean_check(&lean, threads, cache.as_deref());
    println!("Lean theorem and native-certificate audit passed");
    std::io::stdout().flush().unwrap();
    let cutoffs = cutoff_replay();
    let actual = actual_descent_replay();
    let words = word_and_law_checks(&parent);
    let density = density_bound();
    let summary = Summary {
        status: "passed",
        horizon: HORIZON,
        python_starts: actual.starts,
        python_steps: actual.shortcut_steps,
        max_first_descent: actual.max_first_descent,
        density_upper: "10^-295",
        collatz: "unresolved",
    };
    let paths = [
        "CollatzAffine.lean", SOURCE, SELF_PATH, "docs/COEFFICIENT-STOPPING.md", "docs/EXPLICIT-LOG-GAP.md",
        "results/coefficient-stopping/axioms.txt", "results/conditional-fourier/verification.json",
    ];
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Every positive start above one: actual and coefficient survival agree through 19,456 shortcut steps. Generic Lean soundness plus two native finite certificates; independently replayed in Python. No eventual-drop theorem.",
        kernel_and_native: kernel,
        cutoff_replay: cutoffs,
        independent_python: actual,
        word_checks: words,
        density_bound: density,
        parent_hashes_authenticated: parent["sha256"].as_object().unwrap().len(),
        asymptotic_scope: "The all-horizon conditioning comparison and the polynomial cutoff implication of the local logarithm theorem are written, not checked by the finite certificate.",
        verified_at_utc: utc_now(),
        sha256: Ordered(paths.iter().map(|p| (p.to_string(), sha(&root(p)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!("{}", pretty(&summary));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bisect_and_comb() {
        let table: Vec<BigUint> = [1u32, 3, 9, 27].iter().map(|&x| BigUint::from(x)).collect();
        assert_eq!(bisect_left(&table, &BigUint::from(9u8)), 2);
        assert_eq!(bisect_left(&table, &BigUint::from(10u8)), 3);
        assert_eq!(comb(10, 3), BigUint::from(120u8));
        assert_eq!(comb(3, 5), BigUint::zero());
    }

    #[test]
    fn integer_digest_of_zero_is_the_digest_of_nothing() {
        assert_eq!(integer_sha(&BigUint::zero()), hex(&[]));
        assert_eq!(integer_sha(&BigUint::from(256u32)), hex(&[1, 0]));
    }

    #[test]
    fn big_integers_print_in_json() {
        let n = BigUint::from(10u8).pow(40);
        assert_eq!(serde_json::to_string(&json_integer(&n)).unwrap(), n.to_string());
    }
}
