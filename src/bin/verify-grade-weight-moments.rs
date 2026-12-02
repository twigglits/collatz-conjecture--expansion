//! Audit of finite grade-weight moments and the written initial-interval bound: the exact
//! residue tree through depth 20 (integer moment identities, rational enclosures of the source
//! mean, direct trajectory samples, lifted rows, first-arrival paths up to 4096), the checks of
//! three earlier records, and the fresh Lean builds behind the all-depth integer identities.
//!
//! The real power bound and the infinite limits are written arguments. This auxiliary weight
//! does not detect escape, and no density-one or full Collatz claim is made. It replaced
//! `verify_grade_weight_moments.py` and produces the same output.

use collatz_search::python_dict::Counter;
use collatz_search::python_float::PyFloat;
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::ser::SerializeMap;
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-grade-weight-moments.rs";
const SOURCE: &str = "lean/GradeWeightMoments.lean";
const SOURCES: [&str; 3] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean", SOURCE];
const THEOREMS: [&str; 13] = [
    "step_equation", "scale_identity", "principal_identity",
    "scaled_orbit_identity", "correction_identity", "step_grade_bound",
    "grade_envelope", "grade_step_monotone", "data_lift", "data_children",
    "principal_mass", "scale_mass", "correction_mass",
];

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

/// An integer of any size, written to JSON as a number.
struct Int(BigInt);

impl Serialize for Int {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).expect("a JSON number").serialize(serializer)
    }
}

/// `[numerator, denominator]` of a fraction.
fn ratio(q: &Fraction) -> [Int; 2] {
    [Int(q.numerator().clone()), Int(q.denominator().clone())]
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

fn index(x: u32) -> usize {
    usize::try_from(x).expect("fits in usize")
}

fn shortcut(n: u128) -> u128 {
    if n & 1 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

fn big(n: u128) -> BigUint {
    BigUint::from(n)
}

fn pow_big(base: u32, e: u32) -> BigUint {
    BigUint::from(base).pow(e)
}

/// `(x, a, w_num, w_den, v_num, v_den)` of the actual forward trajectory, independent of the
/// residue recursion.
type Direct = (u128, u32, BigUint, BigUint, BigUint, BigUint);

fn direct(t: u32, n: u128) -> Direct {
    let (mut x, mut a) = (n, 0u32);
    let (mut w_num, mut w_den, mut v_num, mut v_den) = (BigUint::one(), BigUint::one(), BigUint::one(), BigUint::one());
    for j in 0..t {
        if x & 1 == 1 {
            a += 1;
            w_num *= big(mul(3, x));
            w_den *= big(add(mul(3, x), 1));
            v_num *= big(add(mul(3, x), 1));
            v_den *= big(mul(4, x));
        }
        x = shortcut(x);
        if n != 0 {
            assert!(&w_num * (BigUint::one() << (j + 1)) * big(x) == &w_den * big(n) * pow_big(3, a));
            assert!(&v_num * pow_big(4, a) * big(n) == &v_den * (BigUint::one() << (j + 1)) * big(x));
            assert!(v_num <= v_den);
        }
    }
    (x, a, w_num, w_den, v_num, v_den)
}

#[derive(Serialize)]
struct Row {
    shortcut_depth: u32,
    positive_source_cutoff: u64,
    principal_integer_mass: Int,
    scale_integer_mass: Int,
    correction_integer_mass: Int,
    #[serde(rename = "mean_V_at_depth_lower")]
    mean_v_at_depth_lower: [Int; 2],
    #[serde(rename = "mean_V_at_depth_upper")]
    mean_v_at_depth_upper: [Int; 2],
    written_rational_upper_bound: [Int; 2],
    display_only_mean_interval: [PyFloat; 2],
}

#[derive(Serialize)]
struct Finite {
    scope: &'static str,
    counts: Counter,
    rows: Vec<Row>,
    rational_enclosure_precision: u64,
    no_asymptotic_error_inferred_from_samples: bool,
}

/// The columns: endpoint, odd count, P, E, Q.
type Columns = (Vec<u128>, Vec<u32>, Vec<u128>, Vec<u128>, Vec<u128>);

fn finite_checks() -> Finite {
    let max_depth = 20u32;
    let mut counts = Counter::new();
    let mut rows = Vec::new();
    let mut state: Columns = (vec![0], vec![0], vec![1], vec![1], vec![0]);
    let precision = 1u128 << 48;
    for t in 1..=max_depth {
        let size = 1u128 << (t - 1);
        let size_n = usize::try_from(size).expect("fits in usize");
        let mut child: Columns =
            (vec![0; 2 * size_n], vec![0; 2 * size_n], vec![0; 2 * size_n], vec![0; 2 * size_n], vec![0; 2 * size_n]);
        let pow3: Vec<u128> = (0..=t).map(|a| u128::from(3u32).pow(a)).collect();
        let pow4: Vec<u128> = (0..=t).map(|a| u128::from(4u32).pow(a)).collect();
        let two_t = 1u128 << t;
        for r in 0..size_n {
            let (x, a, p, e, q) = (state.0[r], state.1[r], state.2[r], state.3[r], state.4[r]);
            let mut local = [0u128; 3];
            for bit in 0..2usize {
                let before = add(x, mul(u128::from(u8::try_from(bit).expect("a bit")), pow3[index(a)]));
                let odd = u32::try_from(before & 1).expect("one bit");
                let (aa, xx) = (a + odd, shortcut(before));
                let rr = r + bit * size_n;
                let ee = pow4[index(t - aa)];
                let pp = mul(pow3[index(aa)], ee);
                let (lhs, rhs) = (mul(two_t, xx), mul(pow3[index(aa)], u128::try_from(rr).expect("fits")));
                assert!(lhs >= rhs);
                let bb = lhs - rhs;
                let qq = mul(bb, ee);
                if odd == 1 {
                    assert!((pp, ee, qq) == (mul(3, p), e, add(mul(3, q), mul(size, e))));
                } else {
                    assert!((pp, ee, qq) == (mul(4, p), mul(4, e), mul(4, q)));
                }
                assert!(mul(ee, pow4[index(aa)]) == pow4[index(t)]);
                assert!(mul(ee, mul(two_t, xx)) == add(mul(pp, u128::try_from(rr).expect("fits")), qq));
                assert!(mul(two_t, xx) <= mul(pow4[index(aa)], u128::try_from(rr).expect("fits")));
                child.0[rr] = xx;
                child.1[rr] = aa;
                child.2[rr] = pp;
                child.3[rr] = ee;
                child.4[rr] = qq;
                local[0] = add(local[0], pp);
                local[1] = add(local[1], ee);
                local[2] = add(local[2], qq);
                counts.add("exact_affine_data_rows", 1);
            }
            assert!(local == [mul(7, p), mul(5, e), add(mul(7, q), mul(size, e))]);
            counts.add("next_bit_moment_identities", 1);
        }
        state = child;
        let total = |column: &Vec<u128>| column.iter().fold(0u128, |s, &v| add(s, v));
        let (mass_p, mass_e, mass_q) = (total(&state.2), total(&state.3), total(&state.4));
        assert!(mass_p == u128::from(7u32).pow(t));
        assert!(mass_e == u128::from(5u32).pow(t));
        assert!(add(mul(3, mass_q), u128::from(7u32).pow(t)) == u128::from(10u32).pow(t));
        counts.add("complete_period_moment_triples", 1);

        let (mut floor_sum, mut inexact) = (0u128, 0u128);
        for r in 0..2 * size_n {
            // Zero's positive representative is 2^t; its endpoint is one.
            let n = if r != 0 { u128::try_from(r).expect("fits") } else { 2 * size };
            let x = if r != 0 { state.0[r] } else { 1 };
            let a = index(state.1[r]);
            let (numerator, denominator) = (mul(two_t, x), mul(pow4[a], n));
            assert!(0 < numerator && numerator <= denominator);
            assert!(mul(pow4[index(t)], numerator) == add(mul(denominator, state.2[r]), mul(pow4[a], state.4[r])));
            let scaled = mul(precision, numerator);
            floor_sum = add(floor_sum, scaled / denominator);
            inexact += u128::from(scaled % denominator != 0);
            counts.add("positive_source_weight_rows", 1);
        }
        let scale = mul(precision, 2 * size);
        let lower = Fraction::new(BigInt::from(floor_sum), BigInt::from(scale));
        let upper = Fraction::new(BigInt::from(add(floor_sum, inexact)), BigInt::from(scale));
        let exponent = i64::from(t);
        let bound = Fraction::new(7, 8).pow(exponent)
            + Fraction::new(4, 5).pow(exponent)
            + Fraction::new(25, 32).pow(exponent) / Fraction::from_int(3);
        assert!(Fraction::zero() <= lower && lower <= upper && upper <= bound);
        assert!(&upper - &lower < Fraction::new(1, BigInt::from(precision)));
        assert!(bound <= Fraction::new(7, 3) * Fraction::new(7, 8).pow(exponent));

        let period = 2 * size;
        let mut sample: BTreeSet<u128> = (0..period.min(4096)).collect();
        sample.extend((0..128u128).map(|j| (7919 * j + 104729) % period));
        sample.extend([period - 1, period - 2]);
        for &r in &sample {
            let (x, a, wn, wd, vn, vd) = direct(t, r);
            let i = usize::try_from(r).expect("fits in usize");
            assert!((x, a) == (state.0[i], state.1[i]));
            if r != 0 {
                let v = Fraction::new(BigInt::from(vn), BigInt::from(vd));
                let w = Fraction::new(BigInt::from(wn), BigInt::from(wd));
                assert!(v == Fraction::new(BigInt::from(mul(two_t, x)), BigInt::from(pow_big(4, a) * big(r))));
                assert!(&v * &w == Fraction::new(3, 4).pow(i64::from(a)));
                counts.add("independent_fraction_dualities", 1);
            }
            counts.add("independent_direct_residue_paths", 1);
        }
        let lifts: BTreeSet<u128> = [0, 1, size - 1, size, period - 1].into_iter().collect();
        for &r in &lifts {
            let i = usize::try_from(r).expect("fits in usize");
            let (x0, a0) = (state.0[i], state.1[i]);
            for block in [1u128, 3, 29, 1 << 20] {
                let n = add(mul(two_t, block), r);
                let (x, a, ..) = direct(t, n);
                assert!(x == add(x0, mul(pow3[index(a0)], block)) && a == a0);
                let e = pow4[index(t - a)];
                let signed = BigInt::from(mul(two_t, x)) - BigInt::from(mul(pow3[index(a)], n));
                let correction = signed * BigInt::from(e);
                assert!(
                    BigInt::from(mul(pow3[index(a)], e)) == BigInt::from(state.2[i])
                        && e == state.3[i]
                        && correction == BigInt::from(state.4[i])
                );
                counts.add("independent_lifted_data_rows", 1);
            }
        }
        rows.push(Row {
            shortcut_depth: t,
            positive_source_cutoff: u64::try_from(period).expect("fits in 64 bits"),
            principal_integer_mass: Int(BigInt::from(mass_p)),
            scale_integer_mass: Int(BigInt::from(mass_e)),
            correction_integer_mass: Int(BigInt::from(mass_q)),
            mean_v_at_depth_lower: ratio(&lower),
            mean_v_at_depth_upper: ratio(&upper),
            written_rational_upper_bound: ratio(&bound),
            display_only_mean_interval: [PyFloat(lower.to_f64()), PyFloat(upper.to_f64())],
        });
        println!("Exact finite grade moments and source mean passed: {t}");
    }

    for n in 1u128..=4096 {
        let (mut x, mut t, mut a) = (n, 0u32, 0u32);
        let mut seen: HashSet<u128> = HashSet::new();
        let (mut num, mut den) = (big(n), big(n));
        while x != 1 {
            assert!(!seen.contains(&x), "unexpected positive cycle {n} {x}");
            seen.insert(x);
            let odd = u32::try_from(x & 1).expect("one bit");
            if odd == 1 {
                assert!(x >= 3 && mul(6, add(mul(3, x), 1)) <= mul(20, x));
                counts.add("strict_prearrival_odd_steps", 1);
            }
            a += odd;
            t += 1;
            x = shortcut(x);
            let (next_num, next_den) = ((BigUint::one() << t) * big(x), pow_big(4, a) * big(n));
            assert!(!next_num.is_zero() && &next_num * &den <= &num * &next_den);
            num = next_num;
            den = next_den;
            assert!(t < 100000, "unresolved path; this is not a divergence certificate");
            counts.add("direct_prearrival_monotonicity_steps", 1);
        }
        let (terminal_num, terminal_den) = (num, den);
        assert!(terminal_num == BigUint::one() << t);
        for _ in 0..12 {
            a += u32::try_from(x & 1).expect("one bit");
            t += 1;
            x = shortcut(x);
            assert!((BigUint::one() << t) * big(x) * &terminal_den == pow_big(4, a) * big(n) * &terminal_num);
            counts.add("known_cycle_plateau_steps", 1);
        }
        counts.add("independent_first_arrival_paths", 1);
    }

    Finite {
        scope: "Exact finite checks through depth 20 and positive cutoff 2^20; terminal samples through 4096.",
        counts,
        rows,
        rational_enclosure_precision: 1 << 48,
        no_asymptotic_error_inferred_from_samples: true,
    }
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
        if end == 0 || rest[..end].contains('\n') {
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
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("GradeWeightMoments.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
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
            elapsed_seconds: PyFloat(elapsed),
            fresh_build: true,
            native_computation_used: false,
            log: log.strip_prefix(root).unwrap().to_str().unwrap().to_string(),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Lean passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct ExternalDependencies {
    unconditional_grade_weight_bound: [&'static str; 0],
    conditional_escape_variation_interpretation: [&'static str; 2],
    new_external_theorems_adopted: bool,
    external_modules_rebuilt: bool,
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
    written_scope: [&'static str; 4],
    finite_scope: Counter,
    external_dependencies: ExternalDependencies,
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
    let out = root.join("results/grade-weight-moments");
    fs::create_dir_all(&out).unwrap();
    let prior = [
        "results/dyadic-coalescence-defects/verification.json",
        "results/coalescence-tail/verification.json",
        "results/weighted-dissipation/verification.json",
    ];
    let mut prior_counts = Vec::new();
    for record_path in prior {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(record_path)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{record_path} {path}");
        }
        prior_counts.push((record_path.to_string(), hashes.len()));
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-grade-weight-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let finite = finite_checks();
    fs::write(out.join("replay.json"), json_text(&finite)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend(
        [SELF_PATH, "docs/GRADE-WEIGHT-MOMENTS.md", "docs/DYADIC-COALESCENCE-DEFECTS.md", "docs/WEIGHTED-DISSIPATION.md"]
            .map(String::from),
    );
    files.extend(prior.map(String::from));
    files.push("results/grade-weight-moments/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(prior_counts),
        kernel_scope: [
            "Exact scaled affine principal and correction identities for actual shortcut trajectories.",
            "The auxiliary grade weight is bounded by one and decreases at every step, in integer form.",
            "All-depth periodicity, paired next-bit recursions, and exact masses 7^t, 5^t, (10^t-7^t)/3.",
        ],
        written_scope: [
            "The auxiliary limit is arrival-grade weight on the known basin and zero on every orbit never reaching one.",
            "Explicit rational finite-time mean bound and a uniform O(X^(-log_2(8/7))) initial-interval bound.",
            "Unconditional summability of auxiliary dyadic amplitudes and finite total amplitude variation.",
            "Conditional on the prior density law and external PLD, any divergent orbit forces infinite escape-weight dyadic squared variation almost everywhere.",
        ],
        finite_scope: finite.counts.clone(),
        external_dependencies: ExternalDependencies {
            unconditional_grade_weight_bound: [],
            conditional_escape_variation_interpretation: [
                "Previously written natural-density/component law.",
                "Previously replayed target-dependent predecessor positive lower density.",
            ],
            new_external_theorems_adopted: false,
            external_modules_rebuilt: false,
        },
        not_proved: [
            "Any upper bound implying finite squared variation for the actual escape weight.",
            "A sharp logarithmic occupation upper bound or uniform decay of all moving-target densities.",
            "Vanishing escape mass, exclusion of other cycles, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: auxiliary grade-weight moments; full Collatz remains unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shortcut_steps() {
        assert_eq!(shortcut(7), 11);
        assert_eq!(shortcut(10), 5);
        assert_eq!(shortcut(0), 0);
    }

    #[test]
    fn direct_trajectory_of_three() {
        // 3 -> 5 -> 8 -> 4: two odd steps in three shortcut steps.
        let (x, a, ..) = direct(3, 3);
        assert_eq!((x, a), (4, 2));
    }

    #[test]
    fn axiom_lines_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\nnoise\n'A.c' does not depend on any axioms\n";
        let roots = axiom_roots(text);
        assert_eq!(roots, vec![("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]);
    }
}
