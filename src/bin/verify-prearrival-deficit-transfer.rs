//! Finite exact replay for the written prearrival/lifetime-deficit transfer: lifetime-deficit
//! recursions, prearrival cost bounds, affine clone families and a 404-bit witness, after
//! authenticating the two prior records, with fresh Lean builds of eleven files. No universal
//! convergence or uniform deficit bound is inferred. It reproduces the output of the Python script
//! `verify_prearrival_deficit_transfer.py`.

#[path = "../prearrival_deficit_transfer.rs"]
mod prearrival_deficit_transfer;
#[path = "../signed_arrival_windows.rs"]
mod signed_arrival_windows;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use prearrival_deficit_transfer::{
    CloneEndpoint, Deficits, Enclosure, Ratio, Prearrival, enclose, prearrival, ratio, step,
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/prearrival-deficit-transfer";
const SELF_PATH: &str = "src/bin/verify-prearrival-deficit-transfer.rs";
const SIGNED_PATH: &str = "src/signed_arrival_windows.rs";
const SOURCE: &str = "lean/PrearrivalDeficitTransfer.lean";
const THEOREMS: [&str; 13] = [
    "lifted_one_multiple", "clone_common_clock", "clone_seed_equation",
    "clone_shell", "clone_current_reversal", "large_endpoint_no_arrival",
    "unit_doubling_to_one", "first_arrival_ten", "ten_window",
    "clone_retained_seven_eighths", "halving_clock_bound",
    "odd_output_unit", "positive_hits_unit",
];
const PRIOR: [&str; 2] = [
    "results/signed-arrival-windows/verification.json",
    "results/reversal-persistence/verification.json",
];

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn bits(n: &BigInt) -> u64 {
    n.bits()
}

/// `1 << e`.
fn pow2(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).unwrap()
}

/// `base**e`.
fn pow(base: u64, e: u64) -> BigInt {
    num_traits::pow(BigInt::from(base), usize::try_from(e).unwrap())
}

fn precision() -> BigInt {
    pow2(96)
}

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

struct Arrival {
    clock: u64,
    peak_bits: u64,
    deficit: Fraction,
    weights: Vec<Fraction>,
}

fn direct_arrival(n: &BigInt, counts: &mut Counter, weights: bool) -> Arrival {
    let (mut x, mut t, mut peak, mut seen) = (n.clone(), 0u64, n.clone(), HashSet::<BigInt>::new());
    let (mut w, mut deficit, mut history) = (Fraction::one(), Fraction::zero(), Vec::new());
    let mut a = 0u64;
    while !x.is_one() {
        assert!(!seen.contains(&x), "Unexpected cycle {n} {x}");
        assert!(t < 100000, "Unresolved fuel limit; not a divergence certificate.");
        seen.insert(x.clone());
        if weights {
            history.push(w.clone());
            deficit += Fraction::one() - &w;
            assert!(fi(6 * (t + 1)) <= fi(20) * fi(n.clone()) * &deficit + fi(n * 3));
            counts.add("finite_prefix_deficit_clock_bounds", 1);
            if is_odd(&x) {
                w *= Fraction::new(&x * 3, &x * 3 + 1);
            }
        }
        a += u64::from(is_odd(&x));
        x = step(&x);
        t += 1;
        if x > peak {
            peak = x.clone();
        }
    }
    if weights {
        assert!(w == Fraction::new(n * pow(3, a), pow2(t)));
    }
    counts.add("independent_first_arrival_steps", t);
    counts.add("independent_first_arrivals", 1);
    Arrival { clock: t, peak_bits: bits(&peak), deficit, weights: history }
}

#[derive(Serialize)]
struct Sample {
    source: u64,
    first_arrival: u64,
    exact_deficit: Ratio,
}

#[derive(Serialize)]
struct FiniteDeficits {
    clock_bound_source_maximum: u64,
    upper_bound_parent_interval: [u64; 2],
    samples: Vec<Sample>,
}

fn json_ratio_pair(v: &serde_json::Value) -> Fraction {
    let part = |i: usize| v[i].to_string().parse::<BigInt>().expect("an integer");
    Fraction::new(part(0), part(1))
}

fn finite_deficits(counts: &mut Counter, data: &mut Deficits) -> FiniteDeficits {
    let mut samples = Vec::new();
    for n in 1u64..=(1 << 14) {
        let nb = BigInt::from(n);
        let (t, d) = data.get(&nb, counts);
        assert!(fi(6 * t) <= fi(20 * n) * &d + fi(3 * n));
        counts.add("finite_lifetime_clock_bounds", 1);
        if n <= 1024 || [6171, 10971, 16384].contains(&n) {
            let direct = direct_arrival(&nb, counts, true);
            assert!((t, d.clone()) == (direct.clock, direct.deficit));
            counts.add("independent_deficit_sum_checks", 1);
        }
        if n <= 8192 {
            assert!(data.get(&BigInt::from(2 * n), counts) == (t + 1, d.clone()));
            counts.add("exact_doubling_deficits", 1);
        }
        if n > 1 && n & 1 == 1 {
            let (tu, du) = data.get(&step(&nb), counts);
            assert!(fi(3 * n + 1) * &d == fi(3 * n) * &du + fi(tu) && t == tu + 1);
            assert!(fi(t) <= fi(3 * n + 1) * &d + fi(1));
            counts.add("exact_odd_deficit_and_clock_identities", 1);
        }
        if n <= 4096 && n % 3 != 0 {
            let e = (0u64..6).find(|e| ((n << e) % 9) == 1).expect("an exponent below six");
            assert!(data.get(&BigInt::from(n << e), counts) == (t + e, d.clone()));
            counts.add("exact_unit_doubling_transfers", 1);
        }
    }
    let old: serde_json::Value =
        serde_json::from_slice(&fs::read(root("results/signed-arrival-windows/replay.json")).unwrap()).unwrap();
    let old = old["finite_signed_bands"]["rows"].as_array().expect("rows");
    let mut band_totals = vec![[BigInt::zero(), BigInt::zero()]; 12];
    for n in 1u64..(1 << 12) {
        let nb = BigInt::from(n);
        let q = 3 * n + 2;
        let (tq, dq) = data.get(&BigInt::from(q), counts);
        let cell = prearrival(&nb, counts, None);
        assert!(cell.stop <= tq);
        let middle = &dq + Fraction::new(2 * tq, q);
        assert!(cell.h <= middle && middle <= Fraction::new(23, 3) * &dq + fi(1));
        counts.add("finite_one_trajectory_upper_bounds", 1);
        let num = cell.h.numerator() * precision();
        let den = cell.h.denominator();
        let (lo, rem) = (&num / den, &num % den);
        let level = usize::try_from(cell.level).unwrap();
        band_totals[level][0] += &lo;
        band_totals[level][1] += lo + BigInt::from(u8::from(!rem.is_zero()));
    }
    for (k, [lo, hi]) in band_totals.iter().enumerate() {
        let previous = &old[k]["unhalved_mean_costs"]["before_both_arrivals"];
        let scale = pow2(u64::try_from(k).unwrap()) * precision();
        assert!(Fraction::new(lo.clone(), scale.clone()) <= json_ratio_pair(&previous["upper"]));
        assert!(json_ratio_pair(&previous["lower"]) <= Fraction::new(hi.clone(), scale));
        counts.add("authenticated_prearrival_band_comparisons", 1);
    }
    for n in [1u64, 5, 7, 10, 27, 55, 82, 109, 597484, 1021741, 4086964] {
        let nb = BigInt::from(n);
        let (t, d) = data.get(&nb, counts);
        let direct = direct_arrival(&nb, counts, true);
        assert!((t, d.clone()) == (direct.clock, direct.deficit));
        counts.add("independent_deficit_sum_checks", 1);
        samples.push(Sample { source: n, first_arrival: t, exact_deficit: ratio(&d) });
    }
    assert!(data.get(&BigInt::from(10), counts) == (5, Fraction::new(3, 16)));
    println!("Finite deficit recurrences and prearrival upper bounds passed.");
    FiniteDeficits {
        clock_bound_source_maximum: 1 << 14,
        upper_bound_parent_interval: [1, 1 << 12],
        samples,
    }
}

#[derive(Serialize)]
struct LargeSummary {
    enclosure: Enclosure,
    numerator_bits: u64,
    denominator_bits: u64,
    numerator_unsigned_big_endian_sha256: String,
    denominator_unsigned_big_endian_sha256: String,
}

/// Exact checks without printing 48000-bit fractions.
fn exact_large_summary(x: &Fraction) -> LargeSummary {
    let integer_hash = |n: &BigInt| {
        assert!(!n.is_negative());
        let bytes = n.magnitude().to_bytes_be();
        Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect::<String>()
    };
    LargeSummary {
        enclosure: enclose(x),
        numerator_bits: bits(x.numerator()),
        denominator_bits: bits(x.denominator()),
        numerator_unsigned_big_endian_sha256: integer_hash(x.numerator()),
        denominator_unsigned_big_endian_sha256: integer_hash(x.denominator()),
    }
}

#[derive(Serialize)]
struct CloneRow {
    target: u64,
    j: u64,
    source: String,
    source_bits: u64,
    level: u64,
    clone_clock: u64,
    target_arrival: u64,
    parent_first_arrival: u64,
    child_first_arrival: u64,
    parent_peak_bits: u64,
    exact_target_deficit: Ratio,
    omitted_prefix_deficit: Ratio,
    normalization: Ratio,
    #[serde(rename = "H")]
    h: LargeSummary,
    parent_complete_loss_cap: Enclosure,
    prearrival_parent_loss: Enclosure,
    limiting_prearrival_cost: Ratio,
    limit_error_upper_bound: Ratio,
    #[serde(skip_serializing_if = "Option::is_none")]
    prearrival_charge_ratio: Option<Enclosure>,
    #[serde(skip_serializing_if = "Option::is_none")]
    analytic_prearrival_loss_upper_bound: Option<Ratio>,
    #[serde(skip_serializing_if = "Option::is_none")]
    complete_budget_failure_margin: Option<Enclosure>,
}

#[derive(Serialize)]
struct Clones {
    rows: Vec<CloneRow>,
    scope: &'static str,
}

fn bit_length(n: u64) -> u64 {
    u64::from(64 - n.leading_zeros())
}

fn clone_replays(counts: &mut Counter, data: &mut Deficits) -> Clones {
    let mut cases = BTreeSet::<(u64, u64)>::new();
    for j in [2u64, 3, 4, 8, 16, 32, 64, 128] {
        cases.insert((10, j));
    }
    for v in [10u64, 19, 28, 37, 55, 82, 109, 597484, 4086964] {
        let (tau, _) = data.get(&BigInt::from(v), counts);
        let j = 64.max((tau + 3) / 3);
        cases.insert((v, j));
        cases.insert((v, j + 2));
    }
    let mut rows = Vec::new();
    for (v, j) in cases {
        let vb = BigInt::from(v);
        assert!(v > 1 && v % 9 == 1);
        let (tau, deficit) = data.get(&vb, counts);
        let path = direct_arrival(&vb, counts, true);
        let ell = bit_length(8 * v / 9) - 1;
        assert!(ell >= 3 && 9 * pow2(ell) <= BigInt::from(8 * v) && BigInt::from(8 * v) < 9 * pow2(ell + 1));
        let h0 = ell - 3;
        assert!(h0 < tau);
        let mut prefix = Fraction::zero();
        for w in &path.weights[..usize::try_from(h0).unwrap()] {
            prefix += Fraction::one() - w;
        }
        assert!(prefix < Fraction::new(1, 27));
        counts.add("exact_omitted_prefix_bounds", 1);
        let bv = Fraction::new(9 * pow2(ell), 8 * v);
        assert!(Fraction::new(1, 2) < bv && bv <= Fraction::one());
        let (a, big_t) = (3 * j - 1, 6 * j + 3);
        let big_x: BigInt = pow(3, a) * &vb + 1;
        let n = 8 * (pow(64, j) * &vb - 1) / 9;
        assert!(9 * (&n / 8) + 1 == pow(64, j) * &vb);
        assert!(bits(&n) - 1 == 6 * j + ell);
        assert!(a >= tau && big_x > pow2(tau));
        let clone = CloneEndpoint { t: big_t, x: big_x.clone(), v: vb.clone(), a, tau };
        let cell: Prearrival = prearrival(&n, counts, Some(&clone));
        assert!(cell.stop == big_t + tau && cell.child_endpoint.is_one());
        assert!(cell.parent_endpoint > BigInt::one());
        let limit = &bv * &bv * (&deficit - &prefix);
        let error = Fraction::new(2, 3) * &bv * &bv * (fi(pow2(tau)) + fi(2 * tau)) / fi(big_x.clone());
        assert!(!(&limit - &cell.h).is_negative() && &limit - &cell.h <= error);
        counts.add("exact_clone_limit_error_bounds", 1);
        let mut partial = Fraction::zero();
        for l in h0..=tau {
            if l > h0 {
                partial += Fraction::one() - &path.weights[usize::try_from(l - 1).unwrap()];
            }
            let partial_limit = &bv * &bv * &partial;
            let partial_error = Fraction::new(2, 3) * &bv * &bv * (fi(pow2(l)) + fi(2 * l)) / fi(big_x.clone());
            let cost = &cell.prefix_costs[&i64::try_from(l).unwrap()];
            assert!(!(&partial_limit - cost).is_negative() && &partial_limit - cost <= partial_error);
            counts.add("exact_finite_prefix_clone_error_bounds", 1);
        }
        let parent = direct_arrival(&n, counts, false);
        let other = direct_arrival(&(&n * 3 + 2), counts, false);
        assert!(other.clock == big_t + tau && parent.clock > other.clock);
        let mut row = CloneRow {
            target: v,
            j,
            source: n.to_string(),
            source_bits: bits(&n),
            level: cell.level,
            clone_clock: big_t,
            target_arrival: tau,
            parent_first_arrival: parent.clock,
            child_first_arrival: other.clock,
            parent_peak_bits: parent.peak_bits,
            exact_target_deficit: ratio(&deficit),
            omitted_prefix_deficit: ratio(&prefix),
            normalization: ratio(&bv),
            h: exact_large_summary(&cell.h),
            parent_complete_loss_cap: enclose(&cell.budget),
            prearrival_parent_loss: enclose(&cell.window_loss),
            limiting_prearrival_cost: ratio(&limit),
            limit_error_upper_bound: ratio(&error),
            prearrival_charge_ratio: None,
            analytic_prearrival_loss_upper_bound: None,
            complete_budget_failure_margin: None,
        };
        if v == 10 {
            assert!(limit == Fraction::new(243, 1600));
            assert!(cell.h >= Fraction::new(21, 256));
            let cap = Fraction::new(93, big_x.clone());
            assert!(cell.window_loss.is_positive() && cell.window_loss <= cap);
            assert!(&cell.h / &cell.window_loss >= Fraction::new(7 * &big_x, 7936));
            counts.add("finite_small_suffix_loss_obstructions", 1);
            row.prearrival_charge_ratio = Some(enclose(&(&cell.h / &cell.window_loss)));
            row.analytic_prearrival_loss_upper_bound = Some(ratio(&cap));
        }
        if (v, j) == (597484, 64) {
            assert!(bits(&n) == 404 && cell.level == 403);
            assert!(parent.clock == 1863 && other.clock == 538);
            assert!(cell.h > &cell.budget + Fraction::new(1, 200));
            row.complete_budget_failure_margin = Some(enclose(&(&cell.h - &cell.budget)));
            counts.add("exact_complete_future_charge_counterexamples", 1);
        }
        rows.push(row);
        println!("Exact clone passed: {v} {j} parent bits: {}", bits(&n));
    }
    assert!(counts.get("exact_complete_future_charge_counterexamples") == 1);
    Clones {
        rows,
        scope: "Finite clone and arrival checks. The all-j loss obstruction and supremum equivalence are written arguments using the kernel inputs.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-deficit-transfer-")`.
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
    let path = env::temp_dir().join(format!("collatz-deficit-transfer-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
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

fn sources() -> Vec<&'static str> {
    let mut all = signed_arrival_windows::SOURCES.to_vec();
    all.extend(["lean/OrderedWeightDrift.lean", "lean/ReversalPersistence.lean", SOURCE]);
    all
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in sources() {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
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
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("PrearrivalDeficitTransfer.{t}")).collect();
            assert!(names == expected.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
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

/// Python's `datetime.now(timezone.utc).isoformat()`.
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
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    finite_deficits: &'a FiniteDeficits,
    clones: &'a Clones,
    counts: &'a Counter,
    infinite_scope: &'static str,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    floating_scope: &'static str,
    kernel_scope: [&'static str; 5],
    written_scope: [&'static str; 5],
    external_scope: &'static str,
    not_proved: [&'static str; 5],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: &'a Counter,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    let mut data = Deficits::new();
    let deficits = finite_deficits(&mut counts, &mut data);
    let clones = clone_replays(&mut counts, &mut data);
    let replay = Replay {
        finite_deficits: &deficits,
        clones: &clones,
        counts: &counts,
        infinite_scope: "None in the finite replay. The all-parameter transfer and loss obstruction are written arguments.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = sources().into_iter().map(String::from).collect();
    files.extend(
        [
            SELF_PATH, SIGNED_PATH,
            "src/bin/verify-gradient-clock-obstruction.rs", "src/bin/verify-known-basin-nonfusion-trace.rs",
            "src/bin/verify-dyadic-coalescence-defects.rs", "src/annulus_time_budgets.rs",
            "docs/PREARRIVAL-DEFICIT-TRANSFER.md", "docs/SIGNED-ARRIVAL-WINDOWS.md",
            "docs/REVERSAL-PERSISTENCE.md", PRIOR[0], PRIOR[1],
            "results/signed-arrival-windows/replay.json", "results/prearrival-deficit-transfer/replay.json",
        ]
        .map(String::from),
    );
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        kernel_scope: [
            "Parametric affine clone endpoints, counts, seeds and source bands.",
            "Current count reversal and finite no-arrival conditions at large endpoints.",
            "Doubling a unit into one modulo nine and finite halving clock comparison.",
            "The five-step target-ten suffix and a uniform parent-retention lower bound.",
            "Every positive orbit reaches a unit modulo three, without assuming convergence.",
        ],
        written_scope: [
            "Exact lifetime-deficit recursion and its linear-clock implication.",
            "Uniform pointwise prearrival cost is equivalent to uniform lifetime deficit on the known unit basin, with explicit constants.",
            "The unrestricted finite-prefix prearrival supremum is finite exactly when universal convergence and a uniform known-unit lifetime deficit both hold; neither condition is proved.",
            "An infinite affine family has positive prearrival cost but vanishing parent losses during that interval.",
            "A finite 404-bit convergent witness exceeds the complete future parent-loss budget with multiplier one.",
        ],
        external_scope: "None. No external analytic theorem, packing hypothesis or universal convergence premise is used.",
        not_proved: [
            "Finiteness or infinitude of either supremum D_star or H_star.",
            "Uniform pointwise or averaged prearrival bounds.",
            "Failure of every multiplier when all future parent losses are available for prearrival cost.",
            "Universal convergence of the constructed parent family.",
            "Reversed drift, Q, escape exclusion, additional-cycle exclusion or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("{}", json_text(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: &counts }).trim_end_matches('\n'));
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
    fn large_summary_hashes_unsigned_big_endian_bytes() {
        // Python: sha256((256).to_bytes(2, "big")) and sha256((0).to_bytes(1, "big")).
        let s = exact_large_summary(&Fraction::new(256, 3));
        assert_eq!((s.numerator_bits, s.denominator_bits), (9, 2));
        let digest_of = |bytes: &[u8]| -> String { Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect() };
        assert_eq!(s.numerator_unsigned_big_endian_sha256, digest_of(&[1, 0]));
        let z = exact_large_summary(&Fraction::zero());
        assert_eq!(z.numerator_unsigned_big_endian_sha256, digest_of(&[0]));
    }

    #[test]
    fn direct_arrival_of_ten() {
        let mut counts = Counter::new();
        let a = direct_arrival(&BigInt::from(10), &mut counts, true);
        assert_eq!((a.clock, a.deficit), (5, Fraction::new(3, 16)));
    }
}
