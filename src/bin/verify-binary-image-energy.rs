//! Kernel arithmetic and exact finite laws for binary image energy: the full depth-t image
//! density (fibre injection, ranked numerator cost, exact squared L2 energies through depth 16),
//! the direct all-return layers and their cumulative energies, finite integer interval power
//! checks on exact columns, and exact interpolation exponents, after authenticating two prior
//! records, with fresh Lean builds of ten files. Haar analysis, infinite Lp interpolation and the
//! return-tail consequences stay written. It reproduces the output of the Python script
//! `verify_binary_image_energy.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigUint;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/binary-image-energy";
const SELF_PATH: &str = "src/bin/verify-binary-image-energy.rs";
const SOURCE: &str = "lean/BinaryImageEnergy.lean";
const SOURCES: [&str; 10] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean", "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean", "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean", "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean", SOURCE];
const PRIOR: [&str; 2] = ["results/return-occupation-density/verification.json",
    "results/return-image-bounds/verification.json"];
const THEOREMS: [&str; 11] = ["total_const", "numerator_mass", "source_eq_of_numerator_eq",
    "numerator_image_residue", "quotient_injective_on_fibre", "consecutive_mass",
    "ranked_numerator_cost", "image_cost_mass", "quadratic_norm_cap", "cumulative_linear_mass",
    "cumulative_quadratic_cap"];

type Nodes = HashMap<(u32, u128), u128>;

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

/// `[numerator, denominator]` of a fraction, as JSON integers.
fn rational(x: &Fraction) -> [serde_json::Number; 2] {
    [x.numerator(), x.denominator()].map(|n| serde_json::Number::from_str(&n.to_string()).unwrap())
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn pow(base: u128, e: u32) -> u128 {
    base.checked_pow(e).expect("no overflow")
}

fn step(n: u128) -> u128 {
    if n & 1 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

fn direct(n: u128, t: u32) -> (u128, u32) {
    let (mut n, mut a) = (n, 0);
    for _ in 0..t {
        a += u32::try_from(n & 1).unwrap();
        n = step(n);
    }
    (n, a)
}

/// Integral of (sum over nodes of w*3^a*1_residue)^2, exactly as an integer.
fn energy_numerator(nodes: &Nodes) -> u128 {
    let mut result = 0u128;
    for (&(a, v), &weight) in nodes {
        result = add(result, mul(pow(3, a), mul(weight, weight)));
        for b in 0..a {
            let other = nodes.get(&(b, v % pow(3, b))).copied().unwrap_or(0);
            result = add(result, mul(mul(2, weight), mul(pow(3, b), other)));
        }
    }
    result
}

fn explicit_density(nodes: &Nodes, depth: u32) -> Vec<u128> {
    let period = pow(3, depth);
    let mut values = vec![0u128; usize::try_from(period).unwrap()];
    for (&(a, v), &weight) in nodes {
        assert!(a <= depth && v < pow(3, a));
        let mut x = v;
        while x < period {
            let slot = &mut values[usize::try_from(x).unwrap()];
            *slot = add(*slot, mul(weight, pow(3, a)));
            x += pow(3, a);
        }
    }
    values
}

#[derive(Serialize)]
struct FullRow {
    clock: u32,
    source_count: usize,
    image_fibres: usize,
    largest_fibre: usize,
    norm_squared: [serde_json::Number; 2],
    proven_upper: [serde_json::Number; 2],
}

fn full_image_laws(counts: &mut Counter) -> (Vec<Nodes>, Vec<FullRow>) {
    let (mut levels, mut rows) = (Vec::new(), Vec::new());
    // The frontier recurrence lifts the source at each new binary bit.
    let mut frontier: Vec<(u128, u32, u128)> = vec![(0, 0, 0)]; // endpoint, count, affine numerator
    for t in 0..17u32 {
        let mut nodes = Nodes::new();
        let mut fibres: HashMap<(u32, u128), Vec<u128>> = HashMap::new();
        let mut seen: HashSet<(u32, u128)> = HashSet::new();
        let (mut cube_mass, mut numerator_mass) = (0u128, 0u128);
        for (r, &(x, a, n)) in frontier.iter().enumerate() {
            let r = u128::try_from(r).unwrap();
            assert!(direct(r, t) == (x, a));
            assert!(n == (x << t).checked_sub(mul(pow(3, a), r)).expect("N is not negative"));
            assert!(a <= t && seen.insert((a, n)));
            let v = x % pow(3, a);
            assert!(n % pow(3, a) == (v << t) % pow(3, a));
            fibres.entry((a, v)).or_default().push(n);
            *nodes.entry((a, v)).or_insert(0) += 1;
            cube_mass = add(cube_mass, pow(3, a));
            numerator_mass = add(numerator_mass, n);
            counts.add("direct_full_period_source_checks", 1);
        }
        let four_t = pow(4, t);
        let tt = u128::from(t);
        assert!(cube_mass == four_t);
        assert!(4 * numerator_mass == mul(tt, four_t));
        assert!(4 * add(cube_mass, numerator_mass) == mul(tt + 4, four_t));
        let mut diagonal = 0u128;
        for (&(a, _), nums) in &fibres {
            let d = pow(3, a);
            let m = u128::try_from(nums.len()).unwrap();
            let mut quotients: Vec<u128> = nums.iter().map(|n| n / d).collect();
            quotients.sort();
            assert!(quotients.iter().collect::<BTreeSet<_>>().len() == nums.len());
            assert!(quotients.iter().enumerate().all(|(j, &q)| q >= u128::try_from(j).unwrap()));
            let total = nums.iter().fold(0u128, |s, &n| add(s, add(d, n)));
            assert!(mul(d, mul(m, m)) <= mul(2, total));
            diagonal = add(diagonal, mul(d, mul(m, m)));
            counts.add("injective_fibre_and_rank_checks", 1);
        }
        let energy = energy_numerator(&nodes);
        assert!(energy <= mul(tt + 1, diagonal));
        assert!(diagonal <= mul(2, add(cube_mass, numerator_mass)));
        assert!(mul(2, energy) <= mul(mul(tt + 1, tt + 4), four_t));
        assert!(energy <= mul(mul(tt + 2, tt + 2), four_t));
        counts.add("complete_finite_quadratic_energy_checks", 1);
        if t <= 8 {
            let values = explicit_density(&nodes, t);
            assert!(values.iter().fold(0u128, |s, &x| add(s, x)) == mul(pow(3, t), 1 << t));
            assert!(values.iter().fold(0u128, |s, &x| add(s, mul(x, x))) == mul(pow(3, t), energy));
            counts.add("direct_ternary_energy_values", u64::try_from(values.len()).unwrap());
            counts.add("independent_ternary_energy_cross_checks", 1);
        }
        rows.push(FullRow {
            clock: t,
            source_count: frontier.len(),
            image_fibres: fibres.len(),
            largest_fibre: fibres.values().map(Vec::len).max().unwrap(),
            norm_squared: rational(&Fraction::new(energy, four_t)),
            proven_upper: rational(&Fraction::new(mul(tt + 1, tt + 4), 2u128)),
        });
        levels.push(nodes);
        if t != 16 {
            let mut following = vec![None; 2 * frontier.len()];
            for (r, &(x, a, n)) in frontier.iter().enumerate() {
                for bit in 0..2u128 {
                    let lifted = add(x, mul(bit, pow(3, a)));
                    let parity = lifted & 1;
                    let at = r + usize::try_from(bit << t).unwrap();
                    following[at] = Some((
                        step(lifted),
                        a + u32::try_from(parity).unwrap(),
                        add(mul(pow(3, u32::try_from(parity).unwrap()), n), mul(1 << t, parity)),
                    ));
                }
            }
            frontier = following.into_iter().map(Option::unwrap).collect();
        }
    }
    (levels, rows)
}

/// Direct adjacent trajectories, killed only at balanced fusion: `(a, x, |x-y|)`.
fn selected_return_at(n: u128, t: u32) -> Option<(u32, u128, u128)> {
    let (mut x, mut y, mut a, mut b) = (n, n + 1, 0u32, 0u32);
    for _ in 1..=t {
        a += u32::try_from(x & 1).unwrap();
        b += u32::try_from(y & 1).unwrap();
        x = step(x);
        y = step(y);
        if a == b && x == y {
            return None;
        }
    }
    if a == b { Some((a, x, x.abs_diff(y))) } else { None }
}

#[derive(Serialize)]
struct ReturnRow {
    clock_cutoff: u32,
    selected_prefixes_at_clock: u128,
    total_return_prefixes: usize,
    occupation_mass: [serde_json::Number; 2],
    norm_squared: [serde_json::Number; 2],
}

type Record = (u32, u128, u32, u128, u128); // clock, source, count, endpoint, difference

fn all_return_laws(levels: &[Nodes], counts: &mut Counter) -> (Vec<Record>, Vec<ReturnRow>) {
    let (mut rows, mut records): (Vec<ReturnRow>, Vec<Record>) = (Vec::new(), Vec::new());
    for t in 1..17u32 {
        let mut layer = Nodes::new();
        for r in (0..(1u128 << t)).step_by(2) {
            let returned = selected_return_at(r, t);
            counts.add("independent_adjacent_source_trajectories", 1);
            let Some((a, x, d)) = returned else { continue };
            assert!(d > 0);
            *layer.entry((a, x % pow(3, a))).or_insert(0) += 1;
            records.push((t, r, a, x, d));
            counts.add("nonfused_return_prefixes", 1);
        }
        assert!(layer.iter().all(|(node, &w)| w <= levels[usize::try_from(t).unwrap()].get(node).copied().unwrap_or(0)));
        let layer_energy = energy_numerator(&layer);
        assert!(layer_energy <= energy_numerator(&levels[usize::try_from(t).unwrap()]));
        let mut cumulative = Nodes::new();
        for &(clock, _, a, x, _) in &records {
            let slot = cumulative.entry((a, x % pow(3, a))).or_insert(0);
            *slot = add(*slot, 1u128 << (t - clock));
        }
        let energy = energy_numerator(&cumulative);
        let tt = u128::from(t);
        assert!(mul(4, energy) <= mul(mul(mul(tt, tt), pow(tt + 5, 2)), pow(4, t)));
        assert!(energy <= mul(mul(9, pow(tt, 4)), pow(4, t)));
        counts.add("selected_layer_domination_checks", 1);
        counts.add("all_return_quadratic_energy_checks", 1);
        let occupation = cumulative.values().fold(0u128, |s, &w| add(s, w));
        rows.push(ReturnRow {
            clock_cutoff: t,
            selected_prefixes_at_clock: layer.values().fold(0u128, |s, &w| add(s, w)),
            total_return_prefixes: records.len(),
            occupation_mass: rational(&Fraction::new(occupation, 1u128 << t)),
            norm_squared: rational(&Fraction::new(energy, pow(4, t))),
        });
    }
    (records, rows)
}

#[derive(Serialize)]
struct IntervalRow {
    cutoff: u32,
    period: u128,
    scope: &'static str,
}

fn explicit_density_big(nodes: &HashMap<(u32, u128), BigUint>, depth: u32) -> Vec<BigUint> {
    let period = pow(3, depth);
    let mut values = vec![BigUint::from(0u8); usize::try_from(period).unwrap()];
    for (&(a, v), weight) in nodes {
        assert!(a <= depth && v < pow(3, a));
        let mut x = v;
        while x < period {
            values[usize::try_from(x).unwrap()] += weight * BigUint::from(pow(3, a));
            x += pow(3, a);
        }
    }
    values
}

fn interval_and_column_checks(records: &[Record], counts: &mut Counter) -> Vec<IntervalRow> {
    let mut rows = Vec::new();
    for h in [6u32, 8, 10] {
        let period = pow(3, h);
        let mut columns = Vec::new();
        for beta in 0..3u32 {
            let mut nodes: HashMap<(u32, u128), BigUint> = HashMap::new();
            for &(t, _, a, x, d) in records {
                if t <= h {
                    *nodes.entry((a, x % pow(3, a))).or_default() +=
                        (BigUint::from(1u8) << (h - t)) * BigUint::from(d).pow(beta);
                }
            }
            columns.push(explicit_density_big(&nodes, h));
        }
        for i in 0..columns[0].len() {
            assert!(&columns[1][i] * &columns[1][i] <= &columns[0][i] * &columns[2][i]);
            counts.add("exact_column_holder_values", 1);
        }
        for beta in 0..2 {
            for power in [2u32, 3] {
                let values: Vec<BigUint> = columns[beta].iter().map(|x| x.pow(power)).collect();
                let full: BigUint = values.iter().sum();
                for start in [0u128, 17, 10u128.pow(12) + 39] {
                    for length in [1, period - 1, period, period + 1, 2 * period + 17] {
                        let mut sampled = BigUint::from(0u8);
                        for j in 0..length {
                            sampled += &values[usize::try_from((start + j) % period).unwrap()];
                        }
                        assert!(BigUint::from(period) * &sampled <= BigUint::from(length + period) * &full);
                        if length == period {
                            assert!(sampled == full);
                        }
                        counts.add("periodic_integer_interval_power_checks", 1);
                    }
                }
            }
        }
        rows.push(IntervalRow {
            cutoff: h,
            period,
            scope: "Finite integer powers only; beta=1,2 and p=2,3 are not claimed as infinite moment ranges.",
        });
    }
    rows
}

#[derive(Serialize)]
struct Example {
    beta: [serde_json::Number; 2],
    gamma: [serde_json::Number; 2],
    base_power: [serde_json::Number; 2],
    weighted_power: [serde_json::Number; 2],
}

fn fi(n: i64) -> Fraction {
    Fraction::from(n)
}

fn fr(n: i64, d: i64) -> Fraction {
    Fraction::new(n, d)
}

fn exponent_checks(counts: &mut Counter) -> Vec<Example> {
    let mut examples = Vec::new();
    for d in 2..=100i64 {
        for n in d + 1..2 * d {
            let p = fr(n, d);
            let theta = (fi(2) - &p) / &p;
            let eta = fi(2) * (&p - fi(1)) / &p;
            let exponent = -&theta / fi(2) + fi(2) * &eta;
            assert!(&theta + &eta == fi(1) && theta > fi(0) && theta < fi(1) && eta > fi(0) && eta < fi(1));
            assert!(exponent == fr(9, 2) - fi(5) / &p);
            assert!((exponent < fi(0)) == (p < fr(10, 9)));
            counts.add("exact_interpolation_exponent_checks", 1);
        }
    }
    for beta in [fi(0), fr(1, 8), fr(1, 4), fr(3, 8)] {
        let limit_p = fi(10) / (fi(9) + fi(2) * &beta);
        for d in [16i64, 64, 256] {
            let gamma = fr(1, 2) - fr(1, d);
            let p0 = fr(10, 9) - fr(1, d);
            if beta >= gamma {
                continue;
            }
            let theta = &beta / &gamma;
            let p = fi(1) / (&theta + (fi(1) - &theta) / &p0);
            assert!(fi(1) < p && p < limit_p);
            assert!(fi(1) / &p == &theta + (fi(1) - &theta) / &p0);
            counts.add("exact_weighted_exponent_checks", 1);
            examples.push(Example {
                beta: rational(&beta),
                gamma: rational(&gamma),
                base_power: rational(&p0),
                weighted_power: rational(&p),
            });
        }
    }
    examples
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-binary-image-")`.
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
    let path = env::temp_dir().join(format!("collatz-binary-image-{suffix}"));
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

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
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
            assert!(roots.len() == THEOREMS.len());
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("BinaryImageEnergy.{t}")).collect();
            assert!(names == expected.iter().map(String::as_str).collect());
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
struct Replay {
    full_image_laws: Vec<FullRow>,
    all_return_laws: Vec<ReturnRow>,
    finite_interval_checks: Vec<IntervalRow>,
    weighted_exponent_examples: Vec<Example>,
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
    written_scope: [&'static str; 6],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut authenticated = OrderedMap::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed", "{prior}");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        authenticated.insert(prior, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    let (levels, full_rows) = full_image_laws(&mut counts);
    println!("Full binary image laws, fibre injection, and exact L2 energies passed.");
    let (records, occupation_rows) = all_return_laws(&levels, &mut counts);
    println!("Direct all-return layers and cumulative exact L2 energies passed.");
    let finite_interval_checks = interval_and_column_checks(&records, &mut counts);
    let weighted_exponent_examples = exponent_checks(&mut counts);
    let replay = Replay {
        full_image_laws: full_rows,
        all_return_laws: occupation_rows,
        finite_interval_checks,
        weighted_exponent_examples,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/BINARY-IMAGE-ENERGY.md", "docs/RETURN-OCCUPATION-DENSITY.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/binary-image-energy/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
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
        builds,
        prior_hashes_validated: authenticated,
        kernel_scope: [
            "At every depth, equal odd count and affine numerator identify a source within its binary period.",
            "Affine numerator quotient is injective on each fixed-count ternary image fibre.",
            "Ranked numerator cost, exact full-period numerator mass, combined cubic/numerator mass, and polynomial sum arithmetic.",
        ],
        written_scope: [
            "Full depth-t image density has squared L2 norm at most (t+1)*(t+4)/2.",
            "All-return truncation through H has L2 norm at most H*(H+5)/2 <= 3*H^2.",
            "Existing all-return L1 clock tail plus dyadic interpolation gives K*_0 in Lp for 1<=p<10/9.",
            "Separation-weighted all-return density K*_beta is in Lp for 0<=beta<1/2 and 1<=p<10/(9+2*beta).",
            "Every finite logarithmic moment order follows for each beta<1/2.",
            "Integer interval pth means of the truncated density are bounded by (1+3^H/M) times the full Haar pth moment.",
        ],
        finite_scope: counts,
        floating_scope: "None in verification decisions.",
        external_scope: "Quotient-counting idea credited to Valbuena; no external stationary theorem or mixing result is used. Existing written project occupation bounds are reused.",
        not_proved: [
            "The endpoint p=10/(9+2*beta), optimal integrability, or full L2 integrability.",
            "Infinite-cutoff sampling bounds on a fixed ordinary integer interval.",
            "A uniform complementary power norm for actual accumulated gradients or the required density-gradient pairing.",
            "A bounded actual-energy subsequence, escape exclusion, other-cycle exclusion, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: kernel and exact finite image energy checks; infinite Lp analysis remains written and Collatz unresolved.");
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
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\nnoise\n'A.c' does not depend on any axioms\n";
        assert_eq!(axiom_roots(text), [("A.b".into(), "propext, Quot.sound".into()), ("A.c".into(), String::new())]);
    }

    #[test]
    fn collatz_steps_and_energy_of_small_cases() {
        assert_eq!((step(5), step(8)), (8, 4));
        assert_eq!(direct(3, 3), (4, 2));
        let mut nodes = Nodes::new();
        nodes.insert((0, 0), 2);
        nodes.insert((1, 1), 1);
        // 1*4 + 3*1 + 2*1*1*2 = 11
        assert_eq!(energy_numerator(&nodes), 11);
        assert_eq!(selected_return_at(0, 1), None);
    }

    #[test]
    fn rationals_are_reduced() {
        let r = rational(&Fraction::new(6, 4));
        assert_eq!((r[0].to_string(), r[1].to_string()), ("3".to_string(), "2".to_string()));
    }
}
