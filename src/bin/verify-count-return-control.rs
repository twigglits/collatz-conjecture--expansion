//! Finite checks supporting the written count-return probability argument: exact pair-state laws
//! against actual residue orbits, the full-gap restart accounting through depth 24, the exact
//! holding-prefix congruence counts, prescribed paths against actual orbits for all distances up
//! to 8192, integer constants, the checks of two earlier records, and the fresh Lean builds.
//!
//! The kernel audit covers arithmetic and restart identities, not the full stochastic proof.
//! Exact finite distributions are not asymptotic evidence. It replaced
//! `verify_count_return_control.py` and produces the same output.

use collatz_search::python_dict::Counter;
use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-count-return-control.rs";
const SOURCE: &str = "lean/CountReturnControl.lean";
const SOURCES: [&str; 4] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean", "lean/EscapeWeightRefinements.lean", SOURCE];
const PRIOR: [&str; 2] = [
    "results/coalescence-energy-caps/verification.json",
    "results/reversal-persistence/verification.json",
];
const THEOREMS: [&str; 12] = [
    "absolute_pair_restart", "raw_children", "raw_mass_recurrence",
    "holding_coefficient_bound", "balanced_even_transition",
    "balanced_odd_departure", "positive_even_hold", "positive_odd_return",
    "odd_return_descent", "even_return_descent",
    "fractional_constant_checks", "return_budget_constants",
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

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

// Checked integer arithmetic (Python integers do not wrap).
fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("no overflow")
}
fn sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b).expect("no overflow")
}
fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}
fn pow3(e: i128) -> i128 {
    3i128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn step(n: i128) -> i128 {
    if n & 1 == 1 { add(mul(3, n), 1).div_euclid(2) } else { n.div_euclid(2) }
}

/// `(n after t steps, number of odd values met)`.
fn direct(t: i128, mut n: i128) -> (i128, i128) {
    let mut a = 0;
    for _ in 0..t {
        a += n & 1;
        n = step(n);
    }
    (n, a)
}

fn state_from_endpoints(x: i128, a: i128, y: i128, b: i128) -> (i128, i128) {
    if a == b {
        (0, (y - x).abs())
    } else if a < b {
        (b - a, sub(y, mul(pow3(b - a), x)))
    } else {
        (a - b, sub(x, mul(pow3(a - b), y)))
    }
}

type State = (i128, i128);

fn children(d: i128, c: i128) -> [State; 2] {
    if c.rem_euclid(2) == 0 {
        [(d, c.div_euclid(2)), (d, sub(add(mul(3, c), 1), pow3(d)).div_euclid(2))]
    } else if d != 0 {
        let (dd, cc) = (d - 1, sub(c, pow3(d - 1)).div_euclid(2));
        [(d + 1, add(mul(3, c), 1).div_euclid(2)), (dd, if dd == 0 { cc.abs() } else { cc })]
    } else {
        [(1, add(mul(3, c), 1).div_euclid(2)), (1, sub(1, mul(3, c)).div_euclid(2))]
    }
}

fn refine(states: &HashMap<State, u128>) -> HashMap<State, u128> {
    let mut result: HashMap<State, u128> = HashMap::new();
    for (&(d, c), &mass) in states {
        for child in children(d, c) {
            let entry = result.entry(child).or_insert(0);
            *entry = entry.checked_add(mass).expect("no overflow");
        }
    }
    result
}

fn to_u128(x: i128) -> u128 {
    u128::try_from(x).expect("not negative")
}

#[derive(Serialize)]
struct DirectRow {
    initial_distance: i128,
    maximum_direct_depth: i128,
}

fn direct_law_checks(counts: &mut Counter) -> Vec<DirectRow> {
    let mut rows = Vec::new();
    for distance in 1..=16i128 {
        let mut states: HashMap<State, u128> = HashMap::from([((0, distance), 1)]);
        for t in 0..13u32 {
            let mut actual: HashMap<State, u128> = HashMap::new();
            for r in 0..(1i128 << t) {
                let (x, a) = direct(i128::from(t), r);
                let (y, b) = direct(i128::from(t), r + distance);
                *actual.entry(state_from_endpoints(x, a, y, b)).or_insert(0) += 1;
                counts.add("actual_pair_residue_paths", 1);
            }
            assert!(actual == states, "{distance} {t}");
            counts.add("complete_direct_state_laws", 1);
            states = refine(&states);
        }
        rows.push(DirectRow { initial_distance: distance, maximum_direct_depth: 12 });
    }
    println!("Exact state laws match actual residue orbits.");
    rows
}

#[derive(Serialize)]
struct MomentRow {
    depth: u32,
    state_count: usize,
    raw_gap_mass: u128,
    restart_mass: u128,
    balanced_mass: u128,
    denominator: u128,
    mean_gap: [u128; 2],
}

fn raw_moments(counts: &mut Counter) -> Vec<MomentRow> {
    let mut states: HashMap<State, u128> = HashMap::from([((0, 1), 1)]);
    let mut rows = Vec::new();
    for t in 0..25u32 {
        let denominator = 1u128 << t;
        let mass: u128 = states.iter().map(|(&(d, _), &m)| to_u128(d) * m).sum();
        let starts: u128 = states.iter().filter(|&(&(d, c), _)| d == 0 && c.rem_euclid(2) == 1).map(|(_, &m)| m).sum();
        let fused = states.get(&(0, 0)).copied().unwrap_or(0);
        let g = gcd(mass, denominator);
        rows.push(MomentRow {
            depth: t,
            state_count: states.len(),
            raw_gap_mass: mass,
            restart_mass: starts,
            balanced_mass: fused,
            denominator,
            mean_gap: [mass / g, denominator / g],
        });
        let next = refine(&states);
        assert!(next.values().sum::<u128>() == 2 * denominator);
        assert!(next.iter().map(|(&(d, _), &m)| to_u128(d) * m).sum::<u128>() == 2 * mass + 2 * starts);
        assert!(next.get(&(0, 0)).copied().unwrap_or(0) >= 2 * fused);
        counts.add("exact_full_gap_mass_recurrences", 1);
        counts.add("state_nodes_refined", u64::try_from(states.len()).expect("fits in 64 bits"));
        states = next;
    }
    println!("Exact full-gap restart accounting passed through depth 24.");
    rows
}

#[derive(Serialize)]
struct GapRow {
    gap: i128,
    coefficient_valuation: u32,
    written_expected_wait_bound: i128,
}

#[derive(Serialize)]
struct Holding {
    gaps: Vec<GapRow>,
    offsets: [i128; 11],
    maximum_holding_prefix: u32,
}

fn holding_checks(counts: &mut Counter) -> Holding {
    let offsets: [i128; 11] = [-129, -64, -3, -2, -1, 0, 1, 2, 3, 64, 129];
    let mut rows = Vec::new();
    for d in 1..=12i128 {
        let coefficient = pow3(d) - 1;
        let valuation = coefficient.trailing_zeros();
        assert!(0 < coefficient && coefficient < (1i128 << (2 * d)) && i128::from(valuation) <= 2 * d - 1);
        for &c in &offsets {
            // The sum of same/modulus over h, in units of 1/1024.
            let mut partial = 0u128;
            for h in 1..=10u32 {
                let (modulus, mut same) = (1i128 << h, 0i128);
                for r in 0..modulus {
                    let (mut x, mut y) = (r + 256 * modulus, add(mul(pow3(d), r + 256 * modulus), c));
                    let congruent = sub(y, x).rem_euclid(modulus) == 0;
                    let mut parity_match = true;
                    for _ in 0..h {
                        if (x & 1) != (y & 1) {
                            parity_match = false;
                            break;
                        }
                        (x, y) = (step(x), step(y));
                    }
                    assert!(parity_match == congruent);
                    same += i128::from(parity_match);
                    counts.add("holding_prefix_congruence_cases", 1);
                }
                let divisor = i128::try_from(gcd(to_u128(coefficient), to_u128(modulus))).expect("fits");
                assert!(same == if c.rem_euclid(divisor) == 0 { divisor } else { 0 });
                // same/modulus <= min(1, 2^valuation/modulus)
                assert!(same <= modulus.min(1i128 << valuation));
                partial += to_u128(same) * to_u128(1024 / modulus);
                counts.add("exact_holding_period_counts", 1);
            }
            assert!(partial <= (u128::from(valuation) + 1) * 1024);
        }
        rows.push(GapRow { gap: d, coefficient_valuation: valuation, written_expected_wait_bound: 2 * d + 1 });
    }
    println!("Exact holding-prefix congruence checks passed.");
    Holding { gaps: rows, offsets, maximum_holding_prefix: 10 }
}

#[derive(Serialize)]
struct Witness {
    initial_distance: i128,
    source_residue: i128,
    depth: i128,
    return_cycles: i128,
    common_endpoint: i128,
    common_odd_count: i128,
}

#[derive(Serialize)]
struct Descent {
    maximum_distance: i128,
    largest_clock: i128,
    largest_return_count: i128,
    selected_witnesses: Vec<Witness>,
}

/// The orbit pair under construction in `descent_paths`.
struct Pair {
    r: i128,
    t: i128,
    x: i128,
    y: i128,
    a: i128,
    b: i128,
}

impl Pair {
    fn expose(&mut self, desired: i128, counts: &mut Counter) {
        let bit = desired ^ (self.x & 1);
        self.r = add(self.r, mul(bit, 1i128 << self.t));
        self.x = add(self.x, mul(bit, pow3(self.a)));
        self.y = add(self.y, mul(bit, pow3(self.b)));
        assert!((self.x & 1) == desired);
        self.a += self.x & 1;
        self.b += self.y & 1;
        self.x = step(self.x);
        self.y = step(self.y);
        self.t += 1;
        counts.add("prescribed_actual_bits", 1);
    }
}

fn bit_length(x: i128) -> i128 {
    i128::from(128 - x.leading_zeros())
}

fn descent_paths(counts: &mut Counter) -> Descent {
    let (mut selected, mut largest_clock, mut largest_returns) = (Vec::new(), 0i128, 0i128);
    for initial in 1..=8192i128 {
        let mut p = Pair { r: 0, t: 0, x: 0, y: initial, a: 0, b: 0 };
        let mut returns = 0i128;
        while p.y != p.x {
            assert!(p.a == p.b && p.y > p.x);
            let (distance, beginning) = (p.y - p.x, p.t);
            p.expose(0, counts);
            if distance % 2 != 0 {
                let mut c = (3 * distance + 1) / 2;
                assert!(p.b == p.a + 1 && p.y == add(mul(3, p.x), c));
                while c % 2 == 0 {
                    p.expose(0, counts);
                    c /= 2;
                    assert!(p.b == p.a + 1 && p.y == add(mul(3, p.x), c));
                }
                p.expose(1, counts);
                assert!(p.a == p.b && p.y - p.x == (c - 1) / 2);
            }
            assert!(p.a == p.b && 0 <= p.y - p.x && p.y - p.x < distance && 4 * (p.y - p.x) <= 3 * distance);
            assert!(p.t - beginning <= bit_length(3 * distance + 1) + 2);
            returns += 1;
            counts.add("strict_return_descent_cycles", 1);
        }
        assert!(0 < p.r && p.r < (1i128 << p.t));
        let endpoint = (p.x, p.a);
        assert!(direct(p.t, p.r) == endpoint && direct(p.t, add(p.r, initial)) == endpoint);
        largest_clock = largest_clock.max(p.t);
        largest_returns = largest_returns.max(returns);
        counts.add("actual_balanced_fusion_witnesses", 1);
        if [1, 2, 3, 5, 16, 127, 1024, 8192].contains(&initial) {
            selected.push(Witness {
                initial_distance: initial,
                source_residue: p.r,
                depth: p.t,
                return_cycles: returns,
                common_endpoint: p.x,
                common_odd_count: p.a,
            });
        }
    }
    println!("Prescribed paths verified against actual orbits for all distances <=8192.");
    Descent { maximum_distance: 8192, largest_clock, largest_return_count: largest_returns, selected_witnesses: selected }
}

#[derive(Serialize)]
struct Constants {
    alpha: [u32; 2],
    beta: [u32; 2],
    gamma_upper: [u32; 2],
    fixed_time_half_moment_upper: u32,
    stopped_beta_moment_upper: u32,
    return_drift_additive_upper: u32,
    small_set_cutoff: &'static str,
    return_attempt_length: u32,
    success_probability_lower: &'static str,
    expected_return_count_upper: &'static str,
    scope: &'static str,
}

fn constant_checks() -> Constants {
    let big = |x: u64, e: u32| BigUint::from(x).pow(e);
    assert!(3 * 256u64.pow(2) < 449u64.pow(2));
    assert!(big(256, 16) < 2u32 * big(246, 16) && 3u32 * big(256, 16) < 2u32 * big(263, 16));
    assert!(big(51, 20) < 2u32 * big(50, 20) && 246 + 263 == 509 && 509 < 512);
    assert!(3 * 1093120u64 == 512 * 6405);
    // 1093120 + 6404*512/3 < 2186070
    assert!(3 * 1093120u64 + 6404 * 512 < 3 * 2186070);
    assert!(big(1093120, 16) < BigUint::from(2u32).pow(336));
    assert!(3u32.pow(4) < 2u32.pow(7) && 4 * 336 == 1344);
    assert!(1344 * 338 == 454272 && 1344 + 2186070 == 2187414);
    Constants {
        alpha: [1, 2],
        beta: [1, 16],
        gamma_upper: [509, 512],
        fixed_time_half_moment_upper: 16,
        stopped_beta_moment_upper: 3202,
        return_drift_additive_upper: 6404,
        small_set_cutoff: "1093120^16",
        return_attempt_length: 1344,
        success_probability_lower: "2^(-454272)",
        expected_return_count_upper: "2187414 * 2^454272",
        scope: "Integer constants checked; their real and stochastic applications are written.",
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: f64,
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
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("CountReturnControl.{t}")).collect();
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
            elapsed_seconds: elapsed,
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
struct Replay {
    direct_state_laws: Vec<DirectRow>,
    full_gap_moments: Vec<MomentRow>,
    holding_checks: Holding,
    descent_paths: Descent,
    constants: Constants,
    counts: Counter,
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
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 7],
    finite_scope: Counter,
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
    let out = root.join("results/count-return-control");
    fs::create_dir_all(&out).unwrap();
    let mut validated = Vec::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        validated.push((prior.to_string(), hashes.len()));
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-count-return-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counter::new();
    let direct_state_laws = direct_law_checks(&mut counts);
    let full_gap_moments = raw_moments(&mut counts);
    let holding = holding_checks(&mut counts);
    let descent = descent_paths(&mut counts);
    let replay = Replay {
        direct_state_laws,
        full_gap_moments,
        holding_checks: holding,
        descent_paths: descent,
        constants: constant_checks(),
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend([SELF_PATH, "docs/COUNT-RETURN-CONTROL.md", "docs/COALESCENCE-ENERGY-CAPS.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/count-return-control/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(validated),
        kernel_scope: [
            "Two-child absolute-gap restart identity and exact all-depth full-period mass recurrence.",
            "Positive coefficient 3^d-1 is below 2^(2d), supporting the written holding bound.",
            "Prescribed even departure, holding, and return transitions and strict separation descent.",
            "Integer comparisons for the fractional-moment and finite-set return constants.",
        ],
        written_scope: [
            "Conditioned Haar endpoint law, parity-prefix congruence, and uniform expected holding bound.",
            "First positive count-return tail <=16*H^(-1/5), uniformly in starting separation.",
            "Stopped 1/16 correction moment <=3202 and return drift <=509/512*D^(1/16)+6404.",
            "Finite-set return and prescribed-path argument gives expected count-return cycles <=C_star.",
            "Full-period unstopped absolute count gap has mean <=C_star, with C_star=2187414*2^454272.",
            "Balanced noncoalescence <=21*C_star*H^(-1/5), without importing an external coalescence theorem.",
            "Actual energy E_s <=(105/4)*C_star*ceil(121*s/50)^(4/5)+23/4, hence E_s=o(s).",
        ],
        finite_scope: counts,
        external_scope: "No new external theorem, package, or coalescence replay used.",
        not_proved: [
            "A complete Lean formalization of the probability and real-analysis arguments.",
            "A bounded late-offset energy subsequence or a uniform whole-annulus reversal charge.",
            "Exclusion of escape, additional positive cycles, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: count-return arithmetic and finite replay; probability theorem is written; Collatz remains open.");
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
    fn children_split_mass_and_floor_like_python() {
        assert_eq!(children(0, 1), [(1, 2), (1, -1)]);
        assert_eq!(children(0, 0), [(0, 0), (0, 0)]);
        assert_eq!(children(2, -3), [(3, -4), (1, -3)]);
        assert_eq!(state_from_endpoints(1, 0, 4, 1), (1, 1));
    }
}
