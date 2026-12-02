//! Checks the coalescence energy caps, the sharper linear bound, and the gap/fusion mismatch:
//! a direct census of adjacent sources through depth 20, a lifted first-return family, exact
//! rational refinement cells, finite cutoff and walk-tail identities, and the fresh Lean builds
//! behind the kernel statements. Finite counts, kernel arithmetic and written energy estimates
//! have different scopes; this does not certify bounded limiting energy. It reproduces the output
//! of the Python script `verify_coalescence_energy_caps.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::One;
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-coalescence-energy-caps.rs";
const SOURCE: &str = "lean/CoalescenceEnergyCaps.lean";
const SOURCES: [&str; 4] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean", "lean/EscapeWeightRefinements.lean", SOURCE];
const THEOREMS: [&str; 17] = [
    "balanced_add", "balanced_later", "refinement_data_equal",
    "refinement_cross_equal", "even_period", "even_block_count",
    "shell_count", "cutoff_close", "cutoff_decomposition", "cutoff_block",
    "cutoff_remainders", "tail_cutoff", "six_first_return",
    "lifted_first_return", "stopped_but_unmerged", "cycle_pair",
    "six_never_balanced",
];
const PRIOR: [&str; 2] = [
    "results/coalescence-tail/verification.json",
    "results/escape-weight-refinements/verification.json",
];

/// An integer written as a JSON number of any size.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = self.0.to_string().parse().expect("integer literal");
        number.serialize(serializer)
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

/// `[numerator, denominator]`, like `ratio(x)`.
fn ratio(x: &Fraction) -> [Big; 2] {
    [Big(x.numerator().clone()), Big(x.denominator().clone())]
}

fn frac(n: i64, d: i64) -> Fraction {
    Fraction::new(n, d)
}

fn pow2(e: u64) -> BigInt {
    BigInt::one() << usize::try_from(e).expect("fits in usize")
}

fn comb(n: u64, k: u64) -> BigInt {
    (0..k).fold(BigInt::one(), |c, i| c * BigInt::from(n - i) / BigInt::from(i + 1))
}

fn shortcut(n: u128) -> u128 {
    if n & 1 == 1 {
        n.checked_mul(3).and_then(|t| t.checked_add(1)).expect("no overflow") / 2
    } else {
        n / 2
    }
}

/// The endpoint and the number of odd steps after `t` shortcut steps from `n`.
fn direct(t: u64, mut n: u128) -> (u128, u64) {
    let mut a = 0;
    for _ in 0..t {
        a += u64::try_from(n & 1).expect("one bit");
        n = shortcut(n);
    }
    (n, a)
}

#[derive(Serialize)]
struct CensusRow {
    depth: u64,
    balanced_by_parity: [u64; 2],
    even_pair_energy_cap: [Big; 2],
}

/// Directly evolve every source 0..2^depth, without lifting residue data.
fn census(root: &Path, counts: &mut Counter) -> (Vec<CensusRow>, Vec<Fraction>) {
    let depth = 20u64;
    let limit = 1usize << depth;
    let mut endpoints: Vec<u64> = (0..=u64::try_from(limit).expect("fits")).collect();
    let mut odds = vec![0u8; limit + 1];
    let old: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join("results/coalescence-tail/replay.json")).unwrap()).unwrap();
    let old = old["rows"].as_array().unwrap();
    let mut rows = Vec::new();
    let mut caps = Vec::new();
    for t in 1..=depth {
        for n in 0..=limit {
            let x = endpoints[n];
            let bit = x & 1;
            let y = if bit == 1 { x.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { x / 2 };
            endpoints[n] = y;
            odds[n] += u8::try_from(bit).expect("one bit");
        }
        counts.add("direct_shortcut_updates", u64::try_from(limit + 1).expect("fits"));
        let mut balanced = [0u64; 2];
        for n in 0..(1usize << t) {
            if endpoints[n] == endpoints[n + 1] && odds[n] == odds[n + 1] {
                balanced[n & 1] += 1;
            }
        }
        counts.add("direct_adjacent_residue_comparisons", 1 << t);
        let expected: Vec<u64> = old[usize::try_from(t - 1).expect("fits")]["balanced_coalescence_by_initial_parity"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u64().unwrap())
            .collect();
        assert!(balanced.to_vec() == expected);
        let cap = Fraction::new(pow2(t - 1) - BigInt::from(balanced[0]), pow2(t));
        let t_i = i64::try_from(t).expect("fits");
        assert!(frac(1, 2 * t_i) <= cap && cap <= frac(1, 2));
        assert!(Fraction::new(comb(t - 1, (t - 1) / 2), pow2(t)) <= cap);
        rows.push(CensusRow { depth: t, balanced_by_parity: balanced, even_pair_energy_cap: ratio(&cap) });
        caps.push(cap);
        println!("Independent direct coalescence census passed: {t}");
    }
    (rows, caps)
}

fn step_big(x: &BigUint) -> BigUint {
    if x.bit(0) { (x * 3u32 + 1u32) >> 1usize } else { x >> 1usize }
}

fn family_checks(counts: &mut Counter) {
    let mut cases: Vec<BigUint> = (0u32..4096).map(BigUint::from).collect();
    for b in [32usize, 64, 128, 256, 512, 1024, 2048] {
        cases.push((BigUint::one() << b) + 17u32);
    }
    for q in &cases {
        let n = q * 2048u32 + 6u32;
        let (mut x, mut y, mut a, mut b) = (n.clone(), n + 1u32, 0u32, 0u32);
        for t in 1..12 {
            a += u32::from(x.bit(0));
            b += u32::from(y.bit(0));
            x = step_big(&x);
            y = step_big(&y);
            if t < 11 {
                assert!(a != b);
            }
        }
        assert!(x == q * 243u32 + 2u32 && y == q * 243u32 + 1u32 && a == 5 && b == 5);
        counts.add("independent_lifted_first_returns", 1);
    }
    let (mut x, mut y, mut a, mut b) = (6u128, 7u128, 0u64, 0u64);
    for _ in 0..4096 {
        assert!(!(x == y && a == b));
        a += u64::try_from(x & 1).expect("one bit");
        b += u64::try_from(y & 1).expect("one bit");
        x = shortcut(x);
        y = shortcut(y);
        counts.add("base_pair_nonfusion_times", 1);
    }
}

#[derive(Serialize)]
struct EnergyRow {
    level: u64,
    offset: u64,
    cells: u64,
    zero_cells_certified_by_early_balance: u64,
    energy_cap: [Big; 2],
}

#[derive(Serialize)]
struct Energy {
    offsets: [u64; 6],
    max_level: u64,
    rows: Vec<EnergyRow>,
}

fn energy_checks(counts: &mut Counter, caps: &[Fraction]) -> Energy {
    let offsets = [0u64, 7, 16, 32, 64, 128];
    let mut rows = Vec::new();
    for k in 0..12u64 {
        let level = 1u64 << k;
        let defect: Vec<bool> =
            (level..2 * level).map(|n| direct(k + 1, u128::from(2 * n)) != direct(k + 1, u128::from(2 * n + 1))).collect();
        let total = defect.iter().filter(|d| **d).count();
        assert!(Fraction::new(BigInt::from(total), BigInt::from(2 * level)) == caps[usize::try_from(k).expect("fits")]);
        for s in offsets {
            let mut balanced_cells = 0u64;
            for (i, n) in (level..2 * level).enumerate() {
                let (x, a) = direct(s + k, u128::from(n));
                let (y, b) = direct(s + k + 1, u128::from(2 * n + 1));
                let power3 = |e: u64| BigInt::from(3).pow(u32::try_from(e).expect("fits"));
                let p = Fraction::new(power3(a), pow2(s) * BigInt::from(x));
                let o = Fraction::new(power3(b), pow2(s) * BigInt::from(y));
                assert!(p.is_positive() && p <= Fraction::one() && o.is_positive() && o <= Fraction::one());
                let diff = &o - &p;
                assert!(&diff * &diff <= Fraction::from(i64::from(defect[i])));
                if !defect[i] {
                    assert!((x, a) == (y, b));
                    balanced_cells += 1;
                }
                counts.add("independent_rational_refinement_cells", 1);
            }
            rows.push(EnergyRow {
                level: k,
                offset: s,
                cells: level,
                zero_cells_certified_by_early_balance: balanced_cells,
                energy_cap: ratio(&caps[usize::try_from(k).expect("fits")]),
            });
        }
        println!("Rational refinement cap checks passed at level: {k}");
    }
    Energy { offsets, max_level: 11, rows }
}

#[derive(Serialize)]
struct LowerRow {
    offset: u64,
    certificate_lower_bound: [Big; 2],
}

#[derive(Serialize)]
struct Bounds {
    head_sum: [Big; 2],
    cap_at_depth_20: [Big; 2],
    tail_constant: [Big; 2],
    linear_coefficient: [Big; 2],
    unrounded_additive_constant: [Big; 2],
    rounded_additive_constant: u64,
    certificate_lower_bound_examples: Vec<LowerRow>,
    scope: &'static str,
}

fn bound_checks(counts: &mut Counter, caps: &[Fraction]) -> Bounds {
    let head: Fraction = caps[..19].iter().sum();
    let q = caps[19].clone();
    let tail = frac(1, 2) * frac(1, 4).pow(19) + frac(21, 4) * frac(2, 3).pow(19);
    assert!(head == frac(699653, 131072) && q == frac(234723, 1048576));
    let slope = frac(121, 50) * &q;
    assert!(slope == frac(28401483, 52428800));
    let total = &head + &q + &tail;
    assert!(total < frac(6, 1));
    for s in 0..1024u64 {
        let j = (121 * s + 49) / 50;
        assert!(121 * s <= 50 * j && 50 * j < 121 * s + 50);
        assert!(BigUint::one() << usize::try_from(3 * s + j).expect("fits")
            <= BigUint::from(3u32).pow(u32::try_from(s + j).expect("fits")));
        assert!(j == 121 * (s / 50) + (121 * (s % 50) + 49) / 50);
        counts.add("finite_cutoff_inequalities", 1);
    }
    let mut lower_rows = Vec::new();
    for s in 0..257u64 {
        let mut lower = Fraction::zero();
        for k in 0..=2 * s {
            lower += Fraction::new(comb(k, k / 2), pow2(k + 1));
        }
        let closed = Fraction::new(BigInt::from(2 * s + 1) * comb(2 * s, s), pow2(2 * s)) - frac(1, 2);
        assert!(lower == closed);
        counts.add("finite_walk_tail_sum_identities", 1);
        if [0, 1, 4, 16, 64, 128, 256].contains(&s) {
            lower_rows.push(LowerRow { offset: s, certificate_lower_bound: ratio(&lower) });
        }
    }
    Bounds {
        head_sum: ratio(&head),
        cap_at_depth_20: ratio(&q),
        tail_constant: ratio(&tail),
        linear_coefficient: ratio(&slope),
        unrounded_additive_constant: ratio(&total),
        rounded_additive_constant: 6,
        certificate_lower_bound_examples: lower_rows,
        scope: "Lower bounds concern the cap-plus-tail certificate, never the actual energy.",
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
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("CoalescenceEnergyCaps.{t}")).collect();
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
        println!("Lean passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Replay {
    coalescence_rows: Vec<CensusRow>,
    energy_caps: Energy,
    bounds: Bounds,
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
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 5],
    written_scope: [&'static str; 5],
    finite_scope: Counter,
    external_scope: &'static str,
    not_proved: [&'static str; 2],
    sha256: OrderedMap<String>,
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
    let out = root.join("results/coalescence-energy-caps");
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for prior in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root.join(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root.join(path)) == expected.as_str().unwrap(), "{prior} {path}");
        }
        validated.insert(prior, hashes.len());
    }
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-energy-caps-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let mut counts = Counter::new();
    let (rows, caps) = census(&root, &mut counts);
    family_checks(&mut counts);
    let energy_caps = energy_checks(&mut counts, &caps);
    let bounds = bound_checks(&mut counts, &caps);
    let replay = Replay { coalescence_rows: rows, energy_caps, bounds, counts: counts.clone() };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend(
        [SELF_PATH, "docs/COALESCENCE-ENERGY-CAPS.md", "docs/ESCAPE-WEIGHT-REFINEMENTS.md", "docs/COALESCENCE-TAIL.md"]
            .map(String::from),
    );
    files.extend(PRIOR.map(String::from));
    files.push("results/coalescence-tail/replay.json".to_string());
    files.push("results/coalescence-energy-caps/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root.join(f)));
    }
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        kernel_scope: [
            "Balanced coalescence persists and annihilates the later refinement cross product.",
            "Exact periodic even-pair counts on dyadic source annuli at every eligible depth.",
            "All-offset integer cutoff inequality for ceil(121*s/50).",
            "An even-input residue class reaches equal odd counts without merging at time eleven.",
            "The base pair 6,7 is never balanced, although both starts reach the known cycle.",
        ],
        written_scope: [
            "Each level energy is at most half its full-period even-pair noncoalescence fraction.",
            "Direct finite counts and the prior written tail give E_s <= (28401483/52428800)*s+6.",
            "The cap-plus-tail upper-bound certificate must diverge, at least harmonically by the kernel tail and at square-root order by the written walk comparison.",
            "These certificate lower bounds are not lower bounds on the actual energies.",
            "The exact signed drift identity exists as an ordinary partial-sum limit, without a claim of absolute convergence.",
        ],
        finite_scope: counts,
        external_scope: "No new external result adopted; no coalescence-density-one premise or passage premise used.",
        not_proved: [
            "A bounded subsequence of E_s, or a bounded sequence of its Cesaro means.",
            "No divergent orbit, exclusion of other positive cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: coalescence energy caps; Collatz remains unresolved.");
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
    fn central_binomials_and_direct_steps() {
        assert_eq!(comb(10, 5), BigInt::from(252));
        assert_eq!(direct(3, 7), (26, 3));
    }
}
