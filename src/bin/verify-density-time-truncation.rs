//! Exact finite ordinary-Collatz fibres and time-truncation examples, with the Lean builds of the
//! files behind them. It reproduces the output of the Python script
//! `verify_density_time_truncation.py`.
//!
//! It counts the inverse fibres of residues by one-step inversion and by a recursion, checks the
//! periodic lifts and a complete forward enumeration, the all-depth composition bound, and the
//! finite truncation defects of complete trajectories up to 4096, then re-hashes the files named
//! by two earlier records. The density spectrum and the limiting defects are written mathematics,
//! not consequences of these finite samples. No divergent Collatz orbit is claimed.

use num_bigint::BigUint;
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-density-time-truncation.rs";
const OUT_DIR: &str = "results/density-time-truncation";
const SOURCE: &str = "lean/DensityTimeTruncation.lean";
const THEOREMS: [&str; 17] = [
    "two_step_predecessor_iff", "mem_parentsTwo", "parentsTwo_length",
    "mem_fibre", "fibre_length", "count_binary_bound", "count_shift",
    "count_residue", "twelve_step_residue_bound", "twelve_step_bound",
    "twelve_step_witness", "twelve_step_witness_nodup",
    "count_composition_bound", "repeated_block_bound", "all_depth_bound",
    "nodup_length_le_of_subset", "distinct_fibre_bound",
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
    fn add(&mut self, key: &str, n: u64) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 += n,
            None => self.0.push((key.to_owned(), n)),
        }
    }
}

/// An integer written as a JSON number of any size.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = self.0.to_string().parse().expect("integer literal");
        number.serialize(serializer)
    }
}

fn ordinary(n: u128) -> u128 {
    if n % 2 == 1 { n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") } else { n / 2 }
}

fn one_step_parents(a: u128) -> Vec<u128> {
    let mut parents = vec![a.checked_mul(2).expect("no overflow")];
    if a % 6 == 4 {
        parents.push((a - 1) / 3);
    }
    parents
}

fn inverse_set(a: u128, steps: u32) -> HashSet<u128> {
    let mut level = HashSet::from([a]);
    for _ in 0..steps {
        let new: Vec<u128> = level.iter().flat_map(|&b| one_step_parents(b)).collect();
        let set: HashSet<u128> = new.iter().copied().collect();
        assert!(new.len() == set.len());
        assert!(new.iter().all(|&n| level.contains(&ordinary(n))));
        level = set;
    }
    level
}

fn count(memo: &mut HashMap<(u32, u128), u64>, k: u32, a: u128) -> u64 {
    if k == 0 {
        return 1;
    }
    if let Some(&v) = memo.get(&(k, a)) {
        return v;
    }
    let extra = if a % 3 == 2 {
        count(memo, k - 1, (2 * a - 1) / 3)
    } else if a % 6 == 4 {
        count(memo, k - 1, 2 * ((a - 1) / 3))
    } else {
        0
    };
    let v = count(memo, k - 1, a.checked_mul(4).expect("no overflow")) + extra;
    memo.insert((k, a), v);
    v
}

fn complete_path(n: u64) -> Vec<u64> {
    let (mut path, mut positions, mut x) = (Vec::new(), HashMap::new(), n);
    while !positions.contains_key(&x) {
        positions.insert(x, path.len());
        path.push(x);
        x = u64::try_from(ordinary(u128::from(x))).expect("fits");
        assert!(path.len() < 100_000, "unresolved trajectory {n}");
    }
    let cycle: BTreeSet<u64> = path[positions[&x]..].iter().copied().collect();
    assert!(cycle == BTreeSet::from([1, 2, 4]), "{n} {x}");
    path
}

fn integer_hit_bound(t: u64) -> BigUint {
    (0..=t)
        .map(|j| (BigUint::from(1_u8) << (((j % 12) + 1) / 2)) * BigUint::from(38_u8).pow(u32::try_from(j / 12).unwrap()))
        .sum()
}

#[derive(Serialize)]
struct ResidueRow {
    ordinary_steps: u32,
    target_period: u128,
    maximum_fibre_size: usize,
    least_residue_witness: usize,
    counts_sha256: String,
}

#[derive(Serialize)]
struct LiftRow {
    ordinary_steps: u32,
    residues_checked: usize,
    quotients: [u128; 3],
}

#[derive(Serialize)]
struct ForwardRow {
    ordinary_steps: u32,
    targets: [u64; 2],
    complete_source_interval: [u64; 2],
}

#[derive(Serialize)]
struct BoundRow {
    ordinary_steps: u32,
    certified_bound: u64,
}

#[derive(Serialize)]
struct AllDepth {
    targets: [u64; 5],
    bounds: Vec<BoundRow>,
}

#[derive(Serialize)]
struct ClockRow {
    source_cutoff: u64,
    ordinary_clock: u64,
    defect_numerator: u64,
    defect_denominator: u64,
    least_maximizing_target: u64,
    largest_finite_hit_count: u64,
    integer_union_fibre_bound: Big,
    complete_orbit_cover_time: u64,
}

#[derive(Serialize)]
struct Replay {
    scope: &'static str,
    counts: Ordered<u64>,
    residue_maxima: Vec<ResidueRow>,
    twelve_step_distinct_witness_sources: Vec<u128>,
    lift_checks: Vec<LiftRow>,
    complete_forward_enumeration: Vec<ForwardRow>,
    all_depth_checks: AllDepth,
    finite_clock_defects: Vec<ClockRow>,
    clock_target_scope: &'static str,
}

fn finite_checks() -> Replay {
    let mut totals = Ordered::default();
    let (mut residue_rows, mut lift_rows, mut forward_rows) = (Vec::new(), Vec::new(), Vec::new());
    let mut memo = HashMap::new();
    let quotients: [u128; 3] = [1, 17, (1 << 65) + 17];
    for k in 1_u32..7 {
        let period: u128 = 2 * 3_u128.pow(k);
        let mut values: Vec<usize> = Vec::new();
        for a in 0..period {
            let exact = inverse_set(a, 2 * k);
            assert!(u64::try_from(exact.len()).unwrap() == count(&mut memo, k, a), "{k} {a}");
            assert!(exact.iter().all(|&n| n <= (1_u128 << (2 * k)) * a));
            values.push(exact.len());
            totals.add("residue_fibres_checked_by_one_step_inversion", 1);
            totals.add("inverse_sources_checked", u64::try_from(exact.len()).unwrap());
        }
        let maximum = *values.iter().max().unwrap();
        let witness = values.iter().position(|&v| v == maximum).unwrap();
        let listed: Vec<String> = values.iter().map(usize::to_string).collect();
        residue_rows.push(ResidueRow {
            ordinary_steps: 2 * k,
            target_period: period,
            maximum_fibre_size: maximum,
            least_residue_witness: witness,
            counts_sha256: hex(&Sha256::digest(format!("[{}]", listed.join(", ")))),
        });
        let step = usize::try_from(period / 32).unwrap().max(1);
        let mut selected: BTreeSet<usize> = (0..usize::try_from(period).unwrap()).step_by(step).collect();
        selected.insert(usize::try_from(period).unwrap() - 1);
        selected.insert(witness);
        for &a in &selected {
            for q in quotients {
                let lifted = u128::try_from(a).unwrap() + period * q;
                let actual = inverse_set(lifted, 2 * k);
                let c = u64::try_from(values[a]).unwrap();
                assert!(actual.len() == values[a] && c == count(&mut memo, k, lifted), "{k} {a} {q}");
                totals.add("lifted_residue_checks", 1);
            }
        }
        lift_rows.push(LiftRow { ordinary_steps: 2 * k, residues_checked: selected.len(), quotients });
        memo.clear();
    }
    assert!(residue_rows[5].maximum_fibre_size == 38);
    assert!(residue_rows[5].least_residue_witness == 364);
    let mut witness: Vec<u128> = inverse_set(364, 12).into_iter().collect();
    witness.sort();
    assert!(witness.len() == 38);

    // n <= 2^t a follows at every inverse ordinary step. Thus these
    // forward enumerations cover every possible source for a <= 64.
    for k in 0_u32..7 {
        let end: u64 = 64 * (1 << (2 * k));
        let mut found: Vec<HashSet<u128>> = vec![HashSet::new(); 65];
        for n in 0..=end {
            let mut x = u128::from(n);
            for _ in 0..2 * k {
                x = ordinary(x);
                totals.add("independent_forward_steps", 1);
            }
            if x <= 64 {
                found[usize::try_from(x).unwrap()].insert(u128::from(n));
            }
            totals.add("independent_forward_sources", 1);
        }
        for a in 0..65_usize {
            assert!(found[a] == inverse_set(u128::try_from(a).unwrap(), 2 * k), "{k} {a}");
            assert!(u64::try_from(found[a].len()).unwrap() == count(&mut memo, k, u128::try_from(a).unwrap()));
            totals.add("complete_forward_fibre_comparisons", 1);
        }
        forward_rows.push(ForwardRow { ordinary_steps: 2 * k, targets: [0, 64], complete_source_interval: [0, end] });
    }

    let mut repeated_rows = Vec::new();
    for k in 0_u32..19 {
        let bound = (1_u64 << (k % 6)) * 38_u64.pow(k / 6);
        for a in [1_u128, 5, 27, 40, 364] {
            let actual = inverse_set(a, 2 * k);
            let c = count(&mut memo, k, a);
            assert!(u64::try_from(actual.len()).unwrap() == c && c <= bound, "{k} {a}");
            totals.add("all_depth_composition_checks", 1);
        }
        repeated_rows.push(BoundRow { ordinary_steps: 2 * k, certified_bound: bound });
        memo.clear();
    }

    let cutoffs = [256_u64, 1024, 4096];
    let paths: Vec<Vec<u64>> = (0..=4096).map(|n| if n == 0 { Vec::new() } else { complete_path(n) }).collect();
    totals.add("complete_convergent_sources", 4096);
    totals.add("complete_path_distinct_vertices_with_multiplicity", paths.iter().map(|p| p.len() as u64).sum());
    let mut clock_rows = Vec::new();
    for x_max in cutoffs {
        let upto = 1..=usize::try_from(x_max).unwrap();
        let mut full: HashMap<u64, u64> = HashMap::new();
        for n in upto.clone() {
            for &v in &paths[n] {
                *full.entry(v).or_default() += 1;
            }
        }
        let final_time = u64::try_from(upto.clone().map(|n| paths[n].len() - 1).max().unwrap()).unwrap();
        let clocks: BTreeSet<u64> = [0, 4, 12, 24, 48, 96, 192, final_time].into();
        let mut previous = x_max + 1;
        for t in clocks {
            let mut partial: HashMap<u64, u64> = HashMap::new();
            for n in upto.clone() {
                let keep = (usize::try_from(t).unwrap() + 1).min(paths[n].len());
                for &v in &paths[n][..keep] {
                    *partial.entry(v).or_default() += 1;
                }
            }
            let differences: HashMap<u64, u64> =
                full.iter().map(|(&a, &f)| (a, f - partial.get(&a).copied().unwrap_or(0))).collect();
            assert!(differences.values().all(|&v| v <= x_max));
            let defect = *differences.values().max().unwrap();
            assert!(defect <= previous);
            previous = defect;
            let largest_hit = *partial.values().max().unwrap();
            let bound = integer_hit_bound(t);
            assert!(BigUint::from(largest_hit) <= bound);
            assert!(bound < BigUint::from(195_u8) * BigUint::from(38_u8).pow(u32::try_from(t / 12).unwrap()));
            assert!(defect >= full[&1] - partial.get(&1).copied().unwrap_or(0));
            if t >= final_time {
                assert!(defect == 0 && partial == full);
            }
            let target = *full.keys().filter(|a| differences[a] == defect).min().unwrap();
            totals.add("finite_population_target_comparisons", u64::try_from(full.len()).unwrap());
            clock_rows.push(ClockRow {
                source_cutoff: x_max,
                ordinary_clock: t,
                defect_numerator: defect,
                defect_denominator: x_max,
                least_maximizing_target: target,
                largest_finite_hit_count: largest_hit,
                integer_union_fibre_bound: Big(bound),
                complete_orbit_cover_time: final_time,
            });
        }
        assert!(previous == 0);
    }
    Replay {
        scope: "Exact finite arithmetic for ordinary Collatz; no asymptotic or infinite-orbit classification.",
        counts: totals,
        residue_maxima: residue_rows,
        twelve_step_distinct_witness_sources: witness,
        lift_checks: lift_rows,
        complete_forward_enumeration: forward_rows,
        all_depth_checks: AllDepth { targets: [1, 5, 27, 40, 364], bounds: repeated_rows },
        finite_clock_defects: clock_rows,
        clock_target_scope: "All targets reached by each complete sample; all other full and truncated counts are zero.",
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

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Value,
    returncode: u32,
    reused_verified_build: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
    native_computation_used: bool,
}

/// The matches of the regular expression
/// `^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)` with
/// `re.M`, as (name, axiom list) pairs, found left to right without overlap.
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let (mut blocks, mut i) = (Vec::new(), 0);
    while i <= text.len() {
        let at_line_start = i == 0 || text.as_bytes()[i - 1] == b'\n';
        if at_line_start && text[i..].starts_with('\'') {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(after) = rest.strip_prefix(" depends on axioms:") {
                    let after = after.trim_start();
                    if let Some(body) = after.strip_prefix('[') {
                        if let Some(k) = body.find(']') {
                            blocks.push((name.to_owned(), body[..k].to_owned()));
                            i = text.len() - (body.len() - k - 1);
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
        match text[i..].chars().next() {
            Some(c) => i += c.len_utf8(),
            None => break,
        }
    }
    blocks
}

/// A temporary directory removed when dropped, like `tempfile.TemporaryDirectory`.
struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            alphabet[usize::try_from((state >> 33) % 37).unwrap()] as char
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-density-time-truncation-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean(cache: Option<&Path>) -> (String, Vec<Build>, Option<String>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let (mut cached, mut cache_hash) = (HashMap::new(), None);
    if let Some(cache) = cache {
        let manifest = cache.join("build-manifest.json");
        let data: Value = serde_json::from_str(&fs::read_to_string(&manifest).unwrap()).unwrap();
        assert!(data["lean_version"] == version.as_str());
        for r in data["builds"].as_array().unwrap() {
            cached.insert(r["source"].as_str().unwrap().to_owned(), r.clone());
        }
        cache_hash = Some(digest(&manifest));
    }
    let mut builds = Vec::new();
    let directory = temp_dir();
    let build = &directory.0;
    for source in ["CollatzContradiction.lean", SOURCE] {
        let started = Instant::now();
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = build.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let reused = cache.is_some() && source == "CollatzContradiction.lean";
        let command;
        if let (true, Some(cache)) = (reused, cache) {
            let old = &cached[source];
            let (old_obj, old_log) = (cache.join(format!("{stem}.olean")), cache.join(format!("{stem}.log")));
            assert!(old["source_sha256"] == digest(&root(source)).as_str(), "{source} source_sha256");
            assert!(old["olean_sha256"] == digest(&old_obj).as_str(), "{source} olean_sha256");
            assert!(old["log_sha256"] == digest(&old_log).as_str(), "{source} log_sha256");
            assert!(old["returncode"] == 0);
            fs::copy(&old_obj, &obj).unwrap();
            fs::write(&log, fs::read_to_string(&old_log).unwrap()).unwrap();
            command = old.get("command").cloned().unwrap_or(Value::Null);
        } else {
            let args = ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()];
            // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
            let result = Command::new("sh")
                .args(["-c", "exec \"$@\" 2>&1", "sh"])
                .args(&args)
                .current_dir(ROOT)
                .env("LEAN_PATH", build)
                .env("LEAN_NUM_THREADS", "1")
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&result.stdout).replace("\r\n", "\n");
            fs::write(&log, &text).unwrap();
            assert!(result.status.success(), "{text}");
            command = Value::from(args.to_vec());
        }
        let output = fs::read_to_string(&log).unwrap();
        for s in ["error:", "warning:", "sorryAx", "ofReduceBool"] {
            assert!(!output.contains(s), "{s} in {source}");
        }
        if source == SOURCE {
            let blocks = axiom_blocks(&output);
            assert!(blocks.len() == THEOREMS.len());
            let names: BTreeSet<&str> = blocks.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("DensityTimeTruncation.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (name, axioms) in &blocks {
                assert!(
                    axioms.split(',').map(str::trim).filter(|s| !s.is_empty())
                        .all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s)),
                    "{name}"
                );
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            reused_verified_build: reused,
            elapsed_seconds: (started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
            native_computation_used: false,
        });
        println!("Lean passed: {source} {}", if reused { "(validated cache)" } else { "(fresh)" });
    }
    (version, builds, cache_hash)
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
struct Dependencies {
    density_limits: &'static str,
    positive_component_masses: &'static str,
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    map_scope: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems: usize,
    reused_build_manifest_sha256: Option<String>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 4],
    python_scope: Replay,
    dependencies: Dependencies,
    not_proved: [&'static str; 4],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_theorems: usize,
    finite_checks: Ordered<u64>,
    collatz_status: &'static str,
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let mut cache = None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.strip_prefix("--reuse-build-dir=") {
            Some(dir) => cache = Some(PathBuf::from(dir)),
            None if arg == "--reuse-build-dir" => cache = Some(PathBuf::from(args.next().expect("missing directory"))),
            None => panic!("unrecognised argument {arg}"),
        }
    }
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let prior = [
        "results/uniform-predecessor-approximation/verification.json",
        "results/density-to-pointwise/written-review.json",
    ];
    let mut prior_counts = Ordered::default();
    for record in prior {
        let data: Value = serde_json::from_str(&fs::read_to_string(root(record)).unwrap()).unwrap();
        let hashes = data["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{record} {path}");
        }
        prior_counts.0.push((record.to_owned(), hashes.len()));
    }
    let (version, builds, cache_hash) = build_lean(cache.as_deref());
    let replay = finite_checks();
    fs::write(root(OUT_DIR).join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = [
        SOURCE, "CollatzContradiction.lean", SELF_PATH,
        "docs/DENSITY-TIME-TRUNCATION.md", "docs/UNIFORM-PREDECESSOR-APPROXIMATION.md",
        "docs/DENSITY-TO-POINTWISE.md", "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md",
        "results/predecessor-density-review/verification.json",
    ]
    .map(str::to_owned)
    .to_vec();
    files.extend(prior.map(str::to_owned));
    files.push(format!("{OUT_DIR}/replay.json"));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let result = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        map_scope: "Ordinary positive-integer Collatz.",
        lean_version: version,
        builds,
        kernel_theorems: THEOREMS.len(),
        reused_build_manifest_sha256: cache_hash,
        prior_hashes_validated: prior_counts,
        kernel_scope: [
            "Exact two-step inverse branches and complete finite inverse lists.",
            "Inverse count periodicity modulo 2*3^k at time 2*k.",
            "At most 38 distinct twelve-step predecessors, attained at target 364.",
            "Composition and the all-depth even-time bound 2^(k mod 6)*38^(k/6).",
        ],
        written_scope: [
            "The bounded-hit estimate 195*38^(T/12) and necessary logarithmic clock.",
            "Positive accumulation values of r_a are precisely divergent component masses.",
            "Exact eventual finite-population truncation defect equals the largest divergent component fraction.",
            "The two iterated limits of the defect and the unresolved existence of a vanishing-defect clock.",
        ],
        python_scope: replay,
        dependencies: Dependencies {
            density_limits: "Written first-passage adaptation and its uniform-target and component-law consequences; not kernel checked.",
            positive_component_masses: "External predecessor theorem, independently replayed earlier; not rebuilt here.",
        },
        not_proved: [
            "A clock producing vanishing uniform time-truncation error.",
            "Global decay r_a -> 0 or exclusion of divergent positive orbits.",
            "Exclusion of nontrivial cycles or the full Collatz conjecture.",
            "Kernel verification of the density limits, accumulation spectrum, or limit exchanges.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(root(OUT_DIR).join("verification.json"), pretty(&result) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: result.status,
            kernel_theorems: THEOREMS.len(),
            finite_checks: result.python_scope.counts.clone(),
            collatz_status: "unresolved",
        })
    );
}
