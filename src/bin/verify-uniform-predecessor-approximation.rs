//! Exact replay of the passage comparison behind uniform predecessor approximation, with the
//! Lean builds of the files behind it. It reproduces the output of the Python script
//! `verify_uniform_predecessor_approximation.py`.
//!
//! It replays, on exact finite populations with complete trajectories, the first-entry marks,
//! the landing-subset and early-hit comparisons, the halving discrepancy and the mixture
//! comparison for every target, then re-hashes the files named by two earlier records. The
//! limits and the logarithmic rate remain written analysis; no finite check proves them.

use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-uniform-predecessor-approximation.rs";
const OUT_DIR: &str = "results/uniform-predecessor-approximation";
const DEPENDENCY: &str = "CollatzContradiction.lean";
const SOURCE: &str = "lean/PassageApproximation.lean";
const THEOREMS: [&str; 11] = [
    "first_entry_exists", "first_entry_unique", "mark_none_iff", "mark_some_iff",
    "reaches_trans", "first_entry_suffix", "never_after_reach", "landing_reaches_subset",
    "passage_comparison", "early_hit_same_mark", "odd_floor_comparison",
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
        if n == 0 {
            return;
        }
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 += n,
            None => self.0.push((key.to_owned(), n)),
        }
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

fn ordinary(n: u64) -> u64 {
    if n % 2 == 1 { 3 * n + 1 } else { n / 2 }
}

fn complete_path(n: u64) -> Vec<u64> {
    let (mut path, mut positions, mut x) = (Vec::new(), HashMap::new(), n);
    while !positions.contains_key(&x) {
        positions.insert(x, path.len());
        path.push(x);
        x = ordinary(x);
        assert!(path.len() < 100_000, "unresolved trajectory {n}");
    }
    let cycle: BTreeSet<u64> = path[positions[&x]..].iter().copied().collect();
    assert!(cycle == BTreeSet::from([1, 2, 4]), "{n} {x}");
    path
}

fn count_hash(counts: &HashMap<u64, u64>) -> String {
    let sorted: BTreeMap<_, _> = counts.iter().filter(|(_, c)| **c != 0).collect();
    let data: String = sorted.iter().map(|(a, c)| format!("{a}:{c}\n")).collect();
    hex(&Sha256::digest(data.as_bytes()))
}

fn bit_length(n: u64) -> u64 {
    u64::from(64 - n.leading_zeros())
}

#[derive(Clone, Serialize)]
struct Halving {
    cutoff: u64,
    maximum_count_difference: u64,
    uniform_integer_bound: u64,
}

#[derive(Clone, Serialize)]
struct Row {
    cutoff: u64,
    predicate: String,
    finite_mark_count: u64,
    nonentry_count: u64,
    maximum_atom_count: u64,
    maximum_target_count_error: u64,
    target_vector_sha256: String,
    mixture_vector_sha256: String,
}

#[derive(Clone, Serialize)]
struct Replay {
    scope: &'static str,
    source_cutoffs: Vec<u64>,
    complete_original_sources: u64,
    closed_orbit_universe_size: usize,
    maximum_observed_value: u64,
    target_scope: &'static str,
    counts: Ordered<u64>,
    initial_halving_checks: Vec<Halving>,
    histogram_comparisons: Vec<Row>,
}

fn finite_checks() -> Replay {
    let populations = [32_u64, 128, 512, 2048];
    let top = 2048;
    let mut paths: HashMap<u64, Vec<u64>> = (1..=top).map(|n| (n, complete_path(n))).collect();
    let universe: BTreeSet<u64> = paths.values().flatten().copied().collect();
    for &a in &universe {
        paths.entry(a).or_insert_with(|| complete_path(a));
    }
    assert!(universe.iter().all(|&a| universe.contains(&ordinary(a))));
    let orbits: HashMap<u64, HashSet<u64>> =
        paths.iter().map(|(&n, p)| (n, p.iter().copied().collect())).collect();
    // A predicate is an odd floor (`Ok(H)`) or a finite target set (`Err(values)`).
    let mut predicates: Vec<(String, Result<u64, Vec<u64>>)> =
        [1, 7, 31, 127].iter().map(|&h| (format!("odd_floor_{h}"), Ok(h))).collect();
    let sets: [&[u64]; 6] = [&[], &[3], &[4], &[5], &[27], &[8, 13]];
    for targets in sets {
        let names: Vec<String> = targets.iter().map(u64::to_string).collect();
        predicates.push((format!("finite_set_{}", names.join("_")), Err(targets.to_vec())));
    }
    let holds = |p: &Result<u64, Vec<u64>>, n: u64| match p {
        Ok(h) => n % 2 == 1 && n <= *h,
        Err(values) => values.contains(&n),
    };
    let mut totals = Ordered::default();
    let (mut rows, mut halving) = (Vec::new(), Vec::new());
    for &x in &populations {
        let (mut actual, mut stripped): (HashMap<u64, u64>, HashMap<u64, u64>) = Default::default();
        for n in 1..=x {
            for &a in &orbits[&n] {
                *actual.entry(a).or_default() += 1;
            }
            let odd = n / (n & n.wrapping_neg());
            for &a in &orbits[&odd] {
                *stripped.entry(a).or_default() += 1;
            }
        }
        let get = |m: &HashMap<u64, u64>, a: u64| m.get(&a).copied().unwrap_or(0);
        let mut max_halving_difference = 0;
        for &a in &universe {
            let difference = get(&actual, a) - get(&stripped, a);
            let doubling_sources = bit_length(x / a);
            assert!(difference <= doubling_sources, "{x} {a}");
            assert!(doubling_sources <= bit_length(x));
            if a % 2 == 1 {
                assert!(difference == 0, "{x} {a}");
            }
            max_halving_difference = max_halving_difference.max(difference);
            totals.add("initial_halving_target_checks", 1);
        }
        halving.push(Halving {
            cutoff: x,
            maximum_count_difference: max_halving_difference,
            uniform_integer_bound: bit_length(x),
        });
        for (label, predicate) in &predicates {
            let marks: HashMap<u64, Option<u64>> = paths
                .iter()
                .map(|(&a, path)| (a, path.iter().copied().find(|&v| holds(predicate, v))))
                .collect();
            let mut histogram: HashMap<Option<u64>, u64> = HashMap::new();
            for n in 1..=x {
                *histogram.entry(marks[&n]).or_default() += 1;
            }
            let mut mixture: HashMap<u64, u64> = HashMap::new();
            for (b, &weight) in &histogram {
                if let Some(b) = b {
                    for &a in &orbits[b] {
                        *mixture.entry(a).or_default() += weight;
                    }
                }
            }
            for n in 1..=x {
                let mark = marks[&n];
                let late = mark.map(|m| &orbits[&m]);
                if let Some(late) = late {
                    assert!(late.is_subset(&orbits[&n]), "{x} {label} {n}");
                }
                for a in &orbits[&n] {
                    if late.is_some_and(|l| l.contains(a)) {
                        continue;
                    }
                    assert!(marks[a] == mark, "{x} {label} {n} {a}");
                    totals.add("early_hit_same_mark_checks", 1);
                }
                totals.add("landing_subset_checks", 1);
            }
            let mut max_difference = 0;
            for &a in &universe {
                let difference = get(&actual, a) - get(&mixture, a);
                assert!(difference <= histogram.get(&marks[&a]).copied().unwrap_or(0), "{x} {label} {a}");
                max_difference = max_difference.max(difference);
                totals.add("target_uniform_histogram_checks", 1);
            }
            let max_atom = histogram.values().copied().max().unwrap();
            assert!(max_difference <= max_atom);
            rows.push(Row {
                cutoff: x,
                predicate: label.clone(),
                finite_mark_count: histogram.keys().filter(|b| b.is_some()).count() as u64,
                nonentry_count: histogram.get(&None).copied().unwrap_or(0),
                maximum_atom_count: max_atom,
                maximum_target_count_error: max_difference,
                target_vector_sha256: count_hash(&actual),
                mixture_vector_sha256: count_hash(&mixture),
            });
        }
    }
    assert!(rows.iter().any(|r| r.nonentry_count > 0));
    assert!(rows.iter().any(|r| r.nonentry_count == 0));
    Replay {
        scope: "Exact finite populations, complete represented trajectories, and all their reachable targets; no asymptotic conclusion.",
        source_cutoffs: populations.to_vec(),
        complete_original_sources: top,
        closed_orbit_universe_size: universe.len(),
        maximum_observed_value: *universe.last().unwrap(),
        target_scope: "All values in the closed orbit universe are checked. Both finite-population target vectors are zero outside it.",
        counts: totals,
        initial_halving_checks: halving,
        histogram_comparisons: rows,
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Value,
    returncode: u32,
    elapsed_seconds: f64,
    reused_verified_build: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
    native_computation_used: bool,
}

/// The `'name' depends on axioms: [list]` blocks of a Lean log, as the regular expression
/// `'([^']+)' depends on axioms:\s*\[([^\]]*)\]` finds them.
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let (mut blocks, mut i) = (Vec::new(), 0);
    while let Some(off) = text[i..].find('\'') {
        let start = i + off;
        let Some(len) = text[start + 1..].find('\'') else { break };
        let end = start + 1 + len;
        let rest = text[end + 1..].strip_prefix(" depends on axioms:").map(str::trim_start);
        let parsed = rest.filter(|_| len > 0).and_then(|r| r.strip_prefix('['));
        match parsed.and_then(|r| r.find(']').map(|k| (&r[..k], r.len() - k - 1))) {
            Some((axioms, after)) => {
                blocks.push((text[start + 1..end].to_owned(), axioms.to_owned()));
                i = text.len() - after;
            }
            None => i = start + 1,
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
            alphabet[((state >> 33) % 37) as usize] as char
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-passage-approximation-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean(cache: Option<&Path>) -> (String, Vec<Build>, Option<String>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).stderr(Stdio::inherit()).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let (mut cached, mut cache_hash) = (HashMap::new(), None);
    if let Some(cache) = cache {
        let manifest = cache.join("build-manifest.json");
        let data: Value = serde_json::from_str(&fs::read_to_string(&manifest).unwrap()).unwrap();
        assert!(data["lean_version"] == version.as_str());
        cache_hash = Some(digest(&manifest));
        for r in data["builds"].as_array().unwrap() {
            cached.insert(r["source"].as_str().unwrap().to_owned(), r.clone());
        }
    }
    let mut builds = Vec::new();
    let directory = temp_dir();
    let build = &directory.0;
    for source in [DEPENDENCY, SOURCE] {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = build.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let reused = cache.is_some() && source == DEPENDENCY;
        let started = Instant::now();
        let command;
        if let (true, Some(cache)) = (reused, cache) {
            let row = &cached[source];
            let (old_obj, old_log) = (cache.join(format!("{stem}.olean")), cache.join(format!("{stem}.log")));
            assert!(row["returncode"] == 0 && row["source_sha256"] == digest(&root(source)).as_str());
            assert!(row["olean_sha256"] == digest(&old_obj).as_str());
            assert!(row["log_sha256"] == digest(&old_log).as_str());
            fs::copy(&old_obj, &obj).unwrap();
            fs::write(&log, fs::read_to_string(&old_log).unwrap()).unwrap();
            command = row.get("command").cloned().unwrap_or(Value::Null);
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
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("PassageApproximation.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (name, axioms) in &blocks {
                assert!(
                    axioms.split(',').all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s.trim())),
                    "{name} {axioms}"
                );
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            elapsed_seconds: (started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            reused_verified_build: reused,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
            native_computation_used: false,
        });
        println!("Lean passed: {source}{}", if reused { " (validated dependency reused)" } else { "" });
    }
    (version, builds, cache_hash)
}

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (t.as_secs() as i64, t.subsec_micros());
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
    uniform_first_passage: &'static str,
    limiting_passage_atom_bound: &'static str,
    #[serde(rename = "external_PLD")]
    external_pld: &'static str,
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    reused_build_manifest_sha256: Option<String>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 3],
    python_scope: Replay,
    dependencies: Dependencies,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_theorems: usize,
    finite_checks: Ordered<u64>,
    closed_orbit_universe_size: usize,
    histogram_comparisons: usize,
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
    let (version, builds, cache_hash) = build_lean(cache.as_deref());
    let replay = finite_checks();
    fs::write(root(OUT_DIR).join("replay.json"), pretty(&replay) + "\n").unwrap();
    let prior = [
        "results/predecessor-density-flow/verification.json",
        "results/density-to-pointwise/written-review.json",
    ];
    let mut prior_counts = Ordered::default();
    for record in prior {
        let previous: Value = serde_json::from_str(&fs::read_to_string(root(record)).unwrap()).unwrap();
        let hashes = previous["sha256"].as_object().unwrap();
        for (source, expected) in hashes {
            assert!(*expected == digest(&root(source)).as_str(), "{record} {source}");
        }
        prior_counts.0.push((record.to_owned(), hashes.len()));
    }
    let mut files: Vec<String> = [
        SOURCE, DEPENDENCY, SELF_PATH,
        "docs/UNIFORM-PREDECESSOR-APPROXIMATION.md",
        "docs/PREDECESSOR-DENSITY-FLOW.md", "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md",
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
        lean_version: version,
        builds,
        reused_build_manifest_sha256: cache_hash,
        prior_hashes_validated: prior_counts,
        kernel_scope: [
            "Noncomputable first-passage mark with correct entry and nonentry cases.",
            "Existence, uniqueness, and suffix transport of a first entry.",
            "Any target hit is after the landing or shares the target passage mark.",
            "The landing-hit event is contained in the full target-hit event.",
        ],
        written_scope: [
            "Uniform convergence of predecessor proportions over all targets, with logarithmic error, conditional on the written first-passage estimates.",
            "Finite-mixture approximation of the entire target-density function, with maximum-atom error.",
            "Uniform control of the initial-halving discrepancy for positive source populations.",
        ],
        python_scope: replay.clone(),
        dependencies: Dependencies {
            uniform_first_passage: "Written Proposition 4.1, not kernel checked.",
            limiting_passage_atom_bound: "Written Section 2 of PREDECESSOR-DENSITY-FLOW, with the earlier kernel bounded-time fibre estimate.",
            external_pld: "Only used when describing the positive density of a hypothetical divergent component, not in the uniform-approximation proof.",
        },
        not_proved: [
            "Density-one convergence or decay of r_a along every unbounded forward orbit.",
            "Exclusion of all nontrivial positive cycles or divergent positive orbits.",
            "Kernel verification or a new numerical value for the analytic error bound.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(root(OUT_DIR).join("verification.json"), pretty(&result) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: result.status,
            kernel_theorems: THEOREMS.len(),
            finite_checks: replay.counts.clone(),
            closed_orbit_universe_size: replay.closed_orbit_universe_size,
            histogram_comparisons: replay.histogram_comparisons.len(),
            collatz_status: "unresolved",
        })
    );
}
