//! Finite inputs to the written predecessor-density flow argument: complete bounded-time predecessor
//! fibres by backward and forward enumeration, basin-passage transports at thresholds, terminal
//! halving marks, doubling-tail identities and branch partitions for the ordinary trajectories of
//! 1..=4096, together with the Lean builds of the files behind them. It reproduces the output of the
//! Python script `verify_predecessor_flow.py`. The limiting laws, the decay of density within a fixed
//! basin and the infinite branch sums remain written analysis; density-one convergence is not proved.

use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-predecessor-flow.rs";
const OUT_DIR: &str = "results/predecessor-density-flow";
const DEPENDENCIES: [&str; 3] = ["CollatzPacking.lean", "CollatzContradiction.lean", "lean/WeightedSurvivors.lean"];
const SOURCE: &str = "lean/BoundedHitFibres.lean";
const THEOREMS: [&str; 12] = [
    "mem_hitCone", "predecessor_length", "flat_predecessor_length",
    "hitCone_length", "distinct_bounded_hit_count", "first_hit_unique",
    "first_hit_succ", "ordinary_iterate_succ", "nonperiodic_hit_time_unique",
    "predecessor_basins_disjoint", "ordinary_predecessor_iff", "basin_one_step",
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

fn shortcut(n: u64) -> u64 {
    if n % 2 == 1 { n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") / 2 } else { n / 2 }
}

fn ordinary(n: u64) -> u64 {
    if n % 2 == 1 { n.checked_mul(3).and_then(|x| x.checked_add(1)).expect("no overflow") } else { n / 2 }
}

fn inverse(y: u64) -> Vec<u64> {
    let mut set = vec![2 * y];
    if y % 3 == 2 {
        set.push((2 * y - 1) / 3);
    }
    set
}

fn ordinary_path(n: u64) -> (Vec<u64>, HashMap<u64, usize>) {
    let (mut path, mut positions, mut x) = (Vec::new(), HashMap::new(), n);
    while !positions.contains_key(&x) {
        positions.insert(x, path.len());
        path.push(x);
        x = ordinary(x);
        assert!(path.len() < 100_000, "unresolved finite trajectory {n}");
    }
    let cycle: BTreeSet<u64> = path[positions[&x]..].iter().copied().collect();
    assert!(cycle == BTreeSet::from([1, 2, 4]), "{n} {x}");
    (path, positions)
}

#[derive(Serialize)]
struct Threshold {
    root: u64,
    floor: u64,
    retained_count: usize,
    #[serde(rename = "R")]
    big_r: u64,
}

#[derive(Serialize)]
struct Overlap {
    root: u64,
    distinct_parents: [u64; 2],
    common_start: u64,
    path: [u64; 4],
}

#[derive(Serialize)]
struct Replay {
    scope: &'static str,
    counts: Ordered<u64>,
    bounded_fibre_targets: [u64; 2],
    bounded_fibre_depths: [u64; 2],
    ordinary_sources: [u64; 2],
    terminal_mark_targets: [u64; 2],
    doubling_exponents: [u64; 2],
    branch_partition_cutoffs: [u64; 2],
    basin_transport_thresholds: Vec<Threshold>,
    periodic_overlap_witness: Overlap,
}

fn finite_checks() -> Replay {
    let mut counts = Ordered::default();
    let depth: usize = 8;
    for a in 1_u64..=32 {
        let (mut level, mut cone) = (HashSet::from([a]), HashSet::from([a]));
        let mut cones = vec![cone.clone()];
        for _ in 1..=depth {
            level = level.iter().flat_map(|&y| inverse(y)).collect();
            cone.extend(level.iter().copied());
            cones.push(cone.clone());
        }
        let mut direct: Vec<HashSet<u64>> = vec![HashSet::new(); depth + 1];
        for n in 1..=(a << depth) {
            counts.add("complete_bounded_fibre_sources", 1);
            let mut x = n;
            for k in 0..=depth {
                if x == a {
                    for set in &mut direct[k..] {
                        set.insert(n);
                    }
                    break;
                }
                if k < depth {
                    x = shortcut(x);
                    counts.add("bounded_fibre_forward_steps", 1);
                }
            }
        }
        for (k, (backward, forward)) in cones.iter().zip(&direct).enumerate() {
            assert!(backward == forward, "{a} {k}");
            assert!(forward.len() + 1 <= 1 << (k + 1), "{a} {k}");
            counts.add("complete_bounded_fibres", 1);
        }
    }

    let mut thresholds = Vec::new();
    for a in [1_u64, 5, 27] {
        for floor in [32_u64, 64, 128] {
            let mut retained = BTreeSet::new();
            for z in 1..=floor {
                let (path, positions) = ordinary_path(z);
                if let Some(&p) = positions.get(&a) {
                    retained.extend(path[..=p].iter().copied());
                }
            }
            thresholds.push(Threshold {
                root: a,
                floor,
                retained_count: retained.len(),
                big_r: *retained.iter().max().unwrap(),
            });
        }
    }

    for n in 1_u64..=4096 {
        let (path, positions) = ordinary_path(n);
        counts.add("complete_ordinary_trajectories", 1);
        counts.add("ordinary_steps", u64::try_from(path.len()).unwrap());
        for row in &thresholds {
            let (a, floor, big_r) = (row.root, row.floor, row.big_r);
            let Some(&pa) = positions.get(&a) else { continue };
            let landing = *path.iter().find(|&&v| v % 2 == 1 && v <= floor).expect("landing");
            for (i, &b) in path[..=pa].iter().enumerate() {
                if b > big_r {
                    assert!(path[..i].iter().all(|&v| v > floor), "{n} {a} {floor} {b}");
                    let landing_b = *path[i..].iter().find(|&&v| v % 2 == 1 && v <= floor).expect("landing");
                    assert!(landing == landing_b, "{n} {a} {floor} {b}");
                    counts.add("finite_basin_passage_transports", 1);
                }
            }
        }
        for a in 1_u64..=32 {
            let hit = positions.contains_key(&a);
            let (mut mark, mut direct_power): (Option<u32>, Option<u32>) = (None, None);
            if hit {
                let odds: Vec<u64> = path[..positions[&a]].iter().copied().filter(|v| v % 2 == 1).collect();
                if let Some(&u) = odds.last() {
                    assert!((3 * u + 1) % a == 0);
                    let ratio = (3 * u + 1) / a;
                    assert!(ratio > 0 && ratio & (ratio - 1) == 0);
                    mark = Some(ratio.trailing_zeros());
                } else {
                    assert!(n % a == 0);
                    let ratio = n / a;
                    assert!(ratio > 0 && ratio & (ratio - 1) == 0);
                    direct_power = Some(ratio.trailing_zeros());
                }
                counts.add("terminal_halving_marks", 1);
            }
            for j in 1_u32..=10 {
                let target = a << j;
                if target <= 4 {
                    continue;
                }
                let expected = hit
                    && (mark.is_some_and(|m| m >= j) || direct_power.is_some_and(|d| d >= j));
                assert!(positions.contains_key(&target) == expected, "{n} {a} {j}");
                counts.add("exact_doubling_tail_identities", 1);
            }
            if a > 1 && a % 2 == 1 {
                for kk in 1_u32..=8 {
                    let parents: Vec<u64> = (1..kk)
                        .filter(|k| ((1_u64 << k) * a - 1) % 3 == 0)
                        .map(|k| ((1_u64 << k) * a - 1) / 3)
                        .collect();
                    let mut membership = vec![(0..kk).any(|j| n == a << j), positions.contains_key(&(a << kk))];
                    membership.extend(parents.iter().map(|b| positions.contains_key(b)));
                    assert!(membership.iter().filter(|&&m| m).count() == usize::from(hit), "{n} {a} {kk}");
                    counts.add("exact_finite_branch_partitions", 1);
                }
            }
        }
    }
    let cycle_overlap = Overlap { root: 4, distinct_parents: [8, 1], common_start: 8, path: [8, 4, 2, 1] };
    assert!(ordinary(8) == 4 && ordinary(1) == 4);
    assert!(cycle_overlap.path[..3].iter().map(|&n| ordinary(n)).eq(cycle_overlap.path[1..].iter().copied()));
    Replay {
        scope: "complete stated finite ranges; no asymptotic density conclusion",
        counts,
        bounded_fibre_targets: [1, 32],
        bounded_fibre_depths: [0, 8],
        ordinary_sources: [1, 4096],
        terminal_mark_targets: [1, 32],
        doubling_exponents: [1, 10],
        branch_partition_cutoffs: [1, 8],
        basin_transport_thresholds: thresholds,
        periodic_overlap_witness: cycle_overlap,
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
    elapsed_seconds: f64,
    reused_verified_build: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
    native_computation_used: bool,
}

/// The matches of the regular expression `'([^']+)' depends on axioms:\s*\[([^\]]*)\]`, as
/// (name, axiom list) pairs, found left to right without overlap.
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let (mut blocks, mut i) = (Vec::new(), 0);
    while i < text.len() {
        if text[i..].starts_with('\'') {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                if let Some(after) = text[end + 1..].strip_prefix(" depends on axioms:") {
                    if let Some(body) = after.trim_start().strip_prefix('[') {
                        if let Some(k) = body.find(']') {
                            blocks.push((text[i + 1..end].to_owned(), body[..k].to_owned()));
                            i = text.len() - (body.len() - k - 1);
                            continue;
                        }
                    }
                }
            }
        }
        i += text[i..].chars().next().unwrap().len_utf8();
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
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-predecessor-flow-{suffix}"));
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
        cache_hash = Some(digest(&manifest));
        for r in data["builds"].as_array().unwrap() {
            cached.insert(r["source"].as_str().unwrap().to_owned(), r.clone());
        }
    }
    let mut builds = Vec::new();
    let directory = temp_dir();
    let build = &directory.0;
    for source in DEPENDENCIES.iter().copied().chain([SOURCE]) {
        let started = Instant::now();
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = build.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let reused = cache.is_some() && DEPENDENCIES.contains(&source);
        let command;
        if let (true, Some(cache)) = (reused, cache) {
            let old = &cached[source];
            let (old_obj, old_log) = (cache.join(format!("{stem}.olean")), cache.join(format!("{stem}.log")));
            assert!(old["returncode"] == 0 && old["source_sha256"] == digest(&root(source)).as_str());
            assert!(old["olean_sha256"] == digest(&old_obj).as_str());
            assert!(old["log_sha256"] == digest(&old_log).as_str());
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
            let names: BTreeSet<&str> = blocks.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("BoundedHitFibres.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(blocks.len() == THEOREMS.len());
            for (name, axioms) in &blocks {
                assert!(
                    axioms.split(',').map(str::trim).all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s)),
                    "{name}"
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
    uniform_first_passage: &'static str,
    early_valuation_and_overshoot: &'static str,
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
    kernel_scope: [&'static str; 5],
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
    let prior = "results/density-to-pointwise/written-review.json";
    let previous: Value = serde_json::from_str(&fs::read_to_string(root(prior)).unwrap()).unwrap();
    for (path, expected) in previous["sha256"].as_object().unwrap() {
        assert!(*expected == digest(&root(path)).as_str(), "{path}");
    }
    let mut files: Vec<String> = [SOURCE].into_iter().chain(DEPENDENCIES).map(str::to_owned).collect();
    files.extend([
        SELF_PATH, "docs/PREDECESSOR-DENSITY-FLOW.md", "docs/DENSITY-TO-POINTWISE.md", prior,
        "results/predecessor-density-review/verification.json",
        "results/predecessor-density-flow/replay.json",
    ].map(str::to_owned));
    files.extend(builds.iter().map(|b| b.log.clone()));
    let result = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        reused_build_manifest_sha256: cache_hash,
        kernel_scope: [
            "Exact bounded-time shortcut predecessor list membership.",
            "At most 2^(k+1)-1 distinct starts hit a positive target by time k.",
            "First-hit uniqueness and one-step recursion.",
            "Ordinary predecessor arithmetic and basin decomposition.",
            "Disjoint immediate predecessor basins at a nonperiodic root.",
        ],
        written_scope: [
            "Limiting first-passage location laws and vanishing maximum atom.",
            "Predecessor densities tend to zero at infinity within each fixed basin.",
            "Doubling-ray tail decay and the countable inverse Syracuse flow at a nonperiodic odd root.",
        ],
        python_scope: replay,
        dependencies: Dependencies {
            uniform_first_passage: "Written Proposition 4.1, not kernel checked.",
            early_valuation_and_overshoot: "Written deduction using Tao Proposition 1.9 and Chernoff.",
            external_pld: "Independently replayed 389-module proof; used for positivity and comparison with divergent component mass.",
        },
        not_proved: [
            "Uniform decay over all targets in all basins at once.",
            "Density-one convergence, exclusion of every cycle, or exclusion of divergence.",
            "Kernel verification of the analytic limits or infinite branch sums.",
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
