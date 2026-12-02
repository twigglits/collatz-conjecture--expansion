//! Exact stopped-gap and balanced-coalescence checks for shortcut Collatz: the exact residue
//! tree through depth 20 against two actual integer trajectories, the checks of two earlier
//! records, and the fresh Lean builds behind the all-depth harmonic lower bounds.
//!
//! The stronger random-walk comparison and the weighted dyadic criterion are written
//! arguments, not consequences inferred from this finite enumeration. It replaced
//! `verify_coalescence_tail.py` and produces the same output.

use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-coalescence-tail.rs";
const SOURCE: &str = "lean/CoalescenceTail.lean";
const THEOREMS: [&str; 23] = [
    "weight_lift", "weight_snoc", "weight_le_length", "gap_lift",
    "alive_lift", "alive_gap_ne", "stopped_of_alive", "stopped_of_dead",
    "endpoint_parity_flip", "gap_snoc", "gap_snoc_lift", "absolute_pair",
    "stopped_children", "stopped_bound", "balanced_lift", "orbit_snoc",
    "balanced_persists", "stopped_zero_of_equal_weight",
    "stopped_bound_unmerged", "stopped_mass", "harmonic_tail",
    "stopped_parity_mass", "parity_harmonic_tail",
];

/// A map whose entries keep the order they were inserted in, like a Python dict.
#[derive(Clone)]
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

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// `[numerator, denominator]` of the fraction in lowest terms, like `ratio(Fraction(n, d))`.
fn ratio(n: u64, d: u64) -> [u64; 2] {
    let g = gcd(n, d);
    [n / g, d / g]
}

fn comb(n: u64, k: u64) -> u64 {
    let c = (0..k).fold(1u128, |c, i| {
        c.checked_mul(u128::from(n - i)).expect("no overflow") / u128::from(i + 1)
    });
    u64::try_from(c).expect("fits in 64 bits")
}

fn fits64(x: u128) -> u64 {
    u64::try_from(x).expect("fits in 64 bits")
}

fn index(x: u64) -> usize {
    usize::try_from(x).expect("fits in usize")
}

/// The absolute difference of two odd counts.
fn gap(u: u8, v: u8) -> u64 {
    u64::from(u.abs_diff(v))
}

fn shortcut(n: u128) -> u128 {
    if n & 1 == 1 {
        n.checked_mul(3).and_then(|t| t.checked_add(1)).expect("no overflow") / 2
    } else {
        n / 2
    }
}

fn pow3(e: u64) -> u128 {
    3u128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

type State = (u128, u128, u64, u64, u8);

/// Two actual integer trajectories, without affine lifts or a residue tree.
fn direct(depth: u64, n: u128) -> (State, Vec<i64>) {
    let (mut x, mut y, mut wx, mut wy, mut live) = (n, n.checked_add(1).expect("no overflow"), 0u64, 0u64, true);
    let mut gaps = Vec::new();
    for _ in 0..depth {
        wx += fits64(x & 1);
        wy += fits64(y & 1);
        x = shortcut(x);
        y = shortcut(y);
        live = live && wx != wy;
        gaps.push(i64::try_from(wx).expect("fits in i64") - i64::try_from(wy).expect("fits in i64"));
    }
    ((x, y, wx, wy, u8::from(live)), gaps)
}

#[derive(Serialize)]
struct Reactivation {
    depth: u64,
    residue: u64,
    signed_gaps: Vec<i64>,
}

#[derive(Serialize)]
struct Row {
    shortcut_depth: u64,
    residue_period: u64,
    stopped_gap_mass_by_initial_parity: [u64; 2],
    stopped_survivors_by_initial_parity: [u64; 2],
    balanced_coalescence_by_initial_parity: [u64; 2],
    unmerged_proportion: [u64; 2],
    harmonic_lower_bound: [u64; 2],
    written_random_walk_lower_bound: [u64; 2],
    unstopped_absolute_gap_mass_by_initial_parity: [u64; 2],
    stopped_gap_histogram: Ordered<u64>,
}

#[derive(Serialize)]
struct Finite {
    scope: &'static str,
    counts: Ordered<u64>,
    rows: Vec<Row>,
    why_the_gap_must_be_stopped: Reactivation,
}

fn bump(counts: &mut Vec<(String, u64)>, key: &str) {
    match counts.iter_mut().find(|(k, _)| k == key) {
        Some(entry) => entry.1 += 1,
        None => counts.push((key.to_string(), 1)),
    }
}

fn finite_checks(root: &Path) -> Finite {
    let max_depth = 20u64;
    let mut counts: Vec<(String, u64)> = Vec::new();
    let mut rows = Vec::new();
    let prior: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join("results/prefix-coalescence/replay.json")).unwrap()).unwrap();
    let prior_counts: HashMap<u64, u64> = prior["complete_periods"]["periods"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| (p["shortcut_depth"].as_u64().unwrap(), p["coalescing_adjacent_residues"].as_u64().unwrap()))
        .collect();
    // Columns a, b, u, v, live.
    let mut states: (Vec<u64>, Vec<u64>, Vec<u8>, Vec<u8>, Vec<u8>) = (vec![0], vec![1], vec![0], vec![0], vec![1]);
    let mut reactivation: Option<Reactivation> = None;
    for depth in 1..=max_depth {
        let parent_depth = depth - 1;
        let size = 1u64 << (depth - 1);
        let n = index(2 * size);
        let mut child: (Vec<u64>, Vec<u64>, Vec<u8>, Vec<u8>, Vec<u8>) =
            (vec![0; n], vec![0; n], vec![0; n], vec![0; n], vec![0; n]);
        let powers: Vec<u64> = (0..depth).map(|w| u64::try_from(pow3(w)).expect("fits in 64 bits")).collect();
        for r in 0..index(size) {
            let (a, b, u, v, live) = (states.0[r], states.1[r], states.2[r], states.3[r], states.4[r]);
            let parent_gap = if live != 0 { gap(u, v) } else { 0 };
            let mut child_mass = 0u64;
            let parent_balanced = a == b && u == v;
            for bit in 0..2u64 {
                let x = bit.checked_mul(powers[usize::from(u)]).and_then(|t| t.checked_add(a)).expect("no overflow");
                let y = bit.checked_mul(powers[usize::from(v)]).and_then(|t| t.checked_add(b)).expect("no overflow");
                let uu = u + u8::try_from(x & 1).expect("one bit");
                let vv = v + u8::try_from(y & 1).expect("one bit");
                let (aa, bb) = (fits64(shortcut(u128::from(x))), fits64(shortcut(u128::from(y))));
                let alive = u8::from(live != 0 && uu != vv);
                let at = r + index(bit) * index(size);
                child.0[at] = aa;
                child.1[at] = bb;
                child.2[at] = uu;
                child.3[at] = vv;
                child.4[at] = alive;
                if parent_balanced {
                    assert!(aa == bb && uu == vv);
                    bump(&mut counts, "balanced_child_persistence");
                }
                child_mass += if alive != 0 { gap(uu, vv) } else { 0 };
                assert!(
                    i32::from(uu) - i32::from(vv)
                        == i32::from(u) - i32::from(v) + i32::from(uu - u) - i32::from(vv - v)
                );
                if bit == 1 {
                    assert!((x & 1, y & 1) == (1 - (a & 1), 1 - (b & 1)));
                    bump(&mut counts, "affine_parity_flip_pairs");
                }
            }
            if parent_depth != 0 {
                assert!(child_mass == 2 * parent_gap);
                bump(&mut counts, "local_stopped_mass_identities");
            }
        }
        states = child;
        let (mut mass, mut survivors, mut merged, mut unstopped) = ([0u64; 2], [0u64; 2], [0u64; 2], [0u64; 2]);
        let mut hist: BTreeMap<u64, u64> = BTreeMap::new();
        for r in 0..n {
            let (a, b, u, v, live) = (states.0[r], states.1[r], states.2[r], states.3[r], states.4[r]);
            let unstopped_gap = gap(u, v);
            let g = if live != 0 { unstopped_gap } else { 0 };
            let balanced = a == b && u == v;
            assert!(g <= if balanced { 0 } else { depth });
            mass[r & 1] += g;
            survivors[r & 1] += u64::from(g != 0);
            merged[r & 1] += u64::from(balanced);
            unstopped[r & 1] += unstopped_gap;
            *hist.entry(g).or_insert(0) += 1;
            bump(&mut counts, "pointwise_gap_bounds");
            if reactivation.is_none() && live == 0 && u != v {
                let (_, history) = direct(depth, u128::from(u64::try_from(r).expect("fits in 64 bits")));
                assert!(history.contains(&0) && *history.last().unwrap() != 0);
                reactivation = Some(Reactivation { depth, residue: u64::try_from(r).expect("fits in 64 bits"), signed_gaps: history });
            }
        }
        assert!(mass == [size, size]);
        for parity in 0..2 {
            assert!(depth * (size - merged[parity]) >= size);
            assert!(survivors[parity] >= comb(depth - 1, (depth - 1) / 2));
        }
        assert!(merged[0] + merged[1] == prior_counts[&depth]);
        let period = 2 * size;
        let mut sample: BTreeSet<u64> = (0..period.min(1 << 12)).collect();
        sample.extend((0..1024u64).map(|j| (7919 * j + 104729) % period));
        sample.extend([period - 1, period - 2]);
        for &r in &sample {
            let (observed, _) = direct(depth, u128::from(r));
            let i = index(r);
            assert!(
                observed
                    == (u128::from(states.0[i]), u128::from(states.1[i]), u64::from(states.2[i]), u64::from(states.3[i]), states.4[i])
            );
            bump(&mut counts, "independent_direct_pair_paths");
        }
        let lifts: BTreeSet<u64> = [0, 1, size - 1, size, period - 2, period - 1].into_iter().collect();
        for &r in &lifts {
            let (base, _) = direct(depth, u128::from(r));
            for q in [1u128, 3, 29, 1 << 20] {
                let start = (1u128 << depth).checked_mul(q).and_then(|t| t.checked_add(u128::from(r))).expect("no overflow");
                let (lifted, _) = direct(depth, start);
                let lift = |b: u128, w: u64| pow3(w).checked_mul(q).and_then(|t| t.checked_add(b)).expect("no overflow");
                assert!(lifted.0 == lift(base.0, base.2) && lifted.1 == lift(base.1, base.3));
                assert!(lifted.2 == base.2 && lifted.3 == base.3 && lifted.4 == base.4);
                assert!(
                    (base.0 == base.1 && base.2 == base.3) == (lifted.0 == lifted.1 && lifted.2 == lifted.3)
                );
                bump(&mut counts, "independent_lifted_pair_paths");
            }
        }
        rows.push(Row {
            shortcut_depth: depth,
            residue_period: period,
            stopped_gap_mass_by_initial_parity: mass,
            stopped_survivors_by_initial_parity: survivors,
            balanced_coalescence_by_initial_parity: merged,
            unmerged_proportion: ratio(period - merged[0] - merged[1], period),
            harmonic_lower_bound: ratio(1, depth),
            written_random_walk_lower_bound: ratio(comb(depth - 1, (depth - 1) / 2), 1 << (depth - 1)),
            unstopped_absolute_gap_mass_by_initial_parity: unstopped,
            stopped_gap_histogram: Ordered(hist.into_iter().map(|(k, v)| (k.to_string(), v)).collect()),
        });
        println!("Exact residue tree and independent paths passed: {depth}");
    }
    Finite {
        scope: "Finite exact checks through depth 20, with direct trajectory samples and separate affine residue recursion.",
        counts: Ordered(counts),
        rows,
        why_the_gap_must_be_stopped: reactivation.unwrap(),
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
    for source in ["CollatzAffine.lean", SOURCE] {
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
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("CoalescenceTail.{t}")).collect();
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
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    map_scope: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 5],
    written_scope: [&'static str; 4],
    finite_scope: Ordered<u64>,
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
    let out = root.join("results/coalescence-tail");
    fs::create_dir_all(&out).unwrap();
    let prior = [
        "results/prefix-coalescence/verification.json",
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
    let directory = env::temp_dir().join(format!("collatz-coalescence-tail-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let (version, builds) = result.unwrap_or_else(|_| std::process::exit(1));
    let finite = finite_checks(&root);
    fs::write(out.join("replay.json"), json_text(&finite)).unwrap();
    let mut files: Vec<String> = ["CollatzAffine.lean", SOURCE, SELF_PATH, "docs/COALESCENCE-TAIL.md",
        "docs/WEIGHTED-DISSIPATION.md", "docs/PREFIX-COALESCENCE-AUDIT.md"]
        .map(String::from)
        .to_vec();
    files.extend(prior.map(String::from));
    files.push("results/prefix-coalescence/replay.json".to_string());
    files.push("results/coalescence-tail/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        map_scope: "Actual shortcut Collatz on nonnegative residue representatives; positive lifts retain their exact properties.",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(prior_counts),
        kernel_scope: [
            "All-depth exact affine odd-count periodicity and simultaneous endpoint parity flips.",
            "Balanced coalescence is periodic and persists with depth.",
            "Stopped absolute-gap mass equals the residue-period length at every positive depth.",
            "The same unit mean holds conditioned on either initial parity.",
            "At least 1/H of each whole period, and of each parity half, is unmerged at depth H.",
        ],
        written_scope: [
            "The complete-period coalescence errors are not summable, and Haar balanced-fusion time has infinite expectation.",
            "Coupling the changing gap to a simple symmetric walk gives the stronger central-binomial survival lower bound.",
            "Assuming the prior natural mean exists, a summable actual dyadic refinement error would force the infinite-weight mean d to zero.",
            "The whole-period coalescence bounds cannot supply that summable error at depths within the source scale.",
        ],
        finite_scope: finite.counts.clone(),
        not_proved: [
            "An upper bound on the actual source-interval refinement error sufficient to make its sum finite.",
            "Any asymptotic upper rate of balanced coalescence, or adoption of an external density-one theorem.",
            "Vanishing infinite-weight mean d, exclusion of other cycles, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: coalescence tail; full Collatz remains unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
