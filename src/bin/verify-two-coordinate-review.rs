//! Read-only source authentication and exact checks for the local repo review: the published
//! hashes of a neighbouring checkout at a fixed revision are authenticated (this is NOT a Lean
//! replay), then finite binary image laws and their exact transfer recurrence are checked with
//! integers only. It reproduces the output of the Python script `verify_two_coordinate_review.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_fraction::Fraction;
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const REVISION: &str = "a7275d5a73814d3d9a400c6fe6577de9542b03a3";
const OUT: &str = "results/two-coordinate-review/verification.json";
const SELF_PATH: &str = "src/bin/verify-two-coordinate-review.rs";

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).expect("readable file"))
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn git(repo: &Path, args: &[&str]) -> String {
    let output = Command::new("git").args(args).current_dir(repo).output().expect("git runs");
    assert!(output.status.success(), "git {args:?} failed");
    String::from_utf8(output.stdout).expect("utf-8 output")
}

fn read_json(path: &Path) -> Value {
    serde_json::from_str(&fs::read_to_string(path).expect("readable file")).expect("valid JSON")
}

fn rel(path: &Path, repo: &Path) -> String {
    path.strip_prefix(repo).expect("inside the checkout").to_str().expect("utf-8 path").to_owned()
}

fn text<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().expect("a string")
}

#[derive(Serialize)]
struct Inventory {
    path: String,
    sha256: String,
    entries_checked: usize,
}

#[derive(Serialize)]
struct SourceBundle {
    bundle: &'static str,
    source_entries_checked: usize,
}

#[derive(Serialize)]
struct Report {
    path: String,
    sha256: String,
    upstream_status: Value,
    locally_recompiled: bool,
}

#[derive(Serialize)]
struct Authentication {
    revision: String,
    worktree_clean: bool,
    publication_inventories: Vec<Inventory>,
    source_bundles: Vec<SourceBundle>,
    unique_files_matching_published_hashes: usize,
    unique_lean_sources_matching_hashes: usize,
    paper_manifest_sha256: String,
    upstream_execution_records: Vec<Report>,
    limitations: [&'static str; 3],
}

struct Checker<'a> {
    repo: &'a Path,
    checked: BTreeMap<String, String>,
}

impl Checker<'_> {
    fn check(&mut self, base: &Path, name: &str, expected: Option<&Value>) {
        let path = fs::canonicalize(base.join(name)).expect("existing file");
        let relative = rel(&path, self.repo);
        let actual = digest(&path);
        assert!(expected == Some(&Value::String(actual.clone())), "{relative}");
        if let Some(previous) = self.checked.get(&relative) {
            assert!(*previous == actual);
        }
        self.checked.insert(relative, actual);
    }
}

fn authenticate(repo: &Path) -> Authentication {
    let revision = git(repo, &["rev-parse", "HEAD"]).trim().to_owned();
    assert!(revision == REVISION, "{revision} {REVISION}");
    let status = git(repo, &["status", "--porcelain=v1"]);
    assert!(status.is_empty(), "The reviewed checkout must be clean.");
    let mut c = Checker { repo, checked: BTreeMap::new() };
    let mut inventories = Vec::new();

    for bundle in ["formal-stationary-envelope", "formal-sharp-haar"] {
        let base = repo.join(bundle);
        let manifest = base.join("publication-manifest.json");
        let data = read_json(&manifest);
        let files = data["files"].as_object().expect("an object");
        for (name, entry) in files {
            c.check(&base, name, Some(&entry["sha256"]));
            let size = fs::metadata(base.join(name)).expect("metadata").len();
            assert!(Some(size) == entry["bytes"].as_u64());
        }
        assert!(Some(u64::try_from(files.len()).expect("fits")) == data["file_count"].as_u64());
        inventories.push(Inventory {
            path: rel(&manifest, repo),
            sha256: digest(&manifest),
            entries_checked: files.len(),
        });
    }

    for bundle in [
        "formal-growing-deficit", "formal-periodic-census", "formal-cylinder-energy",
        "formal-raw-occupation", "formal-raw-divergent-excess", "formal-inverse-doob-clock",
    ] {
        let base = repo.join(bundle);
        let manifest = base.join("SHA256SUMS.json");
        let data = read_json(&manifest);
        let entries = data.as_object().expect("an object");
        for (name, expected) in entries {
            c.check(&base, name, Some(expected));
        }
        inventories.push(Inventory {
            path: rel(&manifest, repo),
            sha256: digest(&manifest),
            entries_checked: entries.len(),
        });
    }

    let mut source_bundles = Vec::new();
    for bundle in [
        "formal-stationary-envelope", "formal-sharp-haar", "formal-growing-deficit",
        "formal-periodic-census", "formal-cylinder-energy", "formal-raw-occupation",
        "formal-raw-divergent-excess", "formal-inverse-doob-clock",
    ] {
        let base = repo.join(bundle);
        let mut manifest = base.join("source-manifest.json");
        if !manifest.exists() {
            manifest = base.join("bundle-manifest.json");
        }
        let data = read_json(&manifest);
        let modules = data["modules"].as_object().expect("an object");
        for (module, entry) in modules {
            let name = match entry.get("source") {
                Some(v) => v.as_str().expect("a string").to_owned(),
                None => format!("source/{}.lean", module.replace('.', "/")),
            };
            c.check(&base, &name, entry.get("sha256").or_else(|| entry.get("source_sha256")));
        }
        source_bundles.push(SourceBundle { bundle, source_entries_checked: modules.len() });
    }

    let paper_manifest = repo.join("paper/artifact-manifest.json");
    let paper_data = read_json(&paper_manifest);
    for paper in paper_data["papers"].as_array().expect("a list") {
        for key in ["source", "pdf", "theorem_map"] {
            c.check(repo, text(paper, key), Some(&paper[format!("{key}_sha256")]));
        }
    }
    assert!(paper_data["proves_collatz_conjecture"] == Value::Bool(false));

    let mut reports = Vec::new();
    for (bundle, name) in [
        ("formal-stationary-envelope", "evidence/reference-replay/replay-record.json"),
        ("formal-sharp-haar", "evidence/reference-replay/replay-record.json"),
        ("formal-growing-deficit", "recorded/replay-record.json"),
        ("formal-cylinder-energy", "recorded/replay-record.json"),
        ("formal-raw-occupation", "recorded/replay-record.json"),
        ("formal-raw-divergent-excess", "recorded/replay-record.json"),
        ("formal-inverse-doob-clock", "recorded/replay-record.json"),
    ] {
        let path = repo.join(bundle).join(name);
        assert!(c.checked.contains_key(&rel(&path, repo)));
        let data = read_json(&path);
        reports.push(Report {
            path: rel(&path, repo),
            sha256: digest(&path),
            upstream_status: data["status"].clone(),
            locally_recompiled: false,
        });
    }

    Authentication {
        revision,
        worktree_clean: true,
        publication_inventories: inventories,
        source_bundles,
        unique_files_matching_published_hashes: c.checked.len(),
        unique_lean_sources_matching_hashes: c.checked.keys().filter(|p| p.ends_with(".lean")).count(),
        paper_manifest_sha256: digest(&paper_manifest),
        upstream_execution_records: reports,
        limitations: [
            "No local compilation or kernel replay of these bundles.",
            "Published hashes authenticate consistency, not proof correctness.",
            "No external compiled libraries were acquired or checked.",
        ],
    }
}

fn step(n: u64) -> u64 {
    if n & 1 == 1 { (3 * n + 1) / 2 } else { n / 2 }
}

fn direct(mut n: u64, depth: u32) -> (u64, u32) {
    let mut count = 0;
    for _ in 0..depth {
        count += u32::try_from(n & 1).expect("a bit");
        n = step(n);
    }
    (n, count)
}

/// Sum of 3^odd_count over the actual positive depth-t predecessors of target.
fn predecessor_mass(depth: u32, target: u64, memo: &mut HashMap<(u32, u64), u64>) -> u64 {
    assert!(target > 0);
    if depth == 0 {
        return 1;
    }
    if let Some(&v) = memo.get(&(depth, target)) {
        return v;
    }
    let mut total = predecessor_mass(depth - 1, 2 * target, memo);
    if target % 3 == 2 {
        let parent = (2 * target - 1) / 3;
        assert!(parent > 0 && parent & 1 == 1 && step(parent) == target);
        total += 3 * predecessor_mass(depth - 1, parent, memo);
    }
    memo.insert((depth, target), total);
    total
}

#[derive(Serialize)]
struct DepthRow {
    depth: u32,
    binary_period: u64,
    ternary_period: u64,
    scaled_total_mass: u64,
    scaled_maximum_density: u64,
}

#[derive(Serialize)]
struct Finite {
    counts: Counter,
    depth_rows: Vec<DepthRow>,
    scope: &'static str,
}

fn finite_transfer_checks() -> Finite {
    let mut counts = Counter::new();
    let mut rows = Vec::new();
    let mut previous: Vec<u64> = Vec::new();
    let mut memo = HashMap::new();
    for depth in 0..11u32 {
        let period = 3u64.pow(depth);
        let slots = usize::try_from(period).expect("fits");
        let mut values = vec![0u64; slots];
        let mut affine_pairs = BTreeSet::new();
        for residue in 0..(1u64 << depth) {
            let (endpoint, odd_count) = direct(residue, depth);
            let slope = 3u64.pow(odd_count);
            let offset = i128::from(1u64 << depth) * i128::from(endpoint)
                - i128::from(slope) * i128::from(residue);
            assert!(offset >= 0);
            assert!(affine_pairs.insert((odd_count, offset)));
            let mut z = endpoint % slope;
            while z < period {
                values[usize::try_from(z).expect("fits")] += slope;
                z += slope;
            }
            counts.add("binary_residue_rows", 1);
        }

        let mut words: Vec<(u32, i128)> = vec![(0, 0)];
        for length in 0..depth {
            words = words
                .iter()
                .flat_map(|&(a, offset)| {
                    [0u32, 1].map(|bit| {
                        (a + bit, 3i128.pow(bit) * offset + i128::from(1u64 << length) * i128::from(bit))
                    })
                })
                .collect();
        }
        let word_set: BTreeSet<_> = words.iter().copied().collect();
        assert!(word_set.len() == 1usize << depth);
        assert!(word_set == affine_pairs);
        counts.add("formal_word_coefficients", u64::try_from(words.len()).expect("fits"));

        assert!(values.iter().sum::<u64>() == period * (1u64 << depth));
        if depth > 0 {
            let old_period = 3u64.pow(depth - 1);
            for (z, &value) in values.iter().enumerate() {
                let z = u64::try_from(z).expect("fits");
                let mut transferred = previous[usize::try_from((2 * z) % old_period).expect("fits")];
                if z % 3 == 2 {
                    transferred += 3 * previous[usize::try_from(((2 * z - 1) / 3) % old_period).expect("fits")];
                }
                assert!(value == transferred);
                counts.add("full_ternary_transfer_values", 1);
            }
        }

        for target in 1..=256u64 {
            assert!(values[usize::try_from(target % period).expect("fits")] == predecessor_mass(depth, target, &mut memo));
            counts.add("positive_integer_inverse_checks", 1);
        }
        rows.push(DepthRow {
            depth,
            binary_period: 1u64 << depth,
            ternary_period: period,
            scaled_total_mass: values.iter().sum(),
            scaled_maximum_density: *values.iter().max().expect("non-empty"),
        });
        previous = values;
    }

    // Exact exponent algebra for the alternative external route.
    for (n, d) in [(5, 4), (3, 2), (7, 4), (31, 16)] {
        let q = Fraction::new(n, d);
        let boundary = Fraction::from(3) * &q / (Fraction::from(2) * &q + Fraction::from(1));
        let p = (Fraction::from(1) + &boundary) / Fraction::from(2);
        let theta = (Fraction::from(1) - Fraction::from(1) / &p) / (Fraction::from(1) - Fraction::from(1) / &q);
        assert!(Fraction::zero() < theta && theta < Fraction::new(1, 3));
        assert!(-(Fraction::from(1) - &theta) / Fraction::from(2) + &theta < Fraction::zero());
        assert!(boundary < Fraction::new(6, 5));
        counts.add("external_route_exponent_checks", 1);
    }
    Finite {
        counts,
        depth_rows: rows,
        scope: "Exact finite identities through depth 10; not an all-depth kernel proof.",
    }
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

#[derive(Serialize)]
struct Record {
    status: &'static str,
    kind: &'static str,
    finished_utc: String,
    external_checkout: String,
    authentication: Authentication,
    finite_checks: Finite,
    local_sha256: OrderedMap<String>,
    new_local_kernel_theorems: u32,
    external_results_adopted_as_locally_replayed: bool,
    collatz_resolved: bool,
}

#[derive(Serialize)]
struct Printed<'a> {
    status: &'static str,
    files_authenticated: usize,
    finite_counts: &'a Counter,
    record: String,
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut repo_arg = root.parent().expect("a parent").join("collatz-two-coordinate-obstruction");
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--repo" {
            repo_arg = PathBuf::from(args.next().expect("--repo needs a value"));
        } else if let Some(value) = arg.strip_prefix("--repo=") {
            repo_arg = PathBuf::from(value);
        } else {
            panic!("unrecognized arguments: {arg}");
        }
    }
    let repo = fs::canonicalize(repo_arg).expect("an existing checkout");
    let authentication = authenticate(&repo);
    let finite = finite_transfer_checks();
    let mut local_sha256 = OrderedMap::new();
    for (key, file) in [
        (SELF_PATH, SELF_PATH),
        ("docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md", "docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md"),
        ("docs/BINARY-IMAGE-ENERGY.md", "docs/BINARY-IMAGE-ENERGY.md"),
        ("docs/RETURN-AFFINE-BUDGET.md", "docs/RETURN-AFFINE-BUDGET.md"),
    ] {
        local_sha256.insert(key, digest(&root.join(file)));
    }
    let out = root.join(OUT);
    let record = Record {
        status: "PASS",
        kind: "source-review-and-exact-finite-checks",
        finished_utc: utc_now(),
        external_checkout: repo.to_str().expect("utf-8 path").to_owned(),
        authentication,
        finite_checks: finite,
        local_sha256,
        new_local_kernel_theorems: 0,
        external_results_adopted_as_locally_replayed: false,
        collatz_resolved: false,
    };
    fs::create_dir_all(out.parent().expect("a parent")).expect("directory");
    fs::write(&out, serde_json::to_string_pretty(&record).unwrap() + "\n").expect("written");
    let printed = Printed {
        status: "PASS",
        files_authenticated: record.authentication.unique_files_matching_published_hashes,
        finite_counts: &record.finite_checks.counts,
        record: out.to_str().expect("utf-8 path").to_owned(),
    };
    println!("{}", serde_json::to_string_pretty(&printed).unwrap());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_checks_pass_with_the_known_counts() {
        let finite = finite_transfer_checks();
        assert_eq!(finite.counts.get("binary_residue_rows"), 2047);
        assert_eq!(finite.counts.get("full_ternary_transfer_values"), 88572);
        assert_eq!(finite.depth_rows.len(), 11);
    }
}
