//! Finite arithmetic supporting a written uniform minimum-tail bound: authenticates the parent
//! records, builds `lean/UniformMinimumBootstrap.lean` afresh and audits its axioms, then replays
//! exact rational checks of the recurrences, the rate balances and a two-atom tail model. It does
//! not verify the analytic passage law or replay the external formalization. Rational model
//! examples are not Collatz trajectories.
//!
//! Reproduces the output of the Python script `verify_uniform_minimum_bootstrap.py`, which it replaces.

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/uniform-minimum-bootstrap";
const SOURCE: &str = "lean/UniformMinimumBootstrap.lean";
const SELF_PATH: &str = "src/bin/verify-uniform-minimum-bootstrap.rs";
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn sha(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).unwrap(), now.subsec_micros());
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
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem / 60 % 60, rem % 60)
}

/// A temporary directory removed again when dropped, like `tempfile.TemporaryDirectory`.
struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> TempDir {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let path = env::temp_dir().join(format!("{prefix}{}_{nanos}", std::process::id()));
        fs::create_dir(&path).expect("could not create the temporary directory");
        TempDir(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Python's `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s, re.M)`.
fn axiom_roots(output: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < output.len() {
        let line = &output[at..];
        let mut next = line.find('\n').map_or(output.len(), |i| at + i + 1);
        if let Some(rest) = line.strip_prefix('\'')
            && let Some(end) = rest.find('\'')
            && end > 0
            && let Some(tail) = rest[end + 1..].strip_prefix(' ')
        {
            let name = rest[..end].to_string();
            if let Some(after) = tail.strip_prefix("depends on axioms:") {
                let after = after.trim_start();
                if let Some(inner) = after.strip_prefix('[')
                    && let Some(close) = inner.find(']')
                {
                    found.push((name, inner[..close].to_string()));
                    // The match ends at the closing bracket; scanning goes on from the next line start.
                    let end_of_match = output.len() - inner.len() + close + 1;
                    next = output[end_of_match..].find('\n').map_or(output.len(), |i| end_of_match + i + 1).max(next);
                }
            } else if tail.starts_with("does not depend on any axioms") {
                found.push((name, String::new()));
            }
        }
        at = next;
    }
    found
}

#[derive(Serialize)]
struct Input {
    record_sha256: String,
    authenticated_files: usize,
    scope: &'static str,
}

/// The parent records must have passed (the first one) and every file they pin must still match;
/// the external source review must have its recorded shape.
fn authenticate_inputs() -> OrderedMap<Input> {
    let mut rows = OrderedMap::new();
    for name in ["record-minimum-transfer", "natural-density"] {
        let path = root(&format!("results/{name}/verification.json"));
        let record: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        if name == "record-minimum-transfer" {
            assert!(record["status"] == "passed");
        }
        let pinned = record["sha256"].as_object().expect("sha256 is a map");
        for (file, digest) in pinned {
            assert!(sha(&root(file)) == digest.as_str().unwrap(), "{name} {file}");
        }
        let scope = if name == "record-minimum-transfer" {
            "kernel arithmetic plus exact finite checks; analytic assembly written"
        } else {
            "floating-point and Monte Carlo sanity checks; analytic theorem written"
        };
        rows.insert(name, Input { record_sha256: sha(&path), authenticated_files: pinned.len(), scope });
    }
    let review: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root(OUT).join("external-source-review.json")).unwrap()).unwrap();
    assert!(review["commit"] == "976fffb160744c56f1f26912f7bd23d195fe02d2");
    assert!(review["local_external_kernel_replay"] == false);
    assert!(review["local_analytic_dependency"] == false);
    let files = review["files"].as_array().expect("files is a list");
    assert!(files.len() == 8);
    let hex64 = |s: &str| s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
    assert!(files.iter().all(|f| hex64(f["sha256"].as_str().unwrap())));
    rows
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    roots: usize,
    axioms: OrderedMap<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 11);
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("uniform-minimum-bootstrap-");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(tmp.0.join("UniformMinimumBootstrap.olean"))
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let body: String = roots.iter().map(|name| format!("#print axioms UniformMinimumBootstrap.{name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import UniformMinimumBootstrap\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms = OrderedMap::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        axioms.insert(short, used);
    }
    let names: BTreeSet<&str> = axioms.keys().collect();
    assert!(names == roots.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.values().all(|used| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: roots.len(),
        axioms,
        native_evaluation: false,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

fn fr(n: i64, d: i64) -> Fraction {
    Fraction::new(n, d)
}

fn int(n: i64) -> Fraction {
    Fraction::from_int(n)
}

#[derive(Serialize)]
struct RecurrenceRow {
    q: String,
    base: String,
    error: String,
    last_index_checked: u32,
    all_comparisons_exact: bool,
}

#[derive(Serialize)]
struct Recurrences {
    checks: u64,
    rows: Vec<RecurrenceRow>,
}

fn recurrence_checks() -> Recurrences {
    let mut rows = Vec::new();
    let mut checks = 0;
    for q in [int(0), fr(1, 4), fr(1, 2), fr(9, 10), fr(99, 100)] {
        for (base, error) in [(int(0), int(0)), (fr(1, 7), fr(2, 9)), (fr(3, 11), fr(1, 10000))] {
            let (mut p, mut total, mut power) = (base.clone(), int(0), int(1));
            let cap = &base + &error / (int(1) - &q);
            for n in 0..513i64 {
                assert!((int(1) - &q) * &total == int(1) - &power);
                assert!(total <= int(1) / (int(1) - &q));
                assert!(p == &base + &error * &total && p <= cap);
                let next_p = &p + &error * &power;
                // Equality cases exercise the largest permitted recurrence.
                assert!(&next_p - &p == &error * q.pow(n));
                total += &power;
                power *= &q;
                p = next_p;
                checks += 1;
            }
            rows.push(RecurrenceRow {
                q: q.to_string(),
                base: base.to_string(),
                error: error.to_string(),
                last_index_checked: 512,
                all_comparisons_exact: true,
            });
        }
    }
    Recurrences { checks, rows }
}

#[derive(Serialize, Clone)]
struct Explicit {
    r: String,
    conditional_c: &'static str,
    rho: String,
}

#[derive(Serialize)]
struct Rates {
    rate_balances: u64,
    optimality_comparisons: u64,
    integer_power_balances: u64,
    explicit_coefficient_checks: Vec<Explicit>,
}

fn rate_checks() -> Rates {
    let (mut cases, mut optimality) = (0, 0);
    let mut explicit = Vec::new();
    for r in [fr(1, 100), fr(1, 20), fr(1, 3), int(2)] {
        for k in [fr(1, 2), int(1), int(2), int(3)] {
            for c in [fr(1, 100), fr(1, 40), fr(1, 5), int(1), int(3)] {
                let (beta, rho) = (&r / (&k + &c), &r * &c / (&k + &c));
                assert!(&k * &beta + &rho == r);
                assert!(&c * &beta == rho && rho.is_positive());
                for shift in -8..=8i64 {
                    let b = &beta + fr(shift, 10);
                    assert!((&r - &k * &b).min(&c * &b) <= rho);
                    optimality += 1;
                }
                cases += 1;
            }
        }
        assert!(&r * fr(1, 40) / (int(2) + fr(1, 40)) == &r / int(81));
        explicit.push(Explicit { r: r.to_string(), conditional_c: "1/40", rho: (&r / int(81)).to_string() });
    }
    // Integer powers check balanced errors without floating-point roots.
    let mut powers = 0;
    for base in [2u32, 3, 5] {
        for p in 1..6u32 {
            for q in 1..6u32 {
                for r in 1..5u32 {
                    for j in 1..5u32 {
                        let big = BigInt::from(base).pow((2 * q + p) * j);
                        let v = BigInt::from(base).pow(q * r * j);
                        let rho_value = Fraction::new(1, BigInt::from(base).pow(p * r * j));
                        assert!(Fraction::new(&v * &v, big.pow(r)) == rho_value);
                        assert!(rho_value.pow(i64::from(q)) * Fraction::from_int(v).pow(i64::from(p)) == int(1));
                        powers += 1;
                    }
                }
            }
        }
    }
    Rates {
        rate_balances: cases,
        optimality_comparisons: optimality,
        integer_power_balances: powers,
        explicit_coefficient_checks: explicit,
    }
}

#[derive(Serialize)]
struct ModelChecks {
    two_atom_tail_comparisons: u64,
    interpretation: &'static str,
}

fn moment_model_checks() -> ModelChecks {
    // This law has a power tail and p_1 < 1. It is not a Collatz orbit.
    let mut cases = 0;
    for m in [2u32, 7, 31, 128] {
        for weight in [fr(1, 10), fr(1, 2), fr(9, 10)] {
            for rho in 1..4u32 {
                let k = BigInt::from(m).pow(rho);
                for h in 1..=2 * m {
                    let tail = if h < m { weight.clone() } else { int(0) };
                    assert!(tail <= Fraction::new(k.clone(), BigInt::from(h).pow(rho)));
                    cases += 1;
                }
                assert!(int(1) - &weight < int(1));
            }
        }
    }
    ModelChecks {
        two_atom_tail_comparisons: cases,
        interpretation: "probability laws only; not actual Collatz counterexamples",
    }
}

#[derive(Serialize)]
struct Finite {
    recurrences: Recurrences,
    rates: Rates,
    probability_model: ModelChecks,
}

#[derive(Serialize)]
struct FiniteSummary {
    recurrences: u64,
    rate_balances: u64,
    optimality_comparisons: u64,
    integer_power_balances: u64,
    explicit_coefficient_checks: Vec<Explicit>,
    two_atom_tail_comparisons: u64,
    interpretation: &'static str,
}

#[derive(Serialize)]
struct Report {
    verified_at_utc: String,
    status: &'static str,
    conjecture_status: &'static str,
    written_conclusion: &'static str,
    kernel: Kernel,
    authenticated_inputs: OrderedMap<Input>,
    finite_summary: FiniteSummary,
    not_verified: [&'static str; 5],
    external_rate_status: &'static str,
    commands: [&'static str; 1],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    finite_summary: &'a FiniteSummary,
    manifest_entries: usize,
    conjecture_status: &'static str,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads) = (None, 16i64);
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| panic!("{name} needs a value"));
        match name.as_str() {
            "--lean" => lean = Some(value()),
            "--threads" => threads = value().parse().expect("--threads needs an integer"),
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let inputs = authenticate_inputs();
    let kernel_record = kernel(&lean, threads);
    let finite = Finite {
        recurrences: recurrence_checks(),
        rates: rate_checks(),
        probability_model: moment_model_checks(),
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let files = [
        "docs/UNIFORM-MINIMUM-BOOTSTRAP.md", "lean/UniformMinimumBootstrap.lean", SELF_PATH,
        "results/uniform-minimum-bootstrap/axioms.txt", "results/uniform-minimum-bootstrap/finite-checks.json",
        "results/uniform-minimum-bootstrap/external-source-review.json", "docs/RECORD-MINIMUM-DESCENT.md",
        "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/PREDECESSOR-DENSITY-REVIEW.md",
        "results/record-minimum-transfer/verification.json", "results/natural-density/verification.json",
    ];
    let mut digests = OrderedMap::new();
    for file in files {
        digests.insert(file, sha(&root(file)));
    }
    let finite_summary = FiniteSummary {
        recurrences: finite.recurrences.checks,
        rate_balances: finite.rates.rate_balances,
        optimality_comparisons: finite.rates.optimality_comparisons,
        integer_power_balances: finite.rates.integer_power_balances,
        explicit_coefficient_checks: finite.rates.explicit_coefficient_checks.clone(),
        two_atom_tail_comparisons: finite.probability_model.two_atom_tail_comparisons,
        interpretation: finite.probability_model.interpretation,
    };
    let manifest_entries = digests.len();
    let roots = kernel_record.roots;
    let report = Report {
        verified_at_utc: utc_now(),
        status: "passed",
        conjecture_status: "unresolved",
        written_conclusion: "E(X,H) <= K X H^(-r*c/(2+c)) using the WRITTEN local passage stability",
        kernel: kernel_record,
        authenticated_inputs: inputs,
        finite_summary,
        not_verified: [
            "analytic passage stability",
            "real-variable bootstrap assembly",
            "external Nashida/Mazur/Shaik kernel closure",
            "the numerical value 1/40 for the LOCAL stability rate",
            "Collatz convergence or divergence",
        ],
        external_rate_status: "r/81 conditional on reviewed external recursion and conversion; not replayed",
        commands: ["cargo run --release --locked --bin verify-uniform-minimum-bootstrap -- --threads 16"],
        sha256: digests,
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    let summary = Summary {
        status: "passed",
        kernel_roots: roots,
        finite_summary: &report.finite_summary,
        manifest_entries,
        conjecture_status: "unresolved",
    };
    println!("{}", pretty(&summary));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_checks_count() {
        assert_eq!(recurrence_checks().checks, 5 * 3 * 513);
        let rates = rate_checks();
        assert_eq!((rates.rate_balances, rates.optimality_comparisons), (80, 1360));
        assert_eq!(rates.integer_power_balances, 1200);
        assert_eq!(moment_model_checks().two_atom_tail_comparisons, 3024);
    }

    #[test]
    fn axiom_lines() {
        let found = axiom_roots("'A.b' depends on axioms: [propext,\n Quot.sound]\n'A.c' does not depend on any axioms\n");
        assert_eq!(found[0], ("A.b".to_string(), "propext,\n Quot.sound".to_string()));
        assert_eq!(found[1], (String::from("A.c"), String::new()));
    }
}
