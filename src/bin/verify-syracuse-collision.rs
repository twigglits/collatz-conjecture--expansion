//! Kernel arithmetic and independent finite checks of the affine-pair recurrence: a fresh Lean
//! build and axiom audit of `lean/SyracuseCollision.lean`, then exact rational replays of the
//! pair recurrence, the alias identities, truncated trees and rotation shell means. No finite
//! computation here establishes a uniform collision bound or the Collatz conjecture.
//!
//! Reproduces the output of the Python script `verify_syracuse_collision.py`, which it replaces.

#[path = "../syracuse_collision.rs"]
mod syracuse_collision;

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};
use syracuse_collision::{Frac, State, advance, forward_laws, overlap_functions, pow2, pow3};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/syracuse-collision";
const SOURCE: &str = "lean/SyracuseCollision.lean";
const SELF_PATH: &str = "src/bin/verify-syracuse-collision.rs";
const ROOTS: [&str; 19] = [
    "power_two_even", "exponent_margin", "advance_normalized", "advance_even",
    "power_split", "advance_coefficients", "normalized_cancellation",
    "advance_identity_predecessor", "advance_separated", "reach_separated",
    "rotation_separated", "rotation_never_identity", "alias_separated",
    "alias_congruence", "cube_lift", "power_three_minus_one", "rotation_alias_step",
    "rotation_reaches_alias", "reachable_alias_congruence",
];
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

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

/// An exact integer written as a JSON number.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.to_string().parse::<serde_json::Number>().unwrap().serialize(serializer)
    }
}

/// A state written as the list `[p, q, c]`.
struct Triple(u64, u64, BigInt);

impl Serialize for Triple {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        (self.0, self.1, Big(self.2.clone())).serialize(serializer)
    }
}

fn triple(s: &State) -> Triple {
    Triple(s.0, s.1, s.2.clone())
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

/// The text with the line ends that Python's text mode gives.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

/// Python's `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s, re.M)`.
fn axiom_roots(output: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < output.len() {
        let line = &output[at..];
        let next = line.find('\n').map_or(output.len(), |i| at + i + 1);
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
struct Kernel {
    version: String,
    roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: f64,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = fs::read_to_string(root(SOURCE)).unwrap();
    for token in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
        assert!(!source.contains(token), "{token}");
    }
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("syracuse-collision-");
        let olean = tmp.0.join("SyracuseCollision.olean");
        let build = Command::new(lean)
            .args(["-j", &threads.to_string(), "-o"])
            .arg(&olean)
            .arg(root(SOURCE))
            .current_dir(ROOT)
            .output()
            .expect("could not start lean");
        let both = text([build.stdout.clone(), build.stderr.clone()].concat());
        assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        let audit = tmp.0.join("Audit.lean");
        let body: String = ROOTS.iter().map(|name| format!("#print axioms SyracuseCollision.{name}\n")).collect();
        fs::write(&audit, format!("import SyracuseCollision\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env_clear()
            .env("LEAN_PATH", &tmp.0)
            .env("PATH", "/usr/bin:/bin")
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap().to_string();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _): &(String, Vec<String>)| *k == short) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((short, used)),
        }
    }
    let mut names: Vec<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    names.sort();
    let mut roots = ROOTS.to_vec();
    roots.sort();
    assert!(names == roots);
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        roots: ROOTS.len(),
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap(),
    }
}

fn separated(s: &State) -> bool {
    let (p, q, c) = s;
    *p.min(q) == 0 && (c % BigInt::from(2)).is_zero() && !(*p == 0 && *q == 0 && c.is_zero())
}

fn compatible(s: &State) -> bool {
    let (p, q, c) = s;
    let n: BigInt = pow2(*q) + c - pow2(*p);
    (n % BigInt::from(3)).is_zero()
}

/// A `usize` as a `u64`.
fn big(n: usize) -> u64 {
    u64::try_from(n).expect("fits")
}

fn state(p: u64, q: u64, c: impl Into<BigInt>) -> State {
    (p, q, c.into())
}

#[derive(Serialize)]
struct Recurrence {
    level: usize,
    state: Triple,
    overlap: String,
}

#[derive(Serialize)]
struct Alias {
    level: usize,
    state: Triple,
    overlap: String,
    lower_bound: String,
}

#[derive(Serialize)]
struct Reachable {
    level: usize,
    branch_a: u64,
    branch_b: u64,
    offset_bit_length: u64,
    overlap: String,
    entry_weight: String,
}

#[derive(Serialize)]
struct Tree {
    rotation: u64,
    depth: usize,
    states: usize,
    truncated_lower_bound: String,
}

#[derive(Serialize)]
struct Shell {
    level: usize,
    valuation: usize,
    mean: String,
}

#[derive(Serialize)]
struct Finite {
    law_levels: usize,
    exact_recurrences: Vec<Recurrence>,
    branch_substitution_checks: u64,
    alias_checks: Vec<Alias>,
    reachable_aliases: Vec<Reachable>,
    power_lift_modular_checks: u64,
    truncated_tree_edges: u64,
    truncated_trees: Vec<Tree>,
    rotation_shell_means: Vec<Shell>,
}

fn finite_checks(laws: &[Vec<Frac>]) -> Finite {
    let mut pair = overlap_functions(laws);
    let energy: Vec<Frac> = laws
        .iter()
        .enumerate()
        .map(|(n, law)| {
            Frac::int(pow3(big(n))) * Frac::sum(law.iter().map(|m| m.clone() * m.clone()))
        })
        .collect();
    let mut recurrence_rows = Vec::new();
    let mut coefficient_checks = 0u64;
    for n in 1..=4.min(laws.len() - 1) {
        let period = 2 * 3u64.pow(u32::try_from(n - 1).unwrap());
        let mut states = vec![state(0, 0, 0), state(0, 2, 0), state(0, 1, -1)];
        if n <= 3 {
            states.extend([2u64, 3, 4].map(|e| state(0, 2 * e, 0)));
            states.push(state(0, 1, pow3(big(n) + 1) - 1));
            states.extend([state(1, 0, 2), state(0, 0, 6), state(0, 1, 0)]);
        }
        for s in states {
            if !compatible(&s) {
                assert!(pair(n, &s).is_zero());
                continue;
            }
            let mut total = Frac::int(0);
            for a in 1..=period {
                for b in 1..=period {
                    let child = advance(&s, a, b);
                    total = total + Frac::int(pow2(2 * period - a - b)) * pair(n - 1, &child);
                    if separated(&s) {
                        assert!(separated(&child));
                    }
                    // Independent substitution into both real rational branches.
                    let (p, q, c) = (s.0, s.1, &s.2);
                    let h = (p + a).min(q + b);
                    let (u, v) = (7, -5);
                    let one = Frac::int(1);
                    let parent_residual = Frac::int(pow2(p))
                        * (one.clone() + Frac::new(BigInt::from(3 * v), pow2(b)))
                        - Frac::int(pow2(q)) * (one + Frac::new(BigInt::from(3 * u), pow2(a)))
                        - Frac::int(c.clone());
                    let child_residual = pow2(child.0) * v - pow2(child.1) * u - &child.2;
                    assert!(
                        parent_residual
                            == Frac::new(pow2(h) * 3, pow2(a + b)) * Frac::int(child_residual)
                    );
                    coefficient_checks += 1;
                }
            }
            let rhs = Frac::int(3) * total / Frac::int({ let d: BigInt = pow2(period) - BigInt::one(); &d * &d });
            assert!(rhs == pair(n, &s), "{n} {s:?}");
            recurrence_rows.push(Recurrence { level: n, state: triple(&s), overlap: rhs.to_string() });
        }
    }
    let mut alias_rows = Vec::new();
    let mut reachable_rows = Vec::new();
    for n in 1..laws.len() {
        let alias = state(0, 1, pow3(big(n) + 1) - 1);
        let resonant = state(0, 1, -1);
        assert!(separated(&alias));
        let value = pair(n, &alias);
        assert!(value == pair(n, &resonant));
        assert!(value == (Frac::int(5) * energy[n].clone() - Frac::int(3) * energy[n - 1].clone()) / Frac::int(4));
        let lower = energy[n - 1].clone() / Frac::int(2);
        assert!(value >= lower);
        alias_rows.push(Alias {
            level: n,
            state: triple(&alias),
            overlap: value.to_string(),
            lower_bound: lower.to_string(),
        });
        let b = 3u64.pow(u32::try_from(n).unwrap());
        let child = advance(&state(0, 2, 0), b + 1, b);
        assert!(child == state(0, 1, pow2(b)) && separated(&child));
        let shifted: BigInt = &child.2 + BigInt::one();
        assert!((shifted % pow3(big(n) + 1)).is_zero());
        assert!(pair(n, &child) == value);
        let entry_weight = Frac::new(BigInt::from(3), pow2(2 * b + 1));
        if n + 1 < laws.len() {
            assert!(entry_weight.clone() * value.clone() <= pair(n + 1, &state(0, 2, 0)));
        }
        reachable_rows.push(Reachable {
            level: n,
            branch_a: b + 1,
            branch_b: b,
            offset_bit_length: child.2.bits(),
            overlap: value.to_string(),
            entry_weight: entry_weight.to_string(),
        });
    }
    for n in 0..129u64 {
        let modulus = BigUint::from(3u32).pow(u32::try_from(n + 1).unwrap());
        let exponent = BigUint::from(3u32).pow(u32::try_from(n).unwrap());
        assert!(BigUint::from(2u32).modpow(&exponent, &modulus) == &modulus - BigUint::one());
    }

    // No asymptotic claim: an exhaustive truncated tree supplies only lower bounds.
    let mut tree_rows = Vec::new();
    let mut tree_edges = 0u64;
    for e in 1..=3u64 {
        let mut frontier: BTreeMap<State, Frac> = BTreeMap::from([(state(0, 2 * e, 0), Frac::int(1))]);
        for depth in 1..=5 {
            let mut next: BTreeMap<State, Frac> = BTreeMap::new();
            for (s, mass) in &frontier {
                assert!(separated(s) && compatible(s));
                for a in 1..=4u64 {
                    for b in 1..=4u64 {
                        let child = advance(s, a, b);
                        assert!(separated(&child));
                        tree_edges += 1;
                        if compatible(&child) {
                            let add = mass.clone() * Frac::new(BigInt::from(3), pow2(a + b));
                            let slot = next.entry(child).or_insert_with(|| Frac::int(0));
                            *slot = slot.clone() + add;
                        }
                    }
                }
            }
            frontier = next;
            let lower = Frac::sum(frontier.values().cloned());
            assert!(lower <= pair(depth, &state(0, 2 * e, 0)));
            tree_rows.push(Tree {
                rotation: e,
                depth,
                states: frontier.len(),
                truncated_lower_bound: lower.to_string(),
            });
        }
    }

    // The rotation x -> 4x+1 is a single cycle at each finite level.
    let mut shell_rows = Vec::new();
    for n in 1..=4.min(laws.len() - 1) {
        let q = 3usize.pow(u32::try_from(n).unwrap());
        let (mut position, mut orbit) = (0usize, Vec::new());
        for _ in 0..q {
            orbit.push(position);
            position = (4 * position + 1) % q;
        }
        let mut distinct = orbit.clone();
        distinct.sort();
        distinct.dedup();
        assert!(position == 0 && distinct.len() == q);
        let rho: Vec<Frac> = orbit.iter().map(|&x| Frac::int(big(q)) * laws[n][x].clone()).collect();
        let correlations: Vec<Frac> = (0..q)
            .map(|d| {
                Frac::sum((0..q).map(|i| rho[i].clone() * rho[(i + d) % q].clone())) / Frac::int(big(q))
            })
            .collect();
        for k in 0..n {
            let (low, high) = (3usize.pow(u32::try_from(k).unwrap()), 3usize.pow(u32::try_from(k + 1).unwrap()));
            let shell: Vec<usize> = (0..q).filter(|d| d % low == 0 && d % high != 0).collect();
            let mean = Frac::sum(shell.iter().map(|&d| correlations[d].clone())) / Frac::int(big(shell.len()));
            assert!(mean == (Frac::int(3) * energy[k].clone() - energy[k + 1].clone()) / Frac::int(2));
            shell_rows.push(Shell { level: n, valuation: k, mean: mean.to_string() });
        }
    }
    Finite {
        law_levels: laws.len() - 1,
        exact_recurrences: recurrence_rows,
        branch_substitution_checks: coefficient_checks,
        alias_checks: alias_rows,
        reachable_aliases: reachable_rows,
        power_lift_modular_checks: 129,
        truncated_tree_edges: tree_edges,
        truncated_trees: tree_rows,
        rotation_shell_means: shell_rows,
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    parent_verified_at_utc: String,
    kernel: Kernel,
    finite: Finite,
    sha256: Ordered<String>,
    verified_at_utc: String,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    exact_recurrences: usize,
    branch_substitution_checks: u64,
    truncated_tree_edges: u64,
    record: String,
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

fn main() {
    let (mut lean, mut threads) = (None, 16i64);
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--lean" {
            lean = Some(args.next().expect("--lean needs a value"));
        } else if let Some(v) = arg.strip_prefix("--lean=") {
            lean = Some(v.to_string());
        } else if arg == "--threads" {
            threads = args.next().expect("--threads needs a value").parse().expect("--threads needs an integer");
        } else if let Some(v) = arg.strip_prefix("--threads=") {
            threads = v.parse().expect("--threads needs an integer");
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    let pin = fs::read_to_string(root("lean-toolchain")).unwrap().trim().replace('/', "--").replace(':', "---");
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/{pin}/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let parent: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root("results/profinite-ergodicity/verification.json")).unwrap())
            .unwrap();
    assert!(parent["status"] == "passed");
    assert!(digest(&root("src/bin/verify-profinite-ergodicity.rs")) == parent["script_sha256"].as_str().unwrap());
    assert!(
        digest(&root(parent["lean"]["source"].as_str().unwrap()))
            == parent["lean"]["source_sha256"].as_str().unwrap()
    );
    let parent_verified = parent["verified_at_utc"].as_str().unwrap().to_string();
    let kernel = kernel(&lean, threads);
    let finite = finite_checks(&forward_laws(5));
    let paths = [
        SOURCE, SELF_PATH, "docs/PROFINITE-ERGODICITY.md", "lean/ProfiniteErgodicity.lean",
        "src/bin/verify-profinite-ergodicity.rs", "results/profinite-ergodicity/verification.json",
        "results/syracuse-collision/axioms.txt",
    ];
    let sha256 = Ordered(paths.iter().map(|p| (p.to_string(), digest(&root(p)))).collect());
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel: normalized pair arithmetic only. Python: exact finite rational identities. \
                The written pair recurrence and unbounded-family consequence are not kernel proofs. \
                No uniform collision bound is established.",
        parent_verified_at_utc: parent_verified,
        kernel,
        finite,
        sha256,
        verified_at_utc: utc_now(),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: report.status,
            kernel_roots: ROOTS.len(),
            exact_recurrences: report.finite.exact_recurrences.len(),
            branch_substitution_checks: report.finite.branch_substitution_checks,
            truncated_tree_edges: report.finite.truncated_tree_edges,
            record: root(OUT).join("verification.json").to_str().unwrap().to_string(),
        })
    );
}
