//! Exact checks of the common-exponent resolvent and a weighted resonance family: a fresh Lean
//! build of `lean/SyracuseCollision.lean` and `lean/SyracuseDiagonal.lean` with an axiom audit, then
//! exact rational replays of the diagonal survival recursion, the tilted forward laws, the alias
//! identities, the Lambert-series bounds and the finite obstruction to using the Green function as
//! a full supersolution. Kernel scope is arithmetic only; no full collision bound, interval
//! convergence certificate or Collatz proof is asserted.
//!
//! Reproduces the output of the Python script `verify_syracuse_diagonal.py`, which it replaces.

#[path = "../syracuse_collision.rs"]
mod syracuse_collision;

use collatz_search::python_float::{PyFloat, quotient};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};
use syracuse_collision::{Frac, State, advance, pow2, pow3};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/syracuse-diagonal";
const ROOTS: [&str; 15] = [
    "diagonal_advance", "geom16_identity", "odd_weight_identity",
    "even_weight_identity", "parity_mass_bound", "two_even_mod_three",
    "two_odd_mod_three", "critical_parity", "critical_budget",
    "exact_power_three", "alternating_identity", "alternating_mod_three",
    "odd_power_factor", "exact_odd_power", "three_power_linear",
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
    sequential_builds: u64,
    new_roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("syracuse-diagonal-");
        for name in ["SyracuseCollision", "SyracuseDiagonal"] {
            let source = root(&format!("lean/{name}.lean"));
            let content = fs::read_to_string(&source).unwrap();
            for banned in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
                assert!(!content.contains(banned), "{banned}");
            }
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{name}.olean")))
                .arg(&source)
                .current_dir(ROOT)
                .env_clear()
                .env("LEAN_PATH", &tmp.0)
                .env("PATH", "/usr/bin:/bin")
                .output()
                .expect("could not start lean");
            let both = text([build.stdout.clone(), build.stderr.clone()].concat());
            assert!(build.status.code() == Some(0) && both.trim().is_empty(), "{both}");
        }
        let audit = tmp.0.join("Audit.lean");
        let body: String = ROOTS.iter().map(|name| format!("#print axioms SyracuseDiagonal.{name}\n")).collect();
        fs::write(&audit, format!("import SyracuseDiagonal\n{body}")).unwrap();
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
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let short = name.rsplit('.').next().unwrap().to_string();
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == short) {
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
    let elapsed = format!("{:.3}", start.elapsed().as_secs_f64()).parse::<f64>().unwrap();
    Kernel {
        version,
        sequential_builds: 2,
        new_roots: ROOTS.len(),
        axioms: Ordered(axioms),
        native_evaluation: false,
        elapsed_seconds: PyFloat(elapsed),
    }
}

/// `x mod m` in `0..m` for `m > 0`, as Python's `%`.
fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    let r = x % m;
    if r.is_negative() { r + m } else { r }
}

/// The exponent of 3 in a nonzero integer.
fn v3(x: &BigInt) -> u64 {
    assert!(!x.is_zero());
    let (mut x, mut k, three) = (x.abs(), 0, BigInt::from(3));
    while (&x % &three).is_zero() {
        x /= &three;
        k += 1;
    }
    k
}

/// Forward law of F_m for gaps with P(a)=3/4^a; all arithmetic exact.
fn tilted_forward(levels: u64) -> Vec<Vec<Frac>> {
    let mut laws = vec![vec![Frac::int(1)]];
    for m in 1..=levels {
        let q = usize::try_from(pow3(m)).unwrap();
        let period = 2 * 3u64.pow(u32::try_from(m - 1).unwrap());
        let weights: Vec<Frac> =
            (1..=period).map(|a| Frac::new(3 * pow2(2 * (period - a)), pow2(2 * period) - BigInt::one())).collect();
        let even = Frac::sum(weights.iter().step_by(2).cloned());
        let odd = Frac::sum(weights.iter().skip(1).step_by(2).cloned());
        assert!(even == Frac::new(4.into(), 1.into()) / Frac::int(5) && odd == Frac::new(1.into(), 5.into()));
        let mut law = vec![Frac::int(0); q];
        let half = (q + 1) / 2;
        for (x, mass) in laws[laws.len() - 1].iter().enumerate() {
            if mass.is_zero() {
                continue;
            }
            let mut y = 3 * x + 1;
            for weight in &weights {
                y = y * half % q;
                law[y] = law[y].clone() + mass.clone() * weight.clone();
            }
        }
        assert!(Frac::sum(law.iter().cloned()) == Frac::int(1));
        assert!(law.iter().enumerate().all(|(x, mass)| mass.is_positive() == (x % 3 != 0)));
        let bound = (0..m).fold(Frac::int(1), |a, _| a * Frac::new(4.into(), 5.into()));
        assert!(*law.iter().max().unwrap() <= bound);
        for (x, mass) in laws[laws.len() - 1].iter().enumerate() {
            assert!(Frac::sum(law.iter().skip(x).step_by(q / 3).cloned()) == *mass);
        }
        laws.push(law);
    }
    assert!(laws[1] == vec![Frac::int(0), Frac::new(1.into(), 5.into()), Frac::new(4.into(), 5.into())]);
    laws
}

/// Independent backward recursion D^j J_0, including exact infinite gap sums (memoized).
struct Diagonal {
    cache: HashMap<(u64, i64, i64), Frac>,
}

impl Diagonal {
    fn survival(&mut self, j: u64, delta: &BigInt, c: &BigInt) -> Frac {
        let modulus = pow3(j + 1);
        let small = |x: &BigInt| i64::try_from(modulo(x, &modulus)).expect("fits");
        self.reduced(j, small(delta), small(c))
    }

    fn reduced(&mut self, j: u64, delta: i64, c: i64) -> Frac {
        if (delta + c) % 3 != 0 {
            return Frac::int(0);
        }
        if j == 0 {
            return Frac::int(1);
        }
        if let Some(value) = self.cache.get(&(j, delta, c)) {
            return value.clone();
        }
        let modulus = 3i64.pow(u32::try_from(j + 1).unwrap());
        let (d, sub) = ((delta + c) / 3, modulus / 3);
        let period = 2 * 3u64.pow(u32::try_from(j - 1).unwrap());
        let den = pow2(2 * period) - BigInt::one();
        let (mut total, mut power) = (Frac::int(0), 1i64);
        for a in 1..=period {
            power = power * 2 % sub;
            let weight = Frac::new(3 * pow2(2 * (period - a)), den.clone());
            total = total + weight * self.reduced(j - 1, delta % sub, power * d % sub);
        }
        self.cache.insert((j, delta, c), total.clone());
        total
    }
}

fn formula_survival(j: u64, delta: &BigInt, c: &BigInt, laws: &[Vec<Frac>]) -> Frac {
    if delta.is_zero() {
        assert!(!c.is_zero());
        return Frac::int(u8::from(j < v3(c)));
    }
    let (r, v) = (v3(delta), v3(&(delta + c)));
    if v <= r {
        return Frac::int(u8::from(j < v));
    }
    if j < r {
        return Frac::int(1);
    }
    let m = j - r;
    let modulus = pow3(m);
    // Python's `-(delta + c) // 3 ** (r + 1)` is a floor division (here exact).
    let divisor = pow3(r + 1);
    let numerator = -(delta + c);
    let quotient = (&numerator - modulo(&numerator, &divisor)) / &divisor;
    let unit = modulo(&(delta / pow3(r)), &modulus);
    let inverse = if modulus.is_one() {
        BigInt::zero()
    } else {
        let phi = BigUint::from(2u32) * pow3(m - 1).to_biguint().unwrap();
        BigInt::from(unit.to_biguint().unwrap().modpow(&(phi - BigUint::one()), &modulus.to_biguint().unwrap()))
    };
    assert!((&unit * &inverse % &modulus).is_one() || modulus.is_one());
    let target = usize::try_from(modulo(&(quotient * inverse), &modulus)).expect("fits");
    laws[usize::try_from(m).unwrap()][target].clone()
}

fn budget(delta: &BigInt, c: &BigInt) -> u64 {
    if delta.is_zero() {
        return v3(c);
    }
    let (r, v) = (v3(delta), v3(&(delta + c)));
    if v <= r {
        v
    } else if v == r + 1 {
        r + 5
    } else {
        r + 1
    }
}

fn delta_of(s: &State) -> BigInt {
    pow2(s.1) - pow2(s.0)
}

fn green_prefix(diagonal: &mut Diagonal, n: u64, s: &State) -> Frac {
    Frac::sum((0..n).map(|j| diagonal.survival(j, &delta_of(s), &s.2)))
}

#[derive(Serialize)]
struct Counts {
    survival_formula: u64,
    finite_green_bound: u64,
    bellman_bound: u64,
}

#[derive(Serialize)]
struct AliasRow {
    n: u64,
    diagonal_cost_at_alias: u64,
    diagonal_cost_after_next_unequal_pair: u64,
}

#[derive(Serialize)]
struct Lambert {
    lower: String,
    upper: String,
    tail_bound: String,
    lower_decimal_illustration: PyFloat,
    upper_bound_3_over_250: bool,
    finite_double_count_cutoff: u64,
}

#[derive(Serialize)]
struct Exact {
    levels: usize,
    states: u64,
    checks: Counts,
    rotation_survival_checks: u64,
    identity_controls: usize,
    reachable_aliases: Vec<AliasRow>,
    odd_power_valuation_checks: u64,
    lambert_series: Lambert,
    full_operator_obstruction: String,
    tilted_max_masses: Vec<String>,
}

fn checks(laws: &[Vec<Frac>]) -> Exact {
    let mut diagonal = Diagonal { cache: HashMap::new() };
    let max_j = laws.len() - 1;
    let mut pairs = vec![(0u64, 0u64)];
    pairs.extend((1..9).map(|k| (0, k)));
    pairs.extend((1..9).map(|k| (k, 0)));
    let mut counts = Counts { survival_formula: 0, finite_green_bound: 0, bellman_bound: 0 };
    for (p, q) in pairs {
        let delta = pow2(q) - pow2(p);
        for c in (-32i64..=32).step_by(2) {
            let c = BigInt::from(c);
            if delta.is_zero() && c.is_zero() {
                continue;
            }
            let mut running = Frac::int(0);
            for j in 0..=max_j as u64 {
                let value = diagonal.survival(j, &delta, &c);
                assert!(value == formula_survival(j, &delta, &c, laws), "{p} {q} {c} {j}");
                counts.survival_formula += 1;
                running = running + value;
                assert!(running <= Frac::int(budget(&delta, &c)));
                counts.finite_green_bound += 1;
            }
            if !modulo(&(&delta + &c), &BigInt::from(3)).is_zero() {
                assert!(budget(&delta, &c) == 0);
                continue;
            }
            let expectation = if delta.is_zero() {
                Frac::int(i64::try_from(v3(&c)).unwrap() - 1)
            } else {
                let r = v3(&delta);
                let period = 2 * 3u64.pow(u32::try_from(r + 1).unwrap());
                let d = (&delta + &c) / 3;
                Frac::sum((1..=period).map(|a| {
                    Frac::new(3 * pow2(2 * (period - a)), pow2(2 * period) - BigInt::one())
                        * Frac::int(budget(&delta, &(pow2(a) * &d)))
                }))
            };
            assert!(Frac::int(1) + expectation <= Frac::int(budget(&delta, &c)));
            counts.bellman_bound += 1;
        }
    }

    // Initial rotations have a finite deterministic diagonal lifetime.
    let mut rotation_checks = 0;
    for e in 1..=128u64 {
        let delta = pow2(2 * e) - BigInt::one();
        for j in 0..=max_j as u64 {
            assert!(diagonal.survival(j, &delta, &BigInt::zero()) == Frac::int(u8::from(j < v3(&delta))));
            rotation_checks += 1;
        }
    }

    // The identity is deliberately excluded from the finite-Green theorem.
    for j in 0..=max_j as u64 {
        assert!(diagonal.survival(j, &BigInt::zero(), &BigInt::zero()) == Frac::int(1));
    }

    let mut alias_rows = Vec::new();
    for n in 1..=8u64 {
        let b = 3u64.pow(u32::try_from(n).unwrap());
        let alias = advance(&(0, 2, BigInt::zero()), b + 1, b);
        assert!(alias == (0, 1, pow2(b)));
        assert!(v3(&(pow2(b) + BigInt::one())) == n + 1 && budget(&BigInt::one(), &pow2(b)) == 1);
        for t in 1..=8u64 {
            let child = advance(&alias, t + 1, t);
            assert!(child.0 == 0 && child.1 == 0 && budget(&BigInt::zero(), &child.2) == n);
        }
        alias_rows.push(AliasRow { n, diagonal_cost_at_alias: 1, diagonal_cost_after_next_unequal_pair: n });
    }

    // Exact valuations and finite double counting behind the Lambert series.
    for b in (1..512u64).step_by(2) {
        assert!(v3(&(pow2(b) + BigInt::one())) == 1 + v3(&BigInt::from(b)));
    }
    let cutoff = 511u64;
    let direct = Frac::sum((1..=cutoff).step_by(2).map(|b| Frac::new(v3(&BigInt::from(b)).into(), pow2(2 * b))));
    let mut double = Frac::int(0);
    let mut k = 1;
    while pow3(k) <= BigInt::from(cutoff) {
        let start = u64::try_from(pow3(k)).unwrap();
        double = double
            + Frac::sum((start..=cutoff).step_by(usize::try_from(2 * start).unwrap()).map(|b| Frac::new(1.into(), pow2(2 * b))));
        k += 1;
    }
    assert!(direct == double);
    let three_quarters = Frac::new(3.into(), 4.into());
    let lower = three_quarters.clone()
        * Frac::sum((1..=2u64).map(|k| {
            let t = u64::try_from(pow3(k)).unwrap();
            Frac::new(pow2(2 * t), pow2(4 * t) - BigInt::one())
        }));
    let x = Frac::new(1.into(), pow2(2 * 27));
    let denominator = Frac::int(1) - x.clone() * x.clone();
    let tail = three_quarters.clone() * x / (denominator.clone() * denominator);
    let upper = lower.clone() + tail.clone();
    let cap = Frac::new(3.into(), 250.into());
    assert!(lower < three_quarters.clone() * direct.clone() && three_quarters * direct < upper && upper < cap);

    // A finite lower bound refutes using G itself as the full supersolution.
    let mut obstruction = Frac::int(0);
    for a in 1..=4u64 {
        for b in 1..=4u64 {
            let s = advance(&(0, 2, BigInt::zero()), a, b);
            obstruction = obstruction + Frac::new(3.into(), pow2(a + b)) * green_prefix(&mut diagonal, 3, &s);
        }
    }
    assert!(obstruction == Frac::new(67173.into(), 58240.into()) && obstruction > Frac::int(1));
    Exact {
        levels: max_j,
        states: 560,
        checks: counts,
        rotation_survival_checks: rotation_checks,
        identity_controls: max_j + 1,
        reachable_aliases: alias_rows,
        odd_power_valuation_checks: 256,
        lambert_series: Lambert {
            lower_decimal_illustration: PyFloat(quotient(lower.numerator(), lower.denominator())),
            lower: lower.to_string(),
            upper: upper.to_string(),
            tail_bound: tail.to_string(),
            upper_bound_3_over_250: true,
            finite_double_count_cutoff: cutoff,
        },
        full_operator_obstruction: obstruction.to_string(),
        tilted_max_masses: laws.iter().map(|law| law.iter().max().unwrap().to_string()).collect(),
    }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    parent_hashes_authenticated: usize,
    kernel: Kernel,
    exact: Exact,
    sha256: Ordered<String>,
    verified_at_utc: String,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    new_kernel_roots: usize,
    exact_checks: &'a Counts,
    weighted_family_upper: &'static str,
    full_operator_obstruction: &'a str,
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
        serde_json::from_str(&fs::read_to_string(root("results/syracuse-collision/verification.json")).unwrap())
            .unwrap();
    assert!(parent["status"] == "passed");
    let pinned = parent["sha256"].as_object().unwrap();
    for (path, expected) in pinned {
        assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
    }
    let kernel = kernel(&lean, threads);
    let exact = checks(&tilted_forward(5));
    let paths = [
        "lean/SyracuseDiagonal.lean", "src/bin/verify-syracuse-diagonal.rs", "lean/SyracuseCollision.lean",
        "src/syracuse_collision.rs", "docs/PROFINITE-ERGODICITY.md",
        "results/syracuse-collision/verification.json", "results/syracuse-diagonal/axioms.txt",
    ];
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel arithmetic and exact finite checks only. Infinite diagonal bounds and the \
                weighted family bound are written proofs; the full weighted collision estimate is open.",
        parent_hashes_authenticated: pinned.len(),
        kernel,
        exact,
        sha256: Ordered(paths.iter().map(|p| (p.to_string(), digest(&root(p)))).collect()),
        verified_at_utc: utc_now(),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: report.status,
            new_kernel_roots: ROOTS.len(),
            exact_checks: &report.exact.checks,
            weighted_family_upper: "3/250",
            full_operator_obstruction: &report.exact.full_operator_obstruction,
        })
    );
}
