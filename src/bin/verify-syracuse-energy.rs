//! Arithmetic supporting the unrestricted quadratic energy bound: a fresh Lean build and axiom
//! audit of `lean/SyracuseEnergy.lean`, then exact rational replays of the word counts, the moment
//! jets and the energies of the forward laws. The all-depth bound and the Lp interpolation are
//! written mathematics, and no assertion here proves the Collatz conjecture.
//!
//! Reproduces the output of the Python script `verify_syracuse_energy.py`, which it replaces.

#[path = "../syracuse_collision.rs"]
mod syracuse_collision;

use collatz_search::python_float::{PyFloat, quotient, round};
use num_bigint::BigInt;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};
use syracuse_collision::{Frac, State, forward_laws, overlap_functions, pow2, pow3};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/syracuse-energy";
const SOURCE: &str = "lean/SyracuseEnergy.lean";
const SELF_PATH: &str = "src/bin/verify-syracuse-energy.rs";
const SHARED_PATH: &str = "src/syracuse_collision.rs";
const ROOTS: [&str; 12] = [
    "power_three_odd", "numerator_odd", "odd_power_cancellation",
    "fixed_total_injective", "append_outer", "quotient_injective",
    "ranked_square_bound", "moment_q_step", "moment_m_step", "moment_s_step",
    "energy_polynomial", "quadratic_coefficient_bound",
];
const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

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
    roots: usize,
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    elapsed_seconds: PyFloat,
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
        let tmp = TempDir::new("syracuse-energy-");
        let olean = tmp.0.join("SyracuseEnergy.olean");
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
        let body: String = ROOTS.iter().map(|name| format!("#print axioms SyracuseEnergy.{name}\n")).collect();
        fs::write(&audit, format!("import SyracuseEnergy\n{body}")).unwrap();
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
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// The compositions of `total` into `n` positive parts, in lexicographic order.
fn compositions(total: u64, n: u64) -> Vec<Vec<u64>> {
    if n == 1 {
        return if total >= 1 { vec![vec![total]] } else { vec![] };
    }
    let mut out = Vec::new();
    for a in 1..=(total + 1 - n) {
        for rest in compositions(total - a, n - 1) {
            let mut word = vec![a];
            word.extend(rest);
            out.push(word);
        }
    }
    out
}

/// Direct closed sum in outermost-first order, independent of Lean recursion.
fn numerator(word: &[u64]) -> u128 {
    let mut sum = 0u128;
    for j in 0..word.len() {
        let tail: u64 = word[j + 1..].iter().sum();
        let term = 3u128.pow(u32::try_from(j).unwrap()).checked_mul(1u128 << tail).expect("no overflow");
        sum = sum.checked_add(term).expect("no overflow");
    }
    sum
}

#[derive(Serialize)]
struct Counts {
    words: u64,
    fixed_total_groups: u64,
    nonempty_fibres: u64,
    quotient_rank_bounds: u64,
    truncated_energy_bounds: u64,
}

#[derive(Serialize)]
struct DepthRow {
    depth: u64,
    max_total: u64,
    retained_mass: String,
    truncated_energy: String,
    truncated_moment: String,
}

#[derive(Serialize)]
struct Words {
    counts: Counts,
    rows: Vec<DepthRow>,
}

fn word_checks() -> Words {
    let (max_depth, max_total) = (6u64, 18u64);
    let mut counts = Counts {
        words: 0, fixed_total_groups: 0, nonempty_fibres: 0, quotient_rank_bounds: 0, truncated_energy_bounds: 0,
    };
    let mut rows = Vec::new();
    for n in 1..=max_depth {
        let modulus = 3u128.pow(u32::try_from(n).unwrap());
        let mut masses = vec![Frac::int(0); usize::try_from(modulus).unwrap()];
        let mut weighted_moment = Frac::int(0);
        let mut energy = Frac::int(0);
        for total in n..=max_total {
            let mut fibres: BTreeMap<u128, Vec<u128>> = BTreeMap::new();
            let mut seen = HashSet::new();
            // The inverse of 2^total modulo the odd modulus.
            let half = (modulus + 1) / 2;
            let mut inv = 1u128;
            for _ in 0..total {
                inv = inv * half % modulus;
            }
            for w in compositions(total, n) {
                let b = numerator(&w);
                assert!(b % 2 == 1 && seen.insert(b));
                // Also evaluate the rational affine composition directly.
                let mut value = Frac::int(0);
                for &a in w.iter().rev() {
                    value = (Frac::int(3) * value + Frac::int(1)) / Frac::int(pow2(a));
                }
                assert!(value == Frac::new(BigInt::from(b), pow2(total)));
                let mut longer = vec![7u64];
                longer.extend(&w);
                assert!(numerator(&longer) == (1u128 << total) + 3 * b);
                fibres.entry(b * inv % modulus).or_default().push(b);
                counts.words += 1;
            }
            counts.fixed_total_groups += 1;
            for (r, bs) in &fibres {
                let m = u128::try_from(bs.len()).unwrap();
                let mut quotients: Vec<u128> = bs.iter().map(|b| b / modulus).collect();
                quotients.sort();
                let (qsum, bsum): (u128, u128) = (quotients.iter().sum(), bs.iter().sum());
                let mut distinct = quotients.clone();
                distinct.dedup();
                assert!(distinct.len() == bs.len());
                assert!(quotients.iter().enumerate().all(|(j, &q)| u128::try_from(j).unwrap() <= q));
                assert!(m * m <= m + 2 * qsum);
                assert!(modulus * m * m <= modulus * m + 2 * bsum);
                let slot = usize::try_from(*r).unwrap();
                masses[slot] = masses[slot].clone() + Frac::new(BigInt::from(m), pow2(total));
                weighted_moment = weighted_moment
                    + Frac::int(total * (total + 1))
                        * Frac::new(BigInt::from(modulus * m + 2 * bsum), pow2(2 * total));
                counts.nonempty_fibres += 1;
                counts.quotient_rank_bounds += 1;
            }
            energy = Frac::int(modulus) * Frac::sum(masses.iter().map(|m| m.clone() * m.clone()));
            let telescoping_mass = Frac::new(1.into(), n.into()) - Frac::new(1.into(), (total + 1).into());
            assert!(energy <= telescoping_mass * weighted_moment.clone());
            assert!(weighted_moment <= Frac::new((n * (152 * n * n + 240 * n + 88)).into(), 81.into()));
            counts.truncated_energy_bounds += 1;
        }
        rows.push(DepthRow {
            depth: n,
            max_total,
            retained_mass: Frac::sum(masses.iter().cloned()).to_string(),
            truncated_energy: energy.to_string(),
            truncated_moment: weighted_moment.to_string(),
        });
    }
    Words { counts, rows }
}

type Jet = [Frac; 3];

/// Taylor coefficients through degree two; exact rational arithmetic.
fn muljet(a: &Jet, b: &Jet) -> Jet {
    std::array::from_fn(|k| Frac::sum((0..=k).map(|j| a[j].clone() * b[k - j].clone())))
}

fn powjet(a: &Jet, n: u64) -> Jet {
    let mut out: Jet = [Frac::int(1), Frac::int(0), Frac::int(0)];
    for _ in 0..n {
        out = muljet(&out, a);
    }
    out
}

fn ratio(n: i64, d: i64) -> Frac {
    Frac::new(n.into(), d.into())
}

#[derive(Serialize)]
struct MomentRow {
    depth: i64,
    #[serde(rename = "A_Aplus1_1plus2y")]
    mixed: String,
}

#[derive(Serialize)]
struct Moments {
    generating_function_depths: usize,
    rows: Vec<MomentRow>,
}

fn moment_checks() -> Moments {
    // G_t(z)=3z/(4-z), G_o(z)=z/(2-z). These are Taylor jets at z=1.
    let tilted: Jet = [Frac::int(1), ratio(4, 3), ratio(4, 9)];
    let original: Jet = [Frac::int(1), Frac::int(2), Frac::int(2)];
    let mut rows = Vec::new();
    for n in 0..33i64 {
        let un = u64::try_from(n).unwrap();
        let a = powjet(&tilted, un);
        // Exact generating function of E_t[z^A y], using a change of law
        // on each suffix, instead of the moment recurrences in the proof.
        let terms: Vec<Jet> =
            (0..un).map(|j| muljet(&powjet(&tilted, un - j), &powjet(&original, j))).collect();
        let h: Jet = std::array::from_fn(|k| Frac::sum(terms.iter().map(|t| t[k].clone())) / Frac::int(3));
        let two = Frac::int(2);
        assert!(a[1] == ratio(4 * n, 3));
        assert!(two.clone() * a[2].clone() + a[1].clone() == ratio(16 * n * n + 4 * n, 9));
        assert!(h[0] == ratio(n, 3));
        assert!(h[1] == ratio(5 * n * n - n, 9));
        assert!(two.clone() * h[2].clone() + h[1].clone() == ratio(76 * n * n * n + 3 * n * n - 19 * n, 81));
        let four = Frac::int(4);
        let mixed = two.clone() * a[2].clone()
            + two * a[1].clone()
            + four.clone() * h[2].clone()
            + four * h[1].clone();
        assert!(mixed == ratio(n * (152 * n * n + 240 * n + 88), 81));
        if n != 0 {
            assert!(mixed.clone() / Frac::int(n) <= ratio(160, 27) * Frac::int(n * n));
        }
        rows.push(MomentRow { depth: n, mixed: mixed.to_string() });
    }
    Moments { generating_function_depths: rows.len(), rows }
}

#[derive(Serialize)]
struct LawRow {
    depth: usize,
    energy: String,
    quadratic_bound: String,
    energy_decimal_illustration: PyFloat,
}

#[derive(Serialize)]
struct FullLaws {
    exact_levels: u64,
    affine_pair_comparisons: u64,
    rows: Vec<LawRow>,
}

fn energy_of(law: &[Frac], n: usize) -> Frac {
    Frac::int(pow3(u64::try_from(n).unwrap())) * Frac::sum(law.iter().map(|x| x.clone() * x.clone()))
}

fn full_law_checks() -> FullLaws {
    let laws = forward_laws(5);
    let mut pair = overlap_functions(&laws);
    let mut rows = Vec::new();
    let mut comparisons = 0u64;
    for (n, law) in laws.iter().enumerate() {
        let energy = energy_of(law, n);
        let nn = i64::try_from(n).unwrap();
        let bound = if n != 0 {
            let bound = ratio(152 * nn * nn + 240 * nn + 88, 81);
            assert!(energy <= bound && bound <= ratio(160, 27) * Frac::int(nn * nn));
            bound
        } else {
            Frac::int(1)
        };
        let mut slopes: Vec<(u64, u64)> = (0..7).map(|q| (0, q)).collect();
        slopes.extend((1..7).map(|p| (p, 0)));
        for (p, q) in slopes {
            for c in (-12i64..25 - 12).step_by(2) {
                let state: State = (p, q, BigInt::from(c));
                let value = pair(n, &state);
                assert!(Frac::int(0) <= value && value <= energy);
                comparisons += 1;
            }
        }
        let alias = pair(n, &(0, 1, pow2(3u64.pow(u32::try_from(n).unwrap()))));
        assert!(alias <= energy);
        if n != 0 {
            let previous = energy_of(&laws[n - 1], n - 1);
            assert!(alias == (Frac::int(5) * energy.clone() - Frac::int(3) * previous) / Frac::int(4));
        }
        rows.push(LawRow {
            depth: n,
            energy: energy.to_string(),
            quadratic_bound: bound.to_string(),
            energy_decimal_illustration: PyFloat(quotient(energy.numerator(), energy.denominator())),
        });
    }
    FullLaws { exact_levels: 5, affine_pair_comparisons: comparisons, rows }
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    parent_hashes_authenticated: usize,
    kernel: Kernel,
    words: Words,
    moments: Moments,
    full_laws: FullLaws,
    sha256: Ordered<String>,
    verified_at_utc: String,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    new_kernel_roots: usize,
    word_checks: &'a Counts,
    moment_depths: usize,
    pair_comparisons: u64,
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
        serde_json::from_str(&fs::read_to_string(root("results/syracuse-diagonal/verification.json")).unwrap())
            .unwrap();
    assert!(parent["status"] == "passed");
    let pinned = parent["sha256"].as_object().expect("sha256 is an object");
    for (path, expected) in pinned {
        assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
    }
    let kernel = kernel(&lean, threads);
    let words = word_checks();
    let moments = moment_checks();
    let full_laws = full_law_checks();
    let paths = [
        SOURCE, SELF_PATH, SHARED_PATH, "docs/PROFINITE-ERGODICITY.md",
        "results/syracuse-diagonal/verification.json", "results/syracuse-energy/external-source.json",
        "results/syracuse-energy/axioms.txt",
    ];
    let sha256 = Ordered(paths.iter().map(|p| (p.to_string(), digest(&root(p)))).collect());
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Kernel finite arithmetic and exact Python checks. The all-depth energy bound and \
                Lp interpolation are written; Lp uses Tao 1.14. No external Lean replay is claimed.",
        parent_hashes_authenticated: pinned.len(),
        kernel,
        words,
        moments,
        full_laws,
        sha256,
        verified_at_utc: utc_now(),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&report) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: report.status,
            new_kernel_roots: ROOTS.len(),
            word_checks: &report.words.counts,
            moment_depths: report.moments.generating_function_depths,
            pair_comparisons: report.full_laws.affine_pair_comparisons,
        })
    );
}
