//! Checks for docs/PROFINITE-ERGODICITY.md, in decreasing strength:
//!
//! 1. A fresh kernel build of lean/ProfiniteErgodicity.lean and a dependency audit of its theorem
//!    roots (finite and algebraic identities only).
//! 2. Exact rational arithmetic: the law of Tao's Syracuse variable modulo 3^m for small m, its
//!    marginal consistency, support and second moment; the law of the branch chain stopped after
//!    n odd letters (Lemma 3.1); the stationary law of the chain on finite quotients
//!    (Proposition 5.3); the critical diagonal identity; exact collision sums at fixed time.
//! 3. Exact integer counting identities for invariant labellings on finite windows
//!    (stopping-time residues for 3x+1, basins for 3x-1), and an exhaustive check of the horizon
//!    identity for starts below 2^16.
//! 4. Floating-point and statistical sanity checks, including level densities of tilted Syracuse
//!    laws. These illustrate the written theorems; they are not proofs and carry no asymptotic
//!    claim.
//!
//! Nothing here proves the measure-theoretic statements of the note, and nothing here proves the
//! Collatz conjecture.
//!
//! Reproduces the output of the Python script `verify_profinite_ergodicity.py`, which it
//! replaces. The exact parts (integers, rationals, counts, text, key order, layout) are identical.
//! The Python takes its floating-point sums, means, logarithms, powers and its FFT from numpy;
//! here they are plain `f64` loops in index order, so those values agree with numpy's within a
//! small tolerance (relative 1e-9, absolute 1e-12 near zero) and not always to the last bit.
//! Every element-wise array operation is done in the same order of IEEE operations as numpy's,
//! and `np.random.default_rng(20261120)` (PCG64 seeded by SeedSequence, Lemire's bounded
//! integers), which picks the starts that are checked by direct iteration, is reproduced exactly.

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_float::{PyFloat, repr, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::f64::consts::{FRAC_PI_2, TAU};
use std::fmt::Debug;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-profinite-ergodicity.rs";
const LEAN_SOURCE: &str = "lean/ProfiniteErgodicity.lean";
const RESULT_DIR: &str = "results/profinite-ergodicity";
const EXPECTED_COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const ROOTS: [&str; 22] = [
    "even_class", "odd_class", "parity_class", "even_preimage",
    "odd_preimage", "preimage_classification", "iter_class",
    "iter_residue", "iter_bound", "iter_horizon", "iter_least_residue",
    "low_digits_from_quotient", "syracuse_preimage_shift",
    "invariant_iter", "invariant_transport",
    "basin_invariant", "basin_transport", "predecessor_invariant",
    "branch_translation_integer", "branch_translation_modular",
    "words_length", "weightSum_eq",
];
const CLAIM_SCOPE: &str = "Kernel: finite arithmetic roots only. Exact: rational Syracuse laws, \
the stopped-chain and stationary laws, collision sums and integer counting identities on finite \
windows. Floating point and statistical: illustration only. The measure-theoretic theorems are \
written proofs depending on Tao's Proposition 1.14 (external, not replayed); they are not machine \
checked.";

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn sha256(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

// ------------------------------------------------------------------ the record as JSON

/// A JSON value as the Python record holds it; objects keep their insertion order.
enum J {
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    List(Vec<J>),
    Obj(OrderedMap<J>),
}

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            J::Int(v) => serializer.serialize_i64(*v),
            J::Float(v) => PyFloat(*v).serialize(serializer),
            J::Str(v) => serializer.serialize_str(v),
            J::Bool(v) => serializer.serialize_bool(*v),
            J::List(v) => v.serialize(serializer),
            J::Obj(v) => v.serialize(serializer),
        }
    }
}

fn obj(entries: Vec<(&str, J)>) -> J {
    let mut map = OrderedMap::new();
    for (key, value) in entries {
        map.insert(key, value);
    }
    J::Obj(map)
}

fn int<T: TryInto<i64>>(value: T) -> J
where
    T::Error: Debug,
{
    J::Int(value.try_into().expect("an integer that fits in i64"))
}

fn fl(value: f64) -> J {
    J::Float(value)
}

fn text_value(value: &str) -> J {
    J::Str(value.to_string())
}

fn float_list(values: &[f64]) -> J {
    J::List(values.iter().map(|&v| J::Float(v)).collect())
}

/// Python's `json.dumps(value, indent=2)`.
fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

// ------------------------------------------------------------------ small numeric helpers

fn pow3(n: usize) -> usize {
    3usize.checked_pow(u32::try_from(n).unwrap()).expect("no overflow")
}

/// An index or count as a float; all of them are below 2^32 here, so the conversion is exact.
fn f64_of(n: usize) -> f64 {
    f64::from(u32::try_from(n).expect("below 2^32"))
}

/// `Fraction(1, 2 ** a)`.
fn inv_pow2(a: usize) -> Fraction {
    Fraction::new(BigInt::one(), BigInt::one() << a)
}

fn frac(n: usize) -> Fraction {
    Fraction::from_int(BigInt::from(n))
}

/// Python's `pow(base, exponent, modulus)` for a non-negative exponent.
fn pow_mod(base: u128, mut exponent: u128, modulus: u128) -> u128 {
    let (mut result, mut base) = (1 % modulus, base % modulus);
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent >>= 1;
    }
    result
}

/// Python's `pow(2, -e, q)` for an odd modulus `q > 1`: the inverse of 2^e modulo q.
fn inv_pow2_mod(e: u128, q: u128) -> u128 {
    assert!(q > 1 && q % 2 == 1);
    pow_mod(q.div_ceil(2), e, q)
}

/// CPython's `sum()` of floats (3.12 and later): the first item exactly, then Neumaier's
/// compensated summation, the compensation added at the end.
fn python_sum(items: impl IntoIterator<Item = f64>) -> f64 {
    let mut items = items.into_iter();
    let Some(mut total) = items.next() else { return 0.0 };
    let mut compensation = 0.0;
    for x in items {
        let t = total + x;
        if total.abs() >= x.abs() {
            compensation += (total - t) + x;
        } else {
            compensation += (x - t) + total;
        }
        total = t;
    }
    if compensation != 0.0 && compensation.is_finite() {
        total += compensation;
    }
    total
}

/// `int(x)` for a non-negative float: truncation toward zero.
fn trunc(x: f64) -> usize {
    x.to_usize().expect("a non-negative float below 2^64")
}

/// `x.mean()` for a numpy float array: the sum, here in index order, divided by the length.
fn mean(values: impl IntoIterator<Item = f64>, length: usize) -> f64 {
    values.into_iter().fold(0.0, |total, x| total + x) / f64_of(length)
}

fn max_of(values: impl IntoIterator<Item = f64>) -> f64 {
    values.into_iter().reduce(f64::max).expect("a non-empty array")
}

fn min_of(values: impl IntoIterator<Item = f64>) -> f64 {
    values.into_iter().reduce(f64::min).expect("a non-empty array")
}

// ------------------------------------------------------------------ numpy's random generator

/// `np.random.default_rng(seed)` for an integer seed: the PCG64 bit generator (128-bit LCG with
/// the XSL-RR output), seeded through `SeedSequence(seed).generate_state(4, np.uint64)`.
struct Pcg64 {
    state: u128,
    increment: u128,
    buffered: Option<u32>,
}

const PCG_MULTIPLIER: u128 = (2549297995355413924u128 << 64) | 4865540595714422341u128;

fn low32(x: u64) -> u32 {
    u32::try_from(x & 0xffff_ffff).unwrap()
}

fn low64(x: u128) -> u64 {
    u64::try_from(x & u128::from(u64::MAX)).unwrap()
}

impl Pcg64 {
    fn new(seed: u64) -> Pcg64 {
        const INIT_A: u32 = 0x43b0_d7e5;
        const MULT_A: u32 = 0x931e_8875;
        const INIT_B: u32 = 0x8b51_f9dd;
        const MULT_B: u32 = 0x58f3_8ded;
        const MIX_MULT_L: u32 = 0xca01_f9dd;
        const MIX_MULT_R: u32 = 0x4973_f715;
        let hashmix = |value: u32, hash_const: &mut u32| {
            let mut value = value ^ *hash_const;
            *hash_const = hash_const.wrapping_mul(MULT_A);
            value = value.wrapping_mul(*hash_const);
            value ^ (value >> 16)
        };
        let mix = |x: u32, y: u32| {
            let result = MIX_MULT_L.wrapping_mul(x).wrapping_sub(MIX_MULT_R.wrapping_mul(y));
            result ^ (result >> 16)
        };
        // The seed as 32-bit words, least significant first.
        let mut entropy = Vec::new();
        let mut n = seed;
        if n == 0 {
            entropy.push(0);
        }
        while n > 0 {
            entropy.push(low32(n));
            n >>= 32;
        }
        let mut pool = [0u32; 4];
        let mut hash_const = INIT_A;
        for (i, word) in pool.iter_mut().enumerate() {
            *word = hashmix(entropy.get(i).copied().unwrap_or(0), &mut hash_const);
        }
        for source in 0..4 {
            for target in 0..4 {
                if source != target {
                    let hashed = hashmix(pool[source], &mut hash_const);
                    pool[target] = mix(pool[target], hashed);
                }
            }
        }
        for &word in entropy.iter().skip(4) {
            for target in 0..4 {
                let hashed = hashmix(word, &mut hash_const);
                pool[target] = mix(pool[target], hashed);
            }
        }
        let mut hash_const = INIT_B;
        let mut words = [0u32; 8];
        for (i, word) in words.iter_mut().enumerate() {
            let mut value = pool[i % 4] ^ hash_const;
            hash_const = hash_const.wrapping_mul(MULT_B);
            value = value.wrapping_mul(hash_const);
            *word = value ^ (value >> 16);
        }
        let state: Vec<u128> =
            (0..4).map(|i| u128::from(words[2 * i]) | (u128::from(words[2 * i + 1]) << 32)).collect();
        let (initial, sequence) = ((state[0] << 64) | state[1], (state[2] << 64) | state[3]);
        let mut generator = Pcg64 { state: 0, increment: (sequence << 1) | 1, buffered: None };
        generator.step();
        generator.state = generator.state.wrapping_add(initial);
        generator.step();
        generator
    }

    fn step(&mut self) {
        self.state = self.state.wrapping_mul(PCG_MULTIPLIER).wrapping_add(self.increment);
    }

    fn next_u64(&mut self) -> u64 {
        self.step();
        let rotation = u32::try_from(self.state >> 122).unwrap();
        (low64(self.state >> 64) ^ low64(self.state)).rotate_right(rotation)
    }

    /// The low half of a 64-bit output first, then the high half.
    fn next_u32(&mut self) -> u32 {
        if let Some(value) = self.buffered.take() {
            return value;
        }
        let next = self.next_u64();
        self.buffered = Some(low32(next >> 32));
        low32(next)
    }

    /// `Generator.integers(low, high, size)` with the default int64 type: Lemire's method on
    /// 32-bit outputs, since the range is below 2^32 here.
    fn integers(&mut self, low: i64, high: i64, size: usize) -> Vec<i64> {
        let range = u32::try_from(high - 1 - low).expect("a range below 2^32 - 1");
        assert!(range < u32::MAX);
        let excluded = u64::from(range) + 1;
        (0..size)
            .map(|_| {
                let mut product = u64::from(self.next_u32()) * excluded;
                let mut leftover = u64::from(low32(product));
                if leftover < excluded {
                    let threshold = u64::from(u32::MAX - range) % excluded;
                    while leftover < threshold {
                        product = u64::from(self.next_u32()) * excluded;
                        leftover = u64::from(low32(product));
                    }
                }
                low + i64::from(u32::try_from(product >> 32).unwrap())
            })
            .collect()
    }
}

// ------------------------------------------------------------------ Lean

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

/// `subprocess.run(command, text=True, stdout=PIPE, stderr=STDOUT)`: the exit code and the
/// output, with standard error merged into standard output through one pipe.
fn run_merged(mut command: Command) -> (Option<i32>, String) {
    let (mut reader, writer) = std::io::pipe().expect("could not create a pipe");
    command.stdout(writer.try_clone().expect("could not duplicate the pipe")).stderr(writer);
    let mut child = command.spawn().expect("could not start lean");
    drop(command);
    let mut bytes = Vec::new();
    reader.read_to_end(&mut bytes).expect("could not read the output of lean");
    let status = child.wait().expect("lean did not finish");
    (status.code(), text(bytes))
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

fn find_lean(explicit: Option<String>) -> String {
    if let Some(lean) = explicit
        && !lean.is_empty()
    {
        return lean;
    }
    let pin = fs::read_to_string(root("lean-toolchain")).unwrap().trim().to_string();
    let name = pin.replace('/', "--").replace(':', "---");
    let home = env::var("HOME").expect("HOME is not set");
    let candidate = Path::new(&home).join(".elan").join("toolchains").join(name).join("bin").join("lean");
    if candidate.exists() {
        return candidate.to_str().unwrap().to_string();
    }
    eprintln!("pinned Lean binary not found; pass --lean /path/to/lean");
    std::process::exit(1);
}

fn lean_checks(lean: &str, threads: i64) -> J {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success(), "lean --version failed");
    let version = text(version.stdout).trim().to_string();
    let toolchain = fs::read_to_string(root("lean-toolchain")).unwrap();
    let pin = toolchain.trim().rsplit(":v").next().unwrap().to_string();
    assert!(version.contains(&format!("version {pin},")), "{version}");
    assert!(version.contains(EXPECTED_COMMIT), "{version}");
    let (elapsed, report) = {
        let tmp = TempDir::new("collatz-profinite-");
        let olean = tmp.0.join("ProfiniteErgodicity.olean");
        let mut build = Command::new(lean);
        build.args(["-j", &threads.to_string(), "-o"]).arg(&olean).arg(root(LEAN_SOURCE)).current_dir(ROOT);
        let start = Instant::now();
        let (code, output) = run_merged(build);
        let elapsed = round(start.elapsed().as_secs_f64(), 3);
        assert!(code == Some(0) && output.trim().is_empty(), "{output}");
        let audit = tmp.0.join("Audit.lean");
        let body: String = ROOTS.iter().map(|r| format!("#print axioms ProfiniteErgodicity.{r}\n")).collect();
        fs::write(&audit, format!("import ProfiniteErgodicity\n{body}")).unwrap();
        let mut check = Command::new(lean);
        check.arg(&audit).current_dir(&tmp.0).env_clear().env("LEAN_PATH", &tmp.0).env("PATH", "/usr/bin:/bin");
        let (code, output) = run_merged(check);
        assert!(code == Some(0), "{output}");
        let mut report: Vec<(String, Vec<String>)> = Vec::new();
        for (name, axioms) in axiom_roots(&output) {
            let mut used: Vec<String> = axioms
                .replace('\n', " ")
                .split(',')
                .map(|a| a.trim().to_string())
                .filter(|a| !a.is_empty())
                .collect();
            used.sort();
            assert!(used.iter().all(|a| ALLOWED_AXIOMS.contains(&a.as_str())), "{name} {used:?}");
            let short = name.rsplit('.').next().unwrap().to_string();
            match report.iter().position(|(k, _)| *k == short) {
                Some(i) => report[i].1 = used,
                None => report.push((short, used)),
            }
        }
        let mut names: Vec<&str> = report.iter().map(|(k, _)| k.as_str()).collect();
        names.sort();
        let mut roots = ROOTS.to_vec();
        roots.sort();
        assert!(names == roots, "{names:?}");
        let source_text = fs::read_to_string(root(LEAN_SOURCE)).unwrap();
        for banned in ["sorry", "native_decide", "axiom ", "unsafe ", "admit"] {
            assert!(!source_text.contains(banned), "{banned}");
        }
        (elapsed, report)
    };
    let mut free: Vec<String> = report.iter().filter(|(_, a)| a.is_empty()).map(|(r, _)| r.clone()).collect();
    free.sort();
    let lean_name = Path::new(lean).file_name().unwrap().to_str().unwrap().to_string();
    let mut axioms = OrderedMap::new();
    for (name, used) in &report {
        axioms.insert(name, J::List(used.iter().map(|a| text_value(a)).collect()));
    }
    obj(vec![
        ("lean_version", J::Str(version)),
        ("source", text_value(LEAN_SOURCE)),
        ("source_sha256", J::Str(sha256(&root(LEAN_SOURCE)))),
        (
            "compile_command",
            J::List(
                [lean_name.as_str(), "-j", &threads.to_string(), "-o", "<tmp>/ProfiniteErgodicity.olean", LEAN_SOURCE]
                    .iter()
                    .map(|s| text_value(s))
                    .collect(),
            ),
        ),
        ("elapsed_seconds", fl(elapsed)),
        ("theorem_roots", int(report.len())),
        ("axioms_by_root", J::Obj(axioms)),
        ("axiom_free_roots", J::List(free.iter().map(|s| text_value(s)).collect())),
        ("native_evaluation", J::Bool(false)),
    ])
}

// ------------------------------------------------------------------ exact Syracuse laws

type Law = BTreeMap<usize, Fraction>;

/// Exact laws of Syrac(Z/3^m Z), m = 1..max_m, by Tao's Lemma 1.12.
fn syracuse_exact(max_m: usize) -> Vec<Law> {
    let mut laws: Vec<Law> = vec![Law::from([(0, Fraction::one())])];
    for n in 0..max_m {
        let prev = &laws[n];
        let (mod_prev, modulus) = (pow3(n), pow3(n + 1));
        let period = 2 * pow3(n);
        let inverses: Vec<Fraction> = (0..=period).map(inv_pow2).collect();
        let norm = Fraction::one() - &inverses[period];
        let mut law = Law::new();
        for x in 0..modulus {
            if x % 3 == 0 {
                continue;
            }
            let (mut total, mut power) = (Fraction::zero(), 1usize);
            for inverse in inverses.iter().skip(1) {
                power = (2 * power) % (3 * modulus); // 2^a modulo 3^(n+2)
                let value = power.checked_mul(x).expect("no overflow");
                if value % 3 == 1 {
                    let y = ((value - 1) / 3) % mod_prev;
                    if let Some(p) = prev.get(&y)
                        && !p.is_zero()
                    {
                        total += p * inverse; // p * Fraction(1, 2 ** a)
                    }
                }
            }
            if !total.is_zero() {
                law.insert(x, &total / &norm);
            }
        }
        laws.push(law);
    }
    laws
}

struct ExactLevel {
    squared: f64,
    max_density: f64,
}

fn syracuse_exact_checks(max_m: usize) -> (Vec<Law>, Vec<ExactLevel>, J) {
    let laws = syracuse_exact(max_m);
    let (mut rows, mut levels, mut marginal_checks) = (Vec::new(), Vec::new(), 0usize);
    for m in 1..=max_m {
        let (law, modulus) = (&laws[m], pow3(m));
        assert!(law.values().sum::<Fraction>() == Fraction::one());
        // support: every residue prime to three, and nothing else
        assert!(law.keys().copied().collect::<Vec<_>>() == (0..modulus).filter(|x| x % 3 != 0).collect::<Vec<_>>());
        assert!(law.values().all(Fraction::is_positive));
        // marginal consistency (Tao (1.22)): exact for every lower level
        for k in 1..m {
            let mut sub = Law::new();
            for (x, p) in law {
                *sub.entry(x % pow3(k)).or_insert_with(Fraction::zero) += p;
            }
            assert!(sub == laws[k]);
            marginal_checks += 1;
        }
        let second = frac(modulus) * law.values().map(|p| p * p).sum::<Fraction>();
        let peak = law.values().max().unwrap() * frac(modulus);
        let low = law.values().min().unwrap() * frac(modulus);
        levels.push(ExactLevel { squared: second.to_f64(), max_density: peak.to_f64() });
        rows.push(obj(vec![
            ("m", int(m)),
            ("squared_L2_norm", fl(second.to_f64())),
            ("max_density", fl(peak.to_f64())),
            ("min_density_on_units", fl(low.to_f64())),
        ]));
    }
    // the first level is explicit: residues 1 and 2 have masses 1/3 and 2/3
    assert!(laws[1] == Law::from([(1, Fraction::new(1, 3)), (2, Fraction::new(2, 3))]));
    let record = obj(vec![("levels", int(max_m)), ("marginal_checks", int(marginal_checks)), ("rows", J::List(rows))]);
    (laws, levels, record)
}

// ------------------------------------------------------------------ second moments (Proposition 2.4)

/// Exact check of Proposition 2.4 for every available level: with rho_n the level density and
/// theta(x) = 4x + 1, |rho_(n+1)|^2 - |rho_n|^2 = 2 sum_{d>=1} 4^-d <rho_n, rho_n o theta^d>.
/// The inner products are periodic in d with period 3^n. Returns the record and, per row, `n`
/// and the float of the first inner product.
fn second_moment_recursion(laws: &[Law]) -> (Vec<(usize, f64)>, J) {
    let (mut rows, mut overlaps) = (Vec::new(), Vec::new());
    for n in 0..laws.len() - 1 {
        let q = pow3(n);
        let rho: Vec<Fraction> = (0..q).map(|x| frac(q) * laws[n].get(&x).cloned().unwrap_or_else(Fraction::zero)).collect();
        let (mut index, mut weight, mut total, mut first) =
            ((0..q).collect::<Vec<_>>(), Fraction::one(), Fraction::zero(), Fraction::zero());
        for d in 1..=q {
            index = index.iter().map(|x| (4 * x + 1) % q).collect();
            weight /= frac(4);
            let inner = (0..q).map(|x| &rho[x] * &rho[index[x]]).sum::<Fraction>() / frac(q);
            if d == 1 {
                first = inner.clone();
            }
            total += &weight * &inner;
        }
        assert!(index == (0..q).collect::<Vec<_>>()); // theta has period 3^n modulo 3^n
        total /= Fraction::one() - Fraction::new(BigInt::one(), BigInt::one() << (2 * q));
        let increment = frac(3 * q) * laws[n + 1].values().map(|p| p * p).sum::<Fraction>()
            - frac(q) * laws[n].values().map(|p| p * p).sum::<Fraction>();
        assert!(increment == frac(2) * &total);
        overlaps.push((n, first.to_f64()));
        rows.push(obj(vec![
            ("n", int(n)),
            ("increment_of_squared_L2_norm", fl(increment.to_f64())),
            ("overlap_with_rotation", fl(first.to_f64())),
        ]));
    }
    let record = obj(vec![("levels_checked", int(rows.len())), ("rows", J::List(rows))]);
    (overlaps, record)
}

// ------------------------------------------------------------------ stopped chain (Lemma 3.1)

/// Exact law, modulo 3^n, of the branch chain stopped after n odd letters. The word is
/// 0^{b_1} 1 ... 0^{b_n} 1 with P(b=k) = 2^-(k+1). After n odd letters the residue modulo 3^n is
/// the affine offset alone. It must be the image under y -> (3y+1)/2 of the law of Syr_{n-1}.
fn stopped_chain_check(laws: &[Law], max_n: usize) -> J {
    let mut checked = 0;
    for n in 1..=max_n {
        let modulus = pow3(n);
        let half = modulus.div_ceil(2);
        let period = 2 * pow3(n - 1); // order of two modulo 3^n
        let norm = Fraction::one() - inv_pow2(period);
        let weights: Vec<Fraction> = (0..period).map(|b| inv_pow2(b + 1) / &norm).collect();
        let mut layer = Law::from([(0, Fraction::one())]);
        for _ in 0..n {
            let mut following = Law::new();
            for (&beta, mass) in &layer {
                let mut current = beta;
                for weight in &weights {
                    let image = ((3 * current + 1) * half) % modulus;
                    *following.entry(image).or_insert_with(Fraction::zero) += mass * weight;
                    current = (current * half) % modulus;
                }
            }
            layer = following;
        }
        let mut predicted = Law::new();
        for (&c, mass) in &laws[n - 1] {
            let image = ((3 * c + 1) * half) % modulus;
            *predicted.entry(image).or_insert_with(Fraction::zero) += mass;
        }
        assert!(layer == predicted, "{n}");
        assert!(layer.values().sum::<Fraction>() == Fraction::one());
        checked += layer.len();
    }
    obj(vec![("levels", int(max_n)), ("residue_masses_compared", int(checked))])
}

// ------------------------------------------------------------------ stationary law (Proposition 5.3)

/// Exact checks for the fixed-time branch chain on finite quotients.
/// (a) On Z/3^k the vector (1/2) sum_j 2^-j kappa(2^j u), with kappa the law of (3c+1)/2 for c
///     distributed as Syr_{k-1}, is stationary, has total mass one, and gives the classes 0, 1, 2
///     modulo three the masses 0, 1/3, 2/3.
/// (b) On Z/(3^k M) every state reaches a state (-1, z), and the states (-1, z) communicate. So
///     there is one recurrent class.
fn stationary_chain_check(laws: &[Law], max_k: usize) -> J {
    const MODULI: [usize; 5] = [1, 5, 7, 11, 35];
    let mut rows = Vec::new();
    for k in 1..=max_k {
        let modulus = pow3(k);
        let half = modulus.div_ceil(2);
        let period = 2 * pow3(k - 1);
        let mut kappa = Law::new();
        for (&c, mass) in &laws[k - 1] {
            let image = ((3 * c + 1) * half) % modulus;
            *kappa.entry(image).or_insert_with(Fraction::zero) += mass;
        }
        let norm = Fraction::one() - inv_pow2(period);
        let inverses: Vec<Fraction> = (0..period).map(inv_pow2).collect();
        let mut pi = Law::new();
        for u in 0..modulus {
            let (mut total, mut point) = (Fraction::zero(), u);
            for inverse in &inverses {
                if let Some(mass) = kappa.get(&point) {
                    total += mass * inverse;
                }
                point = (2 * point) % modulus;
            }
            if !total.is_zero() {
                pi.insert(u, total / (frac(2) * &norm));
            }
        }
        assert!(pi.values().sum::<Fraction>() == Fraction::one());
        let mut pushed = Law::new();
        for (&y, mass) in &pi {
            for image in [(y * half) % modulus, ((3 * y + 1) * half) % modulus] {
                *pushed.entry(image).or_insert_with(Fraction::zero) += mass / frac(2);
            }
        }
        assert!(pushed == pi, "{k}");
        let classes: Vec<Fraction> =
            (0..3).map(|r| pi.iter().filter(|(u, _)| *u % 3 == r).map(|(_, v)| v).sum::<Fraction>()).collect();
        assert!(classes == [Fraction::zero(), Fraction::new(1, 3), Fraction::new(2, 3)]);
        for m in MODULI {
            let full = modulus * m;
            let h = full.div_ceil(2);
            let images = |y: usize| [(y * h) % full, ((3 * y + 1) * h) % full];
            let targets: Vec<usize> = (0..full).filter(|y| (y + 1) % modulus == 0).collect();
            let mut back: Vec<Vec<usize>> = vec![Vec::new(); full];
            for y in 0..full {
                for image in images(y) {
                    back[image].push(y);
                }
            }
            let mut seen = vec![false; full];
            for &t in &targets {
                seen[t] = true;
            }
            let mut stack = targets.clone();
            while let Some(top) = stack.pop() {
                for &y in &back[top] {
                    if !seen[y] {
                        seen[y] = true;
                        stack.push(y);
                    }
                }
            }
            assert!(seen.iter().all(|&s| s), "{k} {m}");
            let start = *targets.iter().min().unwrap();
            let mut seen = vec![false; full];
            seen[start] = true;
            let mut stack = vec![start];
            while let Some(y) = stack.pop() {
                for image in images(y) {
                    if !seen[image] {
                        seen[image] = true;
                        stack.push(image);
                    }
                }
            }
            assert!(targets.iter().all(|&t| seen[t]), "{k} {m}");
        }
        rows.push(obj(vec![
            ("k", int(k)),
            ("support_size", int(pi.len())),
            ("masses_modulo_three", J::List(classes.iter().map(|c| J::Str(c.to_string())).collect())),
        ]));
    }
    obj(vec![
        ("levels", int(max_k)),
        ("moduli", J::List(MODULI.iter().map(|&m| int(m)).collect())),
        ("rows", J::List(rows)),
    ])
}

// ------------------------------------------------------------------ the horizon identity

/// Exhaustive check for every start a < 2^s, s <= max_s. With j odd steps and offset c (so that
/// 2^s T^s(a) = 3^j a + c): T^s(a) < 3^j, T^s(a) is the least residue of c 2^-s modulo 3^j, and for
/// 1 <= L <= max_l its residue modulo 2^L is -3^j floor(2^L z / 3^j) with z the least residue of
/// c 2^-(s+L) modulo 3^j.
fn horizon_identity_check(max_s: u32, max_l: u32) -> J {
    let mut cases = 0u64;
    for s in 1..=max_s {
        for a in 0..(1u128 << s) {
            let (mut x, mut j, mut c) = (a, 0u32, 0u128);
            for t in 0..s {
                if x & 1 == 1 {
                    (c, j, x) = (3 * c + (1 << t), j + 1, (3 * x + 1) >> 1);
                } else {
                    x >>= 1;
                }
            }
            let q = 3u128.pow(j);
            assert!(q * a + c == x << s);
            assert!(x < q);
            if q > 1 {
                assert!(x == (c * inv_pow2_mod(u128::from(s), q)) % q);
            }
            for width in 1..=max_l {
                let z = if q > 1 { (c * inv_pow2_mod(u128::from(s + width), q)) % q } else { 0 };
                let modulus = 1i128 << width;
                let left = (-i128::try_from(q * ((z << width) / q)).unwrap()).rem_euclid(modulus);
                assert!(left == i128::try_from(x).unwrap().rem_euclid(modulus));
                cases += 1;
            }
        }
    }
    obj(vec![("max_s", int(max_s)), ("max_L", int(max_l)), ("cases", int(cases))])
}

// ------------------------------------------------------------------ beyond the horizon (Proposition 8.1)

const POST_HORIZON_WIDTHS: [u32; 5] = [1, 2, 4, 6, 8];

/// Structure and exact laws behind Proposition 8.1. Structure, for every odd N < 2^bits and every
/// n with N < 2^(t+1), where t is the sum of the first n Syracuse valuations of N (so N is the least
/// non-negative integer with these valuations): Y = Syr^n(N) is odd, lies below 2 * 3^n and is
/// congruent to F_n modulo 3^n. Every tuple of total at most bits - 1 occurs exactly once.
/// Laws: the exact law, modulo 2^(L+1), of the odd lift below 2 * 3^n of Syrac(Z/3^n Z).
/// Returns the record and the floats of the total variations, per level.
fn post_horizon_check(laws: &[Law], bits: u32) -> (Vec<Vec<(u32, f64)>>, J) {
    let mut cases = 0u64;
    for start in (1..(1u128 << bits)).step_by(2) {
        let (mut x, mut t, mut n, mut exps) = (start, 0u32, 0u32, Vec::new());
        loop {
            let y = 3 * x + 1;
            let a = y.trailing_zeros();
            (x, t, n) = (y >> a, t + a, n + 1);
            exps.push(a);
            if t > bits - 1 {
                break;
            }
            if start < (1 << (t + 1)) {
                let q = 3u128.pow(n);
                assert!(x & 1 == 1 && x < 2 * q);
                let (mut tail, mut value) = (0u32, 0u128); // F_n = sum 3^(n-m) 2^-(a_m+..+a_n)
                for m in (1..=n).rev() {
                    tail += exps[usize::try_from(m - 1).unwrap()];
                    value += 3u128.pow(n - m) * inv_pow2_mod(u128::from(tail), q);
                }
                let q_signed = i128::try_from(q).unwrap();
                assert!((i128::try_from(x).unwrap() - i128::try_from(value).unwrap()).rem_euclid(q_signed) == 0);
                cases += 1;
            }
        }
    }
    assert!(cases == (1 << (bits - 1)) - 1); // compositions of 1 .. bits - 1
    let (mut rows, mut variations) = (Vec::new(), Vec::new());
    for (n, law) in laws.iter().enumerate().skip(1) {
        let q = pow3(n);
        let (mut post, mut level) = (Vec::new(), Vec::new());
        for width in POST_HORIZON_WIDTHS {
            let modulus = 1usize << (width + 1);
            let mut cls = Law::new();
            for (&x, mass) in law {
                let lift = if x & 1 == 1 { x } else { x + q };
                *cls.entry(lift % modulus).or_insert_with(Fraction::zero) += mass;
            }
            assert!(cls.keys().all(|r| r & 1 == 1) && cls.values().sum::<Fraction>() == Fraction::one());
            let target = inv_pow2(usize::try_from(width).unwrap());
            let tv = (1..modulus)
                .step_by(2)
                .map(|r| (cls.get(&r).cloned().unwrap_or_else(Fraction::zero) - &target).abs())
                .sum::<Fraction>()
                / frac(2);
            level.push((width, tv.to_f64()));
            post.push(obj(vec![("L", int(width)), ("total_variation", fl(tv.to_f64()))]));
        }
        variations.push(level);
        rows.push(obj(vec![("n", int(n)), ("post_horizon_residues", J::List(post))]));
    }
    let record = obj(vec![("bits", int(bits)), ("least_start_cases", int(cases)), ("rows", J::List(rows))]);
    (variations, record)
}

// ------------------------------------------------------------------ fixed-time chain, exact sums

fn comb(n: u128, k: u128) -> u128 {
    (0..k).fold(1u128, |c, i| c * (n - i) / (i + 1))
}

/// Exact squared L2 norm of the time-t density started from Haar. A word w with j odd letters
/// sends Z_3 onto the coset beta_w + 3^j Z_3. The squared norm is the sum over ordered pairs of
/// words of 4^-t 3^min(j,j') [beta_w = beta_w' mod 3^min(j,j')].
fn fixed_time_collisions(max_t: u32) -> J {
    let mut rows = Vec::new();
    for t in 1..=max_t {
        let mut cosets: HashMap<(u32, u128), u64> = HashMap::new(); // (j, beta mod 3^j) -> count
        for word in 0..(1u128 << t) {
            let (mut num, mut j) = (0u128, 0u32); // value = (3^j y + num) / 2^t
            for i in 0..t {
                if (word >> i) & 1 == 1 {
                    (num, j) = (3 * num + (1 << i), j + 1);
                }
            }
            let beta = if j > 0 {
                let m = 3u128.pow(j);
                (num * inv_pow2_mod(u128::from(t), m)) % m
            } else {
                0
            };
            *cosets.entry((j, beta)).or_insert(0) += 1;
        }
        let four_t = BigInt::one() << (2 * t);
        let diagonal_sum: u128 = (0..=u128::from(t)).map(|j| comb(u128::from(t), j) * 3u128.pow(u32::try_from(j).unwrap())).sum();
        let diagonal = Fraction::new(BigInt::from(diagonal_sum), four_t.clone());
        assert!(diagonal == Fraction::one()); // critical identity
        let mut by_level: BTreeMap<u32, HashMap<u128, u64>> = BTreeMap::new();
        for (&(j, beta), &count) in &cosets {
            by_level.entry(j).or_default().insert(beta, count);
        }
        let mut numerator = BigInt::zero();
        for (&j, level) in &by_level {
            let modulus = 3u128.pow(j);
            for (&jp, other) in &by_level {
                if jp < j {
                    continue;
                }
                let mut reduced: HashMap<u128, u64> = HashMap::new();
                for (&beta, &count) in other {
                    *reduced.entry(beta % modulus).or_insert(0) += count;
                }
                let matches: u128 =
                    level.iter().map(|(beta, &count)| u128::from(count) * u128::from(reduced.get(beta).copied().unwrap_or(0))).sum();
                let factor: u128 = if jp == j { 1 } else { 2 };
                numerator += BigInt::from(factor * matches * modulus);
            }
        }
        let total = Fraction::new(numerator, four_t);
        let mass = Fraction::new(BigInt::from(cosets.values().sum::<u64>()), BigInt::one() << t);
        assert!(mass == Fraction::one());
        rows.push(obj(vec![
            ("t", int(t)),
            ("squared_L2_norm", fl(total.to_f64())),
            ("diagonal_part", fl(diagonal.to_f64())),
        ]));
    }
    J::List(rows)
}

// ------------------------------------------------------------------ floating Syracuse law

const FRACTIONAL_EXPONENTS: [f64; 3] = [0.25, 0.5, 0.75];
const ROTATION_SHIFTS: [u32; 5] = [1, 2, 3, 9, 27]; // theta^e(x) = 4^e x + (4^e - 1)/3

struct FloatLevel {
    m: usize,
    mass: f64,
    relative_entropy: f64,
    squared: f64,
    overlap: f64,
    rotation_overlaps: Vec<f64>,
    fractional_moments: Vec<f64>,
    max_density: f64,
    min_density: f64,
    l1_previous: Option<f64>,
    post: Vec<(u32, f64, f64)>,
}

impl FloatLevel {
    fn json(&self) -> J {
        let mut rotations = OrderedMap::new();
        for (e, v) in ROTATION_SHIFTS.iter().zip(&self.rotation_overlaps) {
            rotations.insert(&e.to_string(), fl(*v));
        }
        let mut moments = OrderedMap::new();
        for (e, v) in FRACTIONAL_EXPONENTS.iter().zip(&self.fractional_moments) {
            moments.insert(&repr(*e), fl(*v));
        }
        let mut entries = vec![
            ("m", int(self.m)),
            ("mass", fl(self.mass)),
            ("relative_entropy", fl(self.relative_entropy)),
            ("squared_L2_norm", fl(self.squared)),
            ("overlap_with_rotation", fl(self.overlap)),
            ("rotation_overlaps", J::Obj(rotations)),
            ("fractional_moments", J::Obj(moments)),
            ("max_density", fl(self.max_density)),
            ("min_density_on_units", fl(self.min_density)),
        ];
        if let Some(l1) = self.l1_previous {
            entries.push(("L1_distance_to_previous_level", fl(l1)));
        }
        let post = self
            .post
            .iter()
            .map(|&(width, tv, deviation)| {
                obj(vec![("L", int(width)), ("total_variation", fl(tv)), ("max_relative_deviation", fl(deviation))])
            })
            .collect();
        entries.push(("post_horizon_residues", J::List(post)));
        obj(entries)
    }
}

/// Proposition 2.5 on the computed levels (floating point):
/// |rho_n|_(1+s)^(1+s) <= mu_s^n + sum_j mu_s^(n-j) Delta_j^s with mu_s = 3^s / (2^(1+s) - 1) and
/// Delta_j the increments of the squared L2 norm.
fn fractional_moment_bounds(floats: &[FloatLevel]) -> J {
    let norms: Vec<f64> = std::iter::once(1.0).chain(floats.iter().map(|row| row.squared)).collect();
    let delta: Vec<f64> = norms.windows(2).map(|w| w[1] - w[0]).collect();
    let mut rows = Vec::new();
    for (index, &e) in FRACTIONAL_EXPONENTS.iter().enumerate() {
        let mu = 3f64.powf(e) / (2f64.powf(1.0 + e) - 1.0);
        assert!(mu < 1.0);
        let mut bound = f64::NAN;
        for (n, row) in (1..).zip(floats) {
            bound = mu.powf(f64_of(n)) + python_sum((1..=n).map(|j| mu.powf(f64_of(n - j)) * delta[j - 1].powf(e)));
            assert!(row.fractional_moments[index] <= bound + 1e-9);
        }
        rows.push(obj(vec![
            ("s", fl(e)),
            ("mu_s", fl(mu)),
            ("last_level", int(floats.len())),
            ("moment_at_last_level", fl(floats.last().unwrap().fractional_moments[index])),
            ("bound_at_last_level", fl(bound)),
        ]));
    }
    J::List(rows)
}

/// Level densities of Syrac(Z/3^m Z) in floating point. Level m comes from level m - 1 by one
/// Syracuse step modulo 3^m (Tao's Lemma 1.12); the image law does not depend on the lift chosen
/// for the previous level. The sum over exponents is the fixed point of g(y) = (f(2y) + g(2y)) / 2.
fn syracuse_float(max_m: usize) -> Vec<FloatLevel> {
    let (mut rows, mut prev, mut law): (Vec<FloatLevel>, Option<Vec<f64>>, Vec<f64>) = (Vec::new(), None, vec![1.0]);
    for m in 1..=max_m {
        let modulus = pow3(m);
        let modulus_f = f64_of(modulus);
        let double: Vec<usize> = (0..modulus).map(|i| (2 * i) % modulus).collect();
        let mut f = vec![0.0; modulus];
        for (i, &v) in law.iter().enumerate() {
            f[3 * i + 1] = v;
        }
        let mut g = vec![0.0; modulus];
        for _ in 0..64 {
            g = double.iter().map(|&d| 0.5 * (f[d] + g[d])).collect();
        }
        let p = g;
        let rho: Vec<f64> = p.iter().map(|&v| v * modulus_f).collect();
        let mass = mean(p.iter().copied(), 1);
        let relative_entropy = rho.iter().filter(|&&r| r > 0.0).fold(0.0, |total, &r| total + r * r.ln()) / modulus_f;
        let squared = mean(rho.iter().map(|&r| r * r), modulus);
        let overlap = mean((0..modulus).map(|i| rho[i] * rho[(4 * i + 1) % modulus]), modulus);
        let rotation_overlaps = ROTATION_SHIFTS
            .iter()
            .map(|&e| {
                let a = usize::try_from(pow_mod(4, u128::from(e), u128::try_from(3 * modulus).unwrap())).unwrap();
                mean((0..modulus).map(|i| rho[i] * rho[(a * i + (a - 1) / 3) % modulus]), modulus)
            })
            .collect();
        let fractional_moments =
            FRACTIONAL_EXPONENTS.iter().map(|&e| mean(rho.iter().map(|&r| r.powf(1.0 + e)), modulus)).collect();
        let max_density = max_of(rho.iter().copied());
        let min_density = min_of((0..modulus).filter(|i| i % 3 != 0).map(|i| rho[i]));
        let l1_previous = prev.as_ref().map(|prev| mean((0..modulus).map(|i| (rho[i] - prev[i % (modulus / 3)]).abs()), modulus));
        // Proposition 8.1: residues modulo 2^(L+1) of the odd lift below 2 * 3^m
        let mut post = Vec::new();
        for width in POST_HORIZON_WIDTHS {
            let bins = 1usize << (width + 1);
            let mut cls = vec![0.0; bins];
            for (i, &weight) in p.iter().enumerate() {
                let lift = if i % 2 == 1 { i } else { i + modulus };
                cls[lift % bins] += weight;
            }
            let odd: Vec<f64> = cls.iter().skip(1).step_by(2).copied().collect();
            let scale = f64::from(1u32 << width);
            let target = 1.0 / scale; // 2.0 ** -width
            let tv = 0.5 * odd.iter().fold(0.0, |total, &c| total + (c - target).abs());
            let deviation = max_of(odd.iter().map(|&c| (c * scale - 1.0).abs()));
            post.push((width, tv, deviation));
        }
        rows.push(FloatLevel {
            m,
            mass,
            relative_entropy,
            squared,
            overlap,
            rotation_overlaps,
            fractional_moments,
            max_density,
            min_density,
            l1_previous,
            post,
        });
        law = p;
        prev = Some(rho);
    }
    rows
}

// ------------------------------------------------------------------ tilted Syracuse laws

/// Solve H_2(theta) = theta log_2 3 on (1/2, 1) by bisection.
fn tilted_threshold() -> f64 {
    let (mut lo, mut hi) = (0.5f64, 0.7f64);
    for _ in 0..80 {
        let mid = (lo + hi) / 2.0;
        let entropy = -mid * mid.log2() - (1.0 - mid) * (1.0 - mid).log2();
        if entropy > mid * 3f64.log2() {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn complex_mul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// exp(-2 pi i k / n) for k = 0 .. n-1. The angle is reduced to the first octant with exact
/// integer arithmetic, so that every root is accurate to about one unit in the last place.
fn roots_of_unity(n: usize) -> Vec<(f64, f64)> {
    (0..n)
        .map(|k| {
            // 2 pi k / n = quadrant * pi/2 + (pi/2) * rest / n, 0 <= rest < n
            let (quadrant, rest) = ((4 * k) / n, (4 * k) % n);
            let (c, s) = if 2 * rest <= n {
                let angle = FRAC_PI_2 * f64_of(rest) / f64_of(n);
                (angle.cos(), angle.sin())
            } else {
                let angle = FRAC_PI_2 * f64_of(n - rest) / f64_of(n);
                (angle.sin(), angle.cos())
            };
            let (cos, sin) = match quadrant {
                0 => (c, s),
                1 => (-s, c),
                2 => (-c, -s),
                _ => (s, -c),
            };
            (cos, -sin)
        })
        .collect()
}

/// A radix-3 Cooley-Tukey transform; `step` is the stride into the table of roots for this size.
fn fft3(x: &[(f64, f64)], roots: &[(f64, f64)], step: usize) -> Vec<(f64, f64)> {
    let n = x.len();
    if n == 1 {
        return x.to_vec();
    }
    assert!(n % 3 == 0, "the length must be a power of three");
    let third = n / 3;
    let parts: Vec<Vec<(f64, f64)>> = (0..3)
        .map(|r| {
            let sub: Vec<(f64, f64)> = x[r..].iter().step_by(3).copied().collect();
            fft3(&sub, roots, 3 * step)
        })
        .collect();
    let total = roots.len();
    (0..n)
        .map(|k| {
            let i = k % third;
            let b = complex_mul(roots[(k * step) % total], parts[1][i]);
            let c = complex_mul(roots[(2 * k * step) % total], parts[2][i]);
            (parts[0][i].0 + b.0 + c.0, parts[0][i].1 + b.1 + c.1)
        })
        .collect()
}

/// `np.abs(np.fft.fft(x))` for a real array whose length is a power of three.
fn fft_abs(x: &[f64]) -> Vec<f64> {
    let data: Vec<(f64, f64)> = x.iter().map(|&v| (v, 0.0)).collect();
    fft3(&data, &roots_of_unity(x.len()), 1).iter().map(|&(re, im)| re.hypot(im)).collect()
}

/// Level densities when the gaps have P(a=k) = theta (1-theta)^(k-1). theta = 1/2 is the Syracuse
/// law. Floating point; illustration of the singularity proposition for theta above the threshold.
/// Returns the record of each law and the squared L2 norms of its rows.
fn tilted_syracuse(thetas: &[f64], max_m: usize) -> Vec<(Vec<f64>, J)> {
    let mut out = Vec::new();
    for &theta in thetas {
        let rounds = trunc(60.0 / -(1.0 - theta).log2()) + 5;
        let (mut rows, mut squares): (Vec<J>, Vec<f64>) = (Vec::new(), Vec::new());
        let (mut prev, mut first): (Option<Vec<f64>>, Option<Vec<f64>>) = (None, None);
        for m in 1..=max_m {
            let modulus = pow3(m);
            let double: Vec<usize> = (0..modulus).map(|i| (2 * i) % modulus).collect();
            let mut p = vec![0.0; modulus];
            p[0] = 1.0;
            for _ in 0..m {
                let mut f = vec![0.0; modulus];
                for (i, &v) in p.iter().enumerate() {
                    f[(3 * i + 1) % modulus] += v;
                }
                let mut g = vec![0.0; modulus];
                for _ in 0..rounds {
                    g = double.iter().map(|&d| theta * f[d] + (1.0 - theta) * g[d]).collect();
                }
                p = g;
            }
            assert!((p.iter().fold(0.0, |total, &v| total + v) - 1.0).abs() < 1e-9);
            let rho: Vec<f64> = p.iter().map(|&v| v * f64_of(modulus)).collect();
            let fourier = fft_abs(&p);
            let squared = mean(rho.iter().map(|&r| r * r), modulus);
            let mut row = vec![
                ("m", int(m)),
                ("squared_L2_norm", fl(squared)),
                ("max_fourier_prime_to_three", fl(max_of((0..modulus).filter(|i| i % 3 != 0).map(|i| fourier[i])))),
            ];
            if let Some(prev) = &prev {
                let first = first.as_ref().unwrap();
                row.push((
                    "L1_distance_to_previous_level",
                    fl(mean((0..modulus).map(|i| (rho[i] - prev[i % (modulus / 3)]).abs()), modulus)),
                ));
                row.push(("L1_distance_to_level_one", fl(mean((0..modulus).map(|i| (rho[i] - first[i % 3]).abs()), modulus))));
            } else {
                first = Some(rho.clone());
            }
            rows.push(obj(row));
            squares.push(squared);
            prev = Some(rho);
        }
        let entropy = -theta * theta.log2() - (1.0 - theta) * (1.0 - theta).log2();
        let record = obj(vec![
            ("theta", fl(theta)),
            ("dimension_bound", fl(entropy / (theta * 3f64.log2()))),
            ("rows", J::List(rows)),
        ]);
        out.push((squares, record));
    }
    out
}

// ------------------------------------------------------------------ invariant labellings

/// Labels for the map n/2, (3n+sign)/2 on 1..limit by block doubling. sign=+1: total shortcut
/// stopping time to reach one (and the number of odd steps). sign=-1: basin label 1, 2, 3 of the
/// three known cycles of 3x-1.
fn extend_tables(limit: usize, sign: i64) -> (Vec<u8>, Vec<u32>, Vec<u32>) {
    let base = 256usize;
    let mut label = vec![0u8; limit + 1];
    let mut steps = vec![0u32; limit + 1];
    let mut oddct = vec![0u32; limit + 1];
    let mut cycle: HashMap<i64, u8> = HashMap::from([(1, 1), (2, 1)]);
    if sign == -1 {
        cycle.extend([(5, 2), (7, 2), (10, 2)]);
        cycle.extend([17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34].map(|x| (x, 3)));
    }
    let next = |x: i64| if x & 1 == 1 { (x.checked_mul(3).expect("no overflow") + sign) / 2 } else { x / 2 };
    for n in 1..base {
        let (mut x, mut s, mut o) = (i64::try_from(n).unwrap(), 0u32, 0u32);
        while !(cycle.contains_key(&x) && (sign == -1 || x == 1)) {
            o += u32::from(x & 1 == 1);
            x = next(x);
            s += 1;
            assert!(s < 100_000);
        }
        (label[n], steps[n], oddct[n]) = (cycle[&x], s, o);
    }
    let mut lo = base;
    while lo <= limit {
        let hi = (2 * lo).min(limit + 1);
        let lo_signed = i64::try_from(lo).unwrap();
        for n in lo..hi {
            let (mut c, mut count, mut odd) = (i64::try_from(n).unwrap(), 0u32, 0u32);
            loop {
                odd += u32::from(c & 1 == 1);
                c = next(c);
                count += 1;
                if c < lo_signed {
                    break;
                }
            }
            let c = usize::try_from(c).unwrap();
            (label[n], steps[n], oddct[n]) = (label[c], count + steps[c], odd + oddct[c]);
        }
        lo = hi;
    }
    (label, steps, oddct)
}

/// #{low <= n <= high : n = residue mod modulus, values[n] == target}.
fn class_count(values: &[u8], target: i64, residue: i64, modulus: i64, low: i64, high: i64) -> u64 {
    let first = low + (residue - low).rem_euclid(modulus);
    if first > high {
        return 0;
    }
    let end = (high + 1).min(i64::try_from(values.len()).unwrap());
    if first >= end {
        return 0;
    }
    let Ok(target) = u8::try_from(target) else { return 0 };
    let (first, end, step) =
        (usize::try_from(first).unwrap(), usize::try_from(end).unwrap(), usize::try_from(modulus).unwrap());
    u64::try_from(values[first..end].iter().step_by(step).filter(|&&v| v == target).count()).unwrap()
}

/// Exact finite forms of the density transport, on actual integers.
fn counting_identities(steps_plus: &[u32], odds_plus: &[u32], basin_minus: &[u8], limit: usize) -> u64 {
    let mut checks = 0u64;
    let bound = i64::try_from(2 * limit / 3).unwrap() - 2;
    let residues: Vec<(i64, Vec<u8>)> = [2u32, 3, 5]
        .iter()
        .map(|&q| (i64::from(q), steps_plus.iter().map(|s| u8::try_from(s % q).unwrap()).collect()))
        .collect();
    let joints: Vec<(i64, i64, Vec<u8>)> = [(2u32, 2u32), (3, 2), (2, 3)]
        .iter()
        .map(|&(q, qp)| {
            let joint = steps_plus.iter().zip(odds_plus).map(|(s, o)| u8::try_from((s % q) * qp + (o % qp)).unwrap()).collect();
            (i64::from(q), i64::from(qp), joint)
        })
        .collect();
    for x in [997i64, 4096, 65537, 250000, bound] {
        if x > bound {
            continue;
        }
        for m in [1i64, 2, 3, 5, 7, 9, 12, 25] {
            for c in 0..2 * m {
                // 3x+1, stopping-time residues: sigma(T n) = sigma(n) - 1, n >= 2
                for (q, res) in &residues {
                    for k in 0..*q {
                        let (left, right) = if c % 2 == 0 {
                            (class_count(res, k, c, 2 * m, 2, x), class_count(res, (k - 1).rem_euclid(*q), c / 2, m, 1, x / 2))
                        } else {
                            (
                                class_count(res, k, c, 2 * m, 3, x),
                                class_count(res, (k - 1).rem_euclid(*q), (3 * c + 1) / 2, 3 * m, 5, (3 * x + 1) / 2),
                            )
                        };
                        assert!(left == right, "plus {x} {m} {c} {q} {k} {left} {right}");
                        checks += 1;
                    }
                }
                // 3x+1, joint residues of (stopping time, odd-step count)
                for (q, qp, joint) in &joints {
                    for k in 0..*q {
                        for kp in 0..*qp {
                            let target = k * qp + kp;
                            let (left, right) = if c % 2 == 0 {
                                (
                                    class_count(joint, target, c, 2 * m, 2, x),
                                    class_count(joint, (k - 1).rem_euclid(*q) * qp + kp, c / 2, m, 1, x / 2),
                                )
                            } else {
                                (
                                    class_count(joint, target, c, 2 * m, 3, x),
                                    class_count(
                                        joint,
                                        (k - 1).rem_euclid(*q) * qp + (kp - 1).rem_euclid(*qp),
                                        (3 * c + 1) / 2,
                                        3 * m,
                                        5,
                                        (3 * x + 1) / 2,
                                    ),
                                )
                            };
                            assert!(left == right, "joint {x} {m} {c} {q} {qp} {k} {kp}");
                            checks += 1;
                        }
                    }
                }
                // 3x-1, basin labels: label(T n) = label(n) for every n >= 1
                for lab in [1i64, 2, 3] {
                    let (left, right) = if c % 2 == 0 {
                        (class_count(basin_minus, lab, c, 2 * m, 1, x), class_count(basin_minus, lab, c / 2, m, 1, x / 2))
                    } else {
                        (
                            class_count(basin_minus, lab, c, 2 * m, 1, x),
                            class_count(basin_minus, lab, (3 * c - 1) / 2, 3 * m, 1, (3 * x - 1) / 2),
                        )
                    };
                    assert!(left == right, "minus {x} {m} {c} {lab} {left} {right}");
                    checks += 1;
                }
            }
        }
    }
    checks
}

/// `count / total` as numpy and Python divide two integers below 2^32: the correctly rounded
/// quotient.
fn ratio(count: usize, total: usize) -> f64 {
    f64_of(count) / f64_of(total)
}

/// The largest |table[r][k] / sum_k table[r][k] - expected[k]| over all rows r and columns k.
fn worst_deviation(table: &[Vec<usize>], expected: &[f64]) -> f64 {
    max_of(table.iter().flat_map(|row| {
        let total: usize = row.iter().sum();
        row.iter().zip(expected).map(move |(&count, &e)| (ratio(count, total) - e).abs())
    }))
}

/// Statistical sanity only: class proportions against global ones.
fn uniformity_statistics(steps_plus: &[u32], odds_plus: &[u32], basin_minus: &[u8], limit: usize) -> J {
    const MODULI: [usize; 14] = [2, 3, 4, 5, 7, 8, 9, 11, 16, 27, 32, 45, 64, 81];
    let lab = &basin_minus[1..=limit];
    let sig = &steps_plus[1..=limit];
    let odd = &odds_plus[1..=limit];
    let proportion = |count: usize| ratio(count, limit);
    // 3x-1 basins
    let overall: Vec<f64> = (1..=3u8).map(|i| proportion(lab.iter().filter(|&&l| l == i).count())).collect();
    let mut worst = 0.0f64;
    for m in MODULI {
        let mut table = vec![vec![0usize; 3]; m];
        for (k, &l) in lab.iter().enumerate() {
            table[(k + 1) % m][usize::from(l) - 1] += 1;
        }
        worst = worst.max(worst_deviation(&table, &overall));
    }
    // irrational rotations and dyadic scale profile for the same basins
    let mut bohr = OrderedMap::new();
    for (name, alpha) in [("sqrt2", 2f64.sqrt()), ("golden", (5f64.sqrt() - 1.0) / 2.0), ("log2_3", 3f64.log2())] {
        let mut sums = [(0.0f64, 0.0f64); 3];
        for (k, &l) in lab.iter().enumerate() {
            let angle = TAU * ((f64_of(k + 1) * alpha) % 1.0);
            let sum = &mut sums[usize::from(l) - 1];
            sum.0 += angle.cos();
            sum.1 += angle.sin();
        }
        bohr.insert(name, float_list(&sums.map(|(re, im)| re.hypot(im) / f64_of(limit))));
    }
    let mut profile: Vec<Vec<f64>> = Vec::new();
    let mut k = 12;
    while (1usize << (k + 1)) <= limit {
        let block = &lab[(1 << k) - 1..(1 << (k + 1)) - 1];
        profile.push((1..=3u8).map(|i| ratio(block.iter().filter(|&&l| l == i).count(), block.len())).collect());
        k += 1;
    }
    let spread: Vec<f64> =
        (0..3).map(|i| max_of(profile.iter().map(|r| r[i])) - min_of(profile.iter().map(|r| r[i]))).collect();
    let basins = obj(vec![
        ("global_proportions", float_list(&overall)),
        ("moduli", J::List(MODULI.iter().map(|&m| int(m)).collect())),
        ("max_abs_class_deviation", fl(worst)),
        ("normalised_exponential_sums", J::Obj(bohr)),
        ("dyadic_block_spread_from_2^12", float_list(&spread)),
    ]);
    // 3x+1 total stopping times and odd-step counts modulo q inside residue classes
    let residue_statistics = |values: &[u32]| {
        let mut out = OrderedMap::new();
        for q in [2usize, 3, 5] {
            let q32 = u32::try_from(q).unwrap();
            let res: Vec<usize> = values.iter().map(|v| usize::try_from(v % q32).unwrap()).collect();
            let overall_q: Vec<f64> = (0..q).map(|k| proportion(res.iter().filter(|&&r| r == k).count())).collect();
            let uniform = vec![1.0 / f64_of(q); q];
            let mut worst = 0.0f64;
            for m in MODULI {
                let mut table = vec![vec![0usize; q]; m];
                for (k, &r) in res.iter().enumerate() {
                    table[(k + 1) % m][r] += 1;
                }
                worst = worst.max(worst_deviation(&table, &uniform));
            }
            out.insert(
                &format!("q={q}"),
                obj(vec![
                    ("global_proportions", float_list(&overall_q)),
                    ("max_abs_deviation_from_uniform_over_classes", fl(worst)),
                ]),
            );
        }
        J::Obj(out)
    };
    obj(vec![
        ("sample_limit", int(limit)),
        ("three_x_minus_one_basins", basins),
        ("three_x_plus_one_stopping_time_residues", residue_statistics(sig)),
        ("three_x_plus_one_odd_step_count_residues", residue_statistics(odd)),
    ])
}

/// Illustration for Theorem 5: joint cells of (sigma mod q, odd count mod q2). For each top cutoff
/// 2^m the largest deviation from 1/(q q2) is reported at that single cutoff and for the mean of
/// the counting ratios over the 32 cutoffs 2^(m-2+i/16), a window of two octaves.
fn joint_residue_cutoffs(steps_plus: &[u32], odds_plus: &[u32], limit: usize) -> J {
    let (q, q2) = (2u32, 5u32);
    let cells = usize::try_from(q * q2).unwrap();
    let expected = 1.0 / f64::from(q * q2);
    let mut plan: Vec<(u32, usize, Vec<usize>)> = Vec::new();
    let mut power = 16u32;
    while (1usize << power) <= limit {
        let window = (0..32u32).map(|i| trunc(2f64.powf(f64::from(power - 2) + f64::from(i) / 16.0))).collect();
        plan.push((power, 1 << power, window));
        power += 2;
    }
    // the cumulative counts of each cell, at every cutoff that is used
    let mut cutoffs: Vec<usize> = plan.iter().flat_map(|(_, top, window)| std::iter::once(*top).chain(window.iter().copied())).collect();
    cutoffs.sort_unstable();
    cutoffs.dedup();
    let mut cumulative: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut counts = vec![0usize; cells];
    let mut next = 0;
    for n in 1..=cutoffs.last().copied().unwrap_or(0) {
        counts[usize::try_from((steps_plus[n] % q) * q2 + (odds_plus[n] % q2)).unwrap()] += 1;
        if cutoffs[next] == n {
            cumulative.insert(n, counts.clone());
            next += 1;
        }
    }
    let ratios = |cutoff: usize| -> Vec<f64> { cumulative[&cutoff].iter().map(|&c| ratio(c, cutoff)).collect() };
    let rows = plan
        .iter()
        .map(|(power, top, window)| {
            let single = max_of(ratios(*top).iter().map(|r| (r - expected).abs()));
            let mut sum = vec![0.0; cells];
            for &cutoff in window {
                for (s, r) in sum.iter_mut().zip(ratios(cutoff)) {
                    *s += r;
                }
            }
            let windowed = max_of(sum.iter().map(|s| (s / 32.0 - expected).abs()));
            obj(vec![
                ("cutoff_log2", int(*power)),
                ("single_cutoff_max_deviation", fl(single)),
                ("two_octave_window_max_deviation", fl(windowed)),
            ])
        })
        .collect();
    obj(vec![("q", int(q)), ("q_odd_count", int(q2)), ("rows", J::List(rows))])
}

/// Illustration: the first parities beyond the horizon on ascending starts. A start a < 2^s is
/// ascending when 3^j >= 2^t after each of its first s steps (j odd steps among the first t). For
/// those starts the collision probability of T^s(a) modulo 2^L, times 2^L, is compared with the
/// value 1 + (2^L - 1)/count expected from a uniform sample of the same size.
fn ascending_continuation(s: u32) -> J {
    let log3 = 3f64.log2();
    let mut image = Vec::new();
    for start in 0..(1u64 << s) {
        let (mut x, mut j, mut alive) = (start, 0u32, true);
        for t in 1..=s {
            let odd = x & 1 == 1;
            x = if odd { (3 * x + 1) >> 1 } else { x >> 1 };
            j += u32::from(odd);
            alive &= f64::from(j) * log3 >= f64::from(t);
        }
        if alive {
            image.push(x);
        }
    }
    let count = image.len();
    let mut rows = Vec::new();
    for width in [4u32, 8, 12] {
        let mut bins = vec![0usize; 1 << width];
        for &x in &image {
            bins[usize::try_from(x % (1 << width)).unwrap()] += 1;
        }
        let collision = bins.iter().map(|&b| ratio(b, count)).fold(0.0, |total, f| total + f * f) * f64::from(1u32 << width);
        rows.push(obj(vec![
            ("L", int(width)),
            ("collision_times_2^L", fl(collision)),
            ("uniform_sample_value", fl(1.0 + ratio((1 << width) - 1, count))),
        ]));
    }
    // multiplicities: how many ascending starts share a horizon iterate, exactly and modulo 2^L
    // (largest class against the uniform value count / 2^L)
    let multiplicities = |values: Vec<u64>| -> Vec<usize> {
        let mut sorted = values;
        sorted.sort_unstable();
        sorted.chunk_by(|a, b| a == b).map(<[u64]>::len).collect()
    };
    let exact = multiplicities(image.clone());
    let mut classes = Vec::new();
    for width in [8u32, 12, 16, 20, 24] {
        let sizes = multiplicities(image.iter().map(|x| x & ((1 << width) - 1)).collect());
        classes.push(obj(vec![
            ("L", int(width)),
            ("largest_class", int(*sizes.iter().max().unwrap())),
            ("uniform_value", fl(ratio(count, 1 << width))),
        ]));
    }
    let squares: usize = exact.iter().map(|&e| e * e).sum();
    obj(vec![
        ("s", int(s)),
        ("ascending_starts", int(count)),
        ("growth_exponent", fl(f64_of(count).log2() / f64::from(s))),
        ("rows", J::List(rows)),
        ("distinct_horizon_iterates", int(exact.len())),
        ("largest_exact_multiplicity", int(*exact.iter().max().unwrap())),
        ("mean_square_multiplicity", fl(ratio(squares, count))),
        ("residue_class_multiplicities", J::List(classes)),
    ])
}

// ------------------------------------------------------------------ main

struct Args {
    lean: Option<String>,
    threads: i64,
    limit: usize,
    exact_levels: usize,
    float_levels: usize,
    fixed_time: u32,
    tilted_levels: usize,
    skip_lean: bool,
}

/// argparse's handling of these options: `--name value`, `--name=value`, and unambiguous
/// abbreviations of the names.
fn parse_args() -> Args {
    const OPTIONS: [&str; 8] =
        ["--lean", "--threads", "--limit", "--exact-levels", "--float-levels", "--fixed-time", "--tilted-levels", "--skip-lean"];
    let usage = |message: String| -> ! {
        eprintln!(
            "usage: verify-profinite-ergodicity [-h] [--lean LEAN] [--threads THREADS] [--limit LIMIT] \
             [--exact-levels EXACT_LEVELS] [--float-levels FLOAT_LEVELS] [--fixed-time FIXED_TIME] \
             [--tilted-levels TILTED_LEVELS] [--skip-lean]\nverify-profinite-ergodicity: error: {message}"
        );
        std::process::exit(2);
    };
    let mut args = Args {
        lean: None,
        threads: 4,
        limit: 1 << 23,
        exact_levels: 5,
        float_levels: 12,
        fixed_time: 14,
        tilted_levels: 11,
        skip_lean: false,
    };
    let mut items = env::args().skip(1);
    while let Some(item) = items.next() {
        let (name, inline) = match item.split_once('=') {
            Some((name, value)) if name.starts_with("--") => (name.to_string(), Some(value.to_string())),
            _ => (item.clone(), None),
        };
        let matches: Vec<&str> = OPTIONS.iter().copied().filter(|o| *o == name || (name.len() > 2 && o.starts_with(&name))).collect();
        let option = match matches.as_slice() {
            [one] => *one,
            _ if matches.contains(&name.as_str()) => OPTIONS.iter().copied().find(|o| *o == name).unwrap(),
            [] => usage(format!("unrecognized arguments: {item}")),
            _ => usage(format!("ambiguous option: {name} could match {}", matches.join(", "))),
        };
        if option == "--skip-lean" {
            if inline.is_some() {
                usage(format!("argument --skip-lean: ignored explicit argument '{}'", inline.unwrap()));
            }
            args.skip_lean = true;
            continue;
        }
        let value = inline.or_else(|| items.next()).unwrap_or_else(|| usage(format!("argument {option}: expected one argument")));
        let number = |value: &str| -> i64 {
            value.trim().parse().unwrap_or_else(|_| usage(format!("argument {option}: invalid int value: '{value}'")))
        };
        match option {
            "--lean" => args.lean = Some(value),
            "--threads" => args.threads = number(&value),
            "--limit" => args.limit = usize::try_from(number(&value)).expect("a non-negative limit"),
            "--exact-levels" => args.exact_levels = usize::try_from(number(&value)).expect("a non-negative count"),
            "--float-levels" => args.float_levels = usize::try_from(number(&value)).expect("a non-negative count"),
            "--fixed-time" => args.fixed_time = u32::try_from(number(&value)).expect("a non-negative count"),
            _ => args.tilted_levels = usize::try_from(number(&value)).expect("a non-negative count"),
        }
    }
    args
}

fn main() {
    let args = parse_args();
    let mut record = OrderedMap::new();
    record.insert("status", text_value("passed"));
    record.insert("verified_at_utc", J::Str(utc_now()));
    record.insert("collatz_status", text_value("unresolved"));
    record.insert("claim_scope", text_value(CLAIM_SCOPE));
    record.insert("script_sha256", J::Str(sha256(&root(SELF_PATH))));
    if !args.skip_lean {
        record.insert("lean", lean_checks(&find_lean(args.lean.clone()), args.threads));
    }

    let (laws, exact_levels, exact) = syracuse_exact_checks(args.exact_levels);
    record.insert("syracuse_exact", exact);
    let (overlaps, second) = second_moment_recursion(&laws);
    record.insert("second_moment_recursion_exact", second);
    record.insert("stopped_chain_exact", stopped_chain_check(&laws, args.exact_levels.min(5)));
    record.insert("stationary_chain_exact", stationary_chain_check(&laws, args.exact_levels.min(4)));
    record.insert("horizon_identity_exact", horizon_identity_check(16, 12));
    let (variations, post) = post_horizon_check(&laws, 18);
    record.insert("post_horizon_exact", post);
    record.insert("fixed_time_exact", fixed_time_collisions(args.fixed_time));
    let floats = syracuse_float(args.float_levels);
    for (a, b) in overlaps.iter().skip(1).zip(&floats) {
        assert!(a.0 == b.m);
        assert!((a.1 - b.overlap).abs() < 1e-9);
    }
    for (a, b) in exact_levels.iter().zip(&floats) {
        // float pipeline agrees with exact
        assert!((a.squared - b.squared).abs() < 1e-9);
        assert!((a.max_density - b.max_density).abs() < 1e-9);
    }
    for (a, b) in variations.iter().zip(&floats) {
        for (u, v) in a.iter().zip(&b.post) {
            assert!(u.0 == v.0 && (u.1 - v.1).abs() < 1e-9);
        }
    }
    record.insert("syracuse_float", J::List(floats.iter().map(FloatLevel::json).collect()));
    record.insert("fractional_moment_bounds_float", fractional_moment_bounds(&floats));
    let threshold = tilted_threshold();
    let log_3_2 = 2f64.ln() / 3f64.ln();
    assert!(0.6090 < threshold && threshold < 0.6092 && 0.6092 < log_3_2);
    let tilted = tilted_syracuse(&[0.2, 0.5, 0.58, 0.6309, 0.75, 0.9], args.tilted_levels);
    for (a, b) in floats.iter().zip(&tilted[1].0) {
        // theta = 1/2 reproduces Syracuse
        assert!((a.squared - b).abs() < 1e-9);
    }
    record.insert(
        "tilted_syracuse_float",
        obj(vec![
            ("threshold_theta", fl(threshold)),
            ("log_3_2", fl(log_3_2)),
            ("laws", J::List(tilted.into_iter().map(|(_, law)| law).collect())),
        ]),
    );

    let table_limit = (3 * args.limit) / 2 + 8;
    let (_, steps_plus, odds_plus) = extend_tables(table_limit, 1);
    let (basin_minus, _, _) = extend_tables(table_limit, -1);
    // spot-check the tables against direct iteration
    let mut rng = Pcg64::new(20261120);
    let mut starts: Vec<i64> = vec![1, 2, 3, 27, 255, 256, 257, 703, 6171];
    starts.extend(rng.integers(1, i64::try_from(table_limit).unwrap(), 400));
    for n in starts {
        let (mut x, mut s, mut o) = (n, 0u32, 0u32);
        while x != 1 {
            o += u32::from(x & 1 == 1);
            x = if x & 1 == 1 { (3 * x + 1) / 2 } else { x / 2 };
            s += 1;
        }
        let index = usize::try_from(n).unwrap();
        assert!(steps_plus[index] == s && odds_plus[index] == o, "{n}");
        let seen = HashMap::from([(1i64, 1u8), (5, 2), (17, 3)]);
        let mut x = n;
        while !seen.contains_key(&x) {
            x = if x & 1 == 1 { (3 * x - 1) / 2 } else { x / 2 };
        }
        assert!(basin_minus[index] == seen[&x], "{n}");
    }
    record.insert("counting_identity_checks", int(counting_identities(&steps_plus, &odds_plus, &basin_minus, table_limit)));
    record.insert("uniformity_statistics", uniformity_statistics(&steps_plus, &odds_plus, &basin_minus, args.limit));
    record.insert("joint_residue_cutoff_statistics", joint_residue_cutoffs(&steps_plus, &odds_plus, args.limit));
    record.insert("ascending_continuation_statistics", ascending_continuation(22));

    let record = J::Obj(record);
    fs::create_dir_all(root(RESULT_DIR)).unwrap();
    fs::write(root(RESULT_DIR).join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&record));
}

#[cfg(test)]
mod tests {
    use super::*;
    use collatz_search::python_float::quotient;

    fn random(rng: &mut Pcg64) -> f64 {
        quotient(&BigInt::from(rng.next_u64() >> 11), &(BigInt::one() << 53u32))
    }

    /// Values from numpy's documentation and common use of `np.random.default_rng`.
    #[test]
    fn pcg64_matches_numpy() {
        let mut rng = Pcg64::new(12345);
        assert_eq!(random(&mut rng), 0.22733602246716966);
        let mut rng = Pcg64::new(12345);
        assert_eq!(rng.integers(0, 10, 3), vec![6, 2, 7]);
        let mut rng = Pcg64::new(42);
        let values: Vec<f64> = (0..3).map(|_| random(&mut rng)).collect();
        assert_eq!(values, vec![0.7739560485559633, 0.4388784397520523, 0.8585979199113825]);
    }

    #[test]
    fn python_sum_is_compensated() {
        assert_eq!(python_sum([0.1; 10]), 1.0);
        assert_eq!(python_sum([1e100, 1.0, -1e100, 1.0]), 2.0);
        assert_eq!(python_sum([]), 0.0);
    }

    #[test]
    fn fft_matches_a_direct_transform() {
        let x: Vec<f64> = (0..243).map(|i| f64::from((i * 37 + 11) % 101) / 101.0).collect();
        let fast = fft_abs(&x);
        for k in 0..243 {
            let (mut re, mut im) = (0.0, 0.0);
            for (j, &v) in x.iter().enumerate() {
                let angle = -TAU * f64_of((j * k) % 243) / 243.0;
                re += v * angle.cos();
                im += v * angle.sin();
            }
            assert!((fast[k] - re.hypot(im)).abs() < 1e-12, "{k}");
        }
    }

    #[test]
    fn small_exact_laws() {
        let laws = syracuse_exact(2);
        assert!(laws[1] == Law::from([(1, Fraction::new(1, 3)), (2, Fraction::new(2, 3))]));
        assert!(laws[2].values().sum::<Fraction>() == Fraction::one());
    }

    #[test]
    fn class_count_follows_python_slices() {
        let values = [0u8, 1, 1, 0, 1, 1, 0, 1];
        assert_eq!(class_count(&values, 1, 1, 3, 0, 7), 3);
        assert_eq!(class_count(&values, 1, 2, 3, 1, 100), 2);
        assert_eq!(class_count(&values, 1, 0, 2, 9, 20), 0);
    }

    #[test]
    fn tables_agree_with_direct_iteration() {
        let (_, steps, odds) = extend_tables(3000, 1);
        assert_eq!((steps[27], odds[27]), (70, 41));
        let (basin, _, _) = extend_tables(3000, -1);
        assert_eq!((basin[1], basin[5], basin[17]), (1, 2, 3));
    }
}
