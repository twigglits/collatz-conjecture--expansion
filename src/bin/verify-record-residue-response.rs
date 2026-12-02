//! Exact support for written central record residue response: a fresh Lean build and axiom audit of
//! `lean/RecordResidueResponse.lean`, the residue-resolved exit counts of the gap and binary
//! recurrences modulo nine, the response intervals of the stationary law and its signed correction,
//! the central residue vectors, the prefix and likelihood checks and all valuation words of total at
//! most 16. Probability limits and differentiability remain written.
//!
//! Reproduces the output of the Python script `verify_record_residue_response.py`, which it replaces.

#[path = "../record_fair_transfer.rs"]
mod record_fair_transfer;
#[path = "../record_stationarity.rs"]
mod record_stationarity;

use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use record_fair_transfer::{COMMIT, comb, r, tail_moment};
use record_stationarity::compositions;
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/record-residue-response";
const SOURCE: &str = "lean/RecordResidueResponse.lean";
const ALLOWED: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];
const N: u64 = 2048;
const DEPTH: u64 = 2;
const Q: usize = 9;
const UNITS: [usize; 6] = [1, 2, 4, 5, 7, 8];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn sha(path: &Path) -> String {
    hex(&fs::read(path).unwrap())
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

/// The text with the line ends that Python's text mode gives.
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

/// A big integer, written to JSON as a number of all its digits.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).expect("a JSON number").serialize(serializer)
    }
}

/// An index from a count.
fn ix(x: u64) -> usize {
    usize::try_from(x).expect("index")
}

fn int(x: u64) -> i64 {
    i64::try_from(x).expect("small")
}

fn bi(n: i64) -> BigInt {
    BigInt::from(n)
}

fn frac(n: i64) -> Fraction {
    Fraction::from_int(n)
}

fn ratio(n: i64, d: i64) -> Fraction {
    Fraction::new(n, d)
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn pow3(n: u64) -> BigUint {
    BigUint::from(3u8).pow(u32::try_from(n).expect("small"))
}

/// Python's `int.bit_length()` of a positive number.
fn bit_length(x: &BigUint) -> u64 {
    x.bits()
}

/// `math.comb` of two numbers that must not be negative.
fn combi(n: i64, k: i64) -> BigUint {
    comb(u64::try_from(n).expect("not negative"), u64::try_from(k).expect("not negative"))
}

/// Python's `Fraction(text)` for the texts of the records: an integer or `a/b`.
fn parse_fraction(s: &str) -> Fraction {
    match s.split_once('/') {
        Some((n, d)) => fr(n.parse::<BigInt>().unwrap(), d.parse::<BigInt>().unwrap()),
        None => Fraction::from(s.parse::<BigInt>().unwrap()),
    }
}

/// `x % m` with the sign of `m`, for a positive `m`.
fn modp(x: &BigInt, m: &BigInt) -> BigInt {
    let r = x % m;
    if r.is_negative() { r + m } else { r }
}

/// Python's `pow(a, -1, 2**bits)` for an odd `a`.
fn inverse_mod_power_of_two(a: &BigInt, bits: u64) -> BigInt {
    let m = BigInt::one() << bits;
    let mut x = BigInt::one();
    // Newton's iteration doubles the number of correct low bits each time, starting from one bit.
    let mut correct = 1u64;
    while correct < bits {
        x = modp(&(&x * (bi(2) - a * &x)), &m);
        correct *= 2;
    }
    assert!(modp(&(a * &x), &m).is_one());
    x
}

/// `pow(2, -t, 9)`: the inverse of 2 modulo 9 is 5.
fn inverse_two_power(t: u64) -> u64 {
    (0..t).fold(1u64, |x, _| x * 5 % 9)
}

#[derive(Serialize)]
struct Parent {
    manifest_entries: usize,
    record_sha256: String,
}

/// The five parent records must have passed and every file they pin must still match.
fn authenticate() -> Ordered<Parent> {
    let mut parents = Vec::new();
    for name in
        ["record-fair-transfer", "central-bridge-density", "record-stationarity", "record-tilt-singularity", "record-correction-tail"]
    {
        let path = root(&format!("results/{name}/verification.json"));
        let p: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        assert!(p["status"] == "passed");
        let pinned = p["sha256"].as_object().expect("sha256 is a map");
        for (file, digest) in pinned {
            assert!(sha(&root(file)) == digest.as_str().unwrap(), "{name} {file}");
        }
        parents.push((name.to_string(), Parent { manifest_entries: pinned.len(), record_sha256: sha(&path) }));
    }
    Ordered(parents)
}

#[derive(Serialize)]
struct Kernel {
    version: String,
    new_roots: usize,
    reused_roots_audited: [&'static str; 3],
    axioms: Ordered<Vec<String>>,
    native_evaluation: bool,
    fresh_modules: [&'static str; 6],
    elapsed_seconds: PyFloat,
}

fn kernel(lean: &str, threads: i64) -> Kernel {
    let version = Command::new(lean).arg("--version").stderr(Stdio::inherit()).output().expect("could not start lean");
    assert!(version.status.success());
    let version = text(version.stdout).trim().to_string();
    assert!(version.contains("version 4.33.1,") && version.contains(COMMIT), "{version}");
    let source = text(fs::read(root(SOURCE)).unwrap());
    let roots: Vec<String> = source
        .split('\n')
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|rest| rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert!(roots.len() == 21);
    let modules = [
        "RecordCorrectionTail",
        "SyracuseEnergy",
        "RecordTiltSingularity",
        "RecordFairTransfer",
        "CentralBridgeDensity",
        "RecordResidueResponse",
    ];
    for name in modules {
        let contents = text(fs::read(root(&format!("lean/{name}.lean"))).unwrap());
        for token in ["sorry", "native_decide", "axiom ", "unsafe "] {
            assert!(!contents.contains(token), "{name} {token}");
        }
    }
    let reused = [
        "CentralBridgeDensity.probability_mode",
        "RecordFairTransfer.score_absolute_budget",
        "RecordFairTransfer.first_exit_arithmetic",
    ];
    let names: Vec<String> = roots
        .iter()
        .map(|name| format!("RecordResidueResponse.{name}"))
        .chain(reused.iter().map(|s| s.to_string()))
        .collect();
    let start = Instant::now();
    let stdout = {
        let tmp = TempDir::new("record-residue-response-");
        for name in modules {
            let build = Command::new(lean)
                .args(["-j", &threads.to_string(), "-o"])
                .arg(tmp.0.join(format!("{name}.olean")))
                .arg(root(&format!("lean/{name}.lean")))
                .current_dir(ROOT)
                .env("LEAN_PATH", &tmp.0)
                .output()
                .expect("could not start lean");
            let (out, err) = (text(build.stdout), text(build.stderr));
            assert!(build.status.code() == Some(0) && format!("{out}{err}").trim().is_empty(), "{out}{err}");
        }
        let body: String = names.iter().map(|name| format!("#print axioms {name}\n")).collect();
        let audit = tmp.0.join("Audit.lean");
        fs::write(&audit, format!("import RecordResidueResponse\n{body}")).unwrap();
        let result = Command::new(lean)
            .arg(&audit)
            .current_dir(&tmp.0)
            .env("LEAN_PATH", &tmp.0)
            .output()
            .expect("could not start lean");
        assert!(result.status.code() == Some(0) && result.stderr.is_empty());
        text(result.stdout)
    };
    let mut axioms: Vec<(String, Vec<String>)> = Vec::new();
    for (name, raw) in axiom_roots(&stdout) {
        let mut used: Vec<String> =
            raw.replace('\n', " ").split(',').map(|a| a.trim().to_string()).filter(|a| !a.is_empty()).collect();
        used.sort();
        match axioms.iter().position(|(k, _)| *k == name) {
            Some(i) => axioms[i].1 = used,
            None => axioms.push((name, used)),
        }
    }
    let found: BTreeSet<&str> = axioms.iter().map(|(k, _)| k.as_str()).collect();
    assert!(found == names.iter().map(String::as_str).collect::<BTreeSet<_>>());
    assert!(axioms.iter().all(|(_, used)| used.iter().all(|a| ALLOWED.contains(&a.as_str()))));
    fs::write(root(OUT).join("axioms.txt"), &stdout).unwrap();
    Kernel {
        version,
        new_roots: roots.len(),
        reused_roots_audited: reused,
        axioms: Ordered(axioms),
        native_evaluation: false,
        fresh_modules: modules,
        elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
    }
}

/// One exit row: odd count `j`, clock `H` and the number of exiting words in each residue modulo nine.
struct Row {
    j: u64,
    h: u64,
    counts: Vec<BigUint>,
}

fn total(counts: &[BigUint]) -> BigUint {
    counts.iter().sum()
}

type Table = Vec<Vec<BigUint>>;

/// The residue-resolved gap recurrence: the clock cap, the table after `DEPTH` letters, the exit rows
/// and the central coefficients at `t = 2j` for the lengths the Python script records.
fn gap_counts() -> (u64, Table, Vec<Row>, BTreeMap<u64, Vec<BigUint>>) {
    let cap = bit_length(&pow3(N)) - 1;
    let width = ix(cap) + 1;
    let inv: Vec<u64> = (0..=cap).map(inverse_two_power).collect();
    let mut dp: Table = vec![vec![BigUint::zero(); width]; Q];
    dp[0][0] = BigUint::one();
    let mut power = BigUint::one();
    let (mut base, mut rows, mut central) = (Vec::new(), Vec::new(), BTreeMap::new());
    for j in 1..=N {
        power *= 3u8;
        let h = bit_length(&power) - 1;
        let mut next: Table = vec![vec![BigUint::zero(); width]; Q];
        let mut exits = vec![BigUint::zero(); Q];
        let zs: &[usize] = if j == 1 { &[0] } else { &UNITS };
        for &z in zs {
            let mut acc = BigUint::zero();
            let old = &dp[z];
            if j > DEPTH {
                let dest = &mut next[z];
                for t in 1..=cap {
                    acc += &old[ix(t) - 1];
                    if t <= h {
                        assert!(acc.is_zero() || t == h);
                        exits[z] += &acc;
                    } else {
                        dest[ix(t)] = acc.clone();
                    }
                }
            } else {
                let step = 3u64.pow(u32::try_from(j - 1).expect("small"));
                for t in 1..=cap {
                    acc += &old[ix(t) - 1];
                    let zz = ix((u64::try_from(z).expect("small") + step * inv[ix(t)]) % 9);
                    if t <= h {
                        assert!(acc.is_zero() || t == h);
                        exits[zz] += &acc;
                    } else {
                        next[zz][ix(t)] += &acc;
                    }
                }
            }
        }
        dp = next;
        rows.push(Row { j, h, counts: exits });
        if j == DEPTH {
            base = dp.clone();
        }
        if 2 * j <= cap && ((DEPTH < j && j <= 256) || j == 512 || j == 1024) {
            central.insert(j, (0..Q).map(|z| dp[z][ix(2 * j)].clone()).collect());
        }
        if j % 512 == 0 {
            println!("Gap residue recurrence reached {j} exits.");
        }
    }
    (cap, base, rows, central)
}

/// The binary recurrence, indexed by the number of odd steps `j`.
fn binary_counts(cap: u64) -> Table {
    // `3^(j+1) < 2^t` holds exactly when `3^(j+1)` has at most `t` bits.
    let bits: Vec<u64> = (0..N + 2).map(|j| bit_length(&pow3(j))).collect();
    let rows = ix(N) + 1;
    let mut dp: Table = vec![vec![BigUint::zero(); Q]; rows];
    dp[0][0] = BigUint::one();
    let mut exits: Table = vec![vec![BigUint::zero(); Q]; rows];
    let mut next: Table = vec![vec![BigUint::zero(); Q]; rows];
    for t in 1..=cap {
        let inv = inverse_two_power(t);
        for row in next.iter_mut() {
            for cell in row.iter_mut() {
                cell.set_zero();
            }
        }
        for j in 0..ix(t.min(N)) {
            if dp[j].iter().all(|c| c.is_zero()) {
                continue;
            }
            let shift = if j < ix(DEPTH) { 3u64.pow(u32::try_from(j).expect("small")) * inv % 9 } else { 0 };
            let accepted = bits[j + 1] <= t;
            if !accepted {
                assert!(t == bits[j + 1] - 1);
            }
            for (z, count) in dp[j].iter().enumerate() {
                if count.is_zero() {
                    continue;
                }
                next[j][z] += count;
                let zz = ix((u64::try_from(z).expect("small") + shift) % 9);
                if accepted {
                    next[j + 1][zz] += count;
                } else {
                    exits[j + 1][zz] += count;
                }
            }
        }
        std::mem::swap(&mut dp, &mut next);
        if t % 1024 == 0 {
            println!("Binary residue recurrence reached clock {t}.");
        }
    }
    exits
}

type Iv = (Fraction, Fraction);

fn point(x: Fraction) -> Iv {
    (x.clone(), x)
}

fn add(x: &Iv, y: &Iv) -> Iv {
    (&x.0 + &y.0, &x.1 + &y.1)
}

fn sub(x: &Iv, y: &Iv) -> Iv {
    (&x.0 - &y.1, &x.1 - &y.0)
}

fn mul(x: &Iv, y: &Iv) -> Iv {
    let v = [&x.0 * &y.0, &x.0 * &y.1, &x.1 * &y.0, &x.1 * &y.1];
    (v.iter().min().unwrap().clone(), v.iter().max().unwrap().clone())
}

fn div(x: &Iv, y: &Iv) -> Iv {
    assert!(Fraction::zero() < y.0);
    mul(x, &(Fraction::one() / &y.1, Fraction::one() / &y.0))
}

fn absolute(x: &Iv) -> Iv {
    if x.0 >= Fraction::zero() {
        return x.clone();
    }
    if x.1 <= Fraction::zero() {
        return (-&x.1, -&x.0);
    }
    (Fraction::zero(), (-&x.0).max(x.1.clone()))
}

fn sum_intervals(xs: impl IntoIterator<Item = Iv>) -> Iv {
    xs.into_iter().fold(point(Fraction::zero()), |out, x| add(&out, &x))
}

/// The two ends rounded outward to 13 decimal places, written as fractions.
fn outward(x: &Iv) -> [String; 2] {
    let scale = BigInt::from(10u8).pow(13);
    let low = (&x.0 * Fraction::from_int(scale.clone())).floor();
    let high = (&x.1 * Fraction::from_int(scale.clone())).ceil();
    [fr(low, scale.clone()).to_string(), fr(high, scale).to_string()]
}

#[derive(Serialize)]
struct Cell {
    residue: usize,
    stationary_interval: [String; 2],
    response_interval: [String; 2],
    bias_derivative_interval: [String; 2],
}

#[derive(Serialize)]
struct Response {
    exit_cutoff: u64,
    prefix_total_cutoff: u64,
    second_exit_moment_partial: String,
    second_exit_moment_tail: String,
    second_exit_moment_upper: u64,
    base_probability_tail: String,
    base_second_moment_tail: String,
    q_derivative_interval: [String; 2],
    q_second_derivative_interval: [String; 2],
    cells: Vec<Cell>,
    mod3_response_interval: [String; 2],
    mod9_tv_coefficient_interval: [String; 2],
    determinant_interval: [String; 2],
    slope_sum_interval: [String; 2],
    nearby_tilt_lower_constant: &'static str,
    independent_mod3_closed_base_matches: u64,
    scope: &'static str,
}

fn response_intervals(base: &Table, rows: &[Row], parent: &serde_json::Value) -> (Response, Vec<Iv>, Vec<Iv>) {
    let cutoff = 256u64;
    let h_last = rows.last().unwrap().h;
    let den = BigInt::one() << h_last;
    // raw[0..4] hold G, B, G1, G2 for every residue.
    let mut raw: [Vec<Fraction>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for z in 0..Q {
        let (mut a, mut c, mut g1, mut g2) = (BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero());
        for t in DEPTH..=cutoff {
            let w = BigInt::from(base[z][ix(t)].clone()) * (&den >> t);
            let d = int(t) - 2 * int(DEPTH);
            a += &w;
            c += bi(2 * int(DEPTH) + 3 * d - d * d) * &w;
            g1 += bi(-2 * d) * &w;
            g2 += bi(4 * (d * d - int(t))) * &w;
        }
        for row in &rows[ix(DEPTH)..] {
            let w = BigInt::from(row.counts[z].clone()) * (&den >> row.h);
            let (j, h) = (int(row.j), int(row.h));
            let d = h - 2 * j;
            a -= &w;
            c -= bi(2 * j + 3 * d - d * d) * &w;
            g1 -= bi(-2 * d) * &w;
            g2 -= bi(4 * (d * d - h)) * &w;
        }
        let b_value = fr(c.clone(), bi(4) * &den);
        assert!(b_value == -fr(g2.clone(), bi(16) * &den) - fr(g1.clone(), bi(4) * &den));
        raw[0].push(fr(a, den.clone()));
        raw[1].push(b_value);
        raw[2].push(fr(g1, den.clone()));
        raw[3].push(fr(g2, den.clone()));
    }
    let field = |name: &str| parse_fraction(parent[name].as_str().unwrap());
    let q: Iv = (field("q_partial") - field("q_remainder_upper"), field("q_partial"));
    let c: Iv = (field("coefficient_partial"), field("coefficient_partial") + field("coefficient_remainder_upper"));
    let (t0, t1, t2) = (tail_moment(N, 0), tail_moment(N, 1), tail_moment(N, 2));
    let mut q1p = Fraction::zero();
    let mut q2p_sum = Fraction::zero();
    let mut m2 = Fraction::zero();
    for row in rows {
        let (j, h) = (int(row.j), int(row.h));
        let count = BigInt::from(total(&row.counts));
        let scale = BigInt::one() << row.h;
        q1p += fr(bi(2 * (h - 2 * j)) * &count, scale.clone());
        q2p_sum += fr(bi(4 * ((h - 2 * j) * (h - 2 * j) - h)) * &count, scale.clone());
        m2 += fr(bi(j * j) * &count, scale);
    }
    let q2p = -q2p_sum;
    let q1 = (&q1p - frac(2) * &t1, &q1p + frac(2) * &t1);
    let q2 = (&q2p - frac(12) * &t2, &q2p + frac(12) * &t2);
    let inner = add(&div(&q2, &point(frac(16))), &div(&q1, &point(frac(4))));
    assert!(sub(&point(Fraction::zero()), &inner).0 <= c.1);
    assert!(&m2 + &t2 < frac(13));
    let b0 = frac(1 << DEPTH) * ratio(3, 4).pow(int(cutoff));
    let b2 = frac(9 * int(DEPTH) * int(DEPTH) + 6 * int(DEPTH)) * &b0;
    let errors = [&b0 + &t0, &b2 + &t2, frac(2) * &b2 + frac(2) * &t1, frac(8) * &b2 + frac(12) * &t2];
    let (mut sigma, mut gamma, mut derivative, mut cells) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for z in 0..Q {
        let mut iv: Vec<Iv> = (0..4).map(|k| (&raw[k][z] - &errors[k], &raw[k][z] + &errors[k])).collect();
        if !UNITS.contains(&z) {
            assert!((0..4).all(|k| raw[k][z].is_zero()));
            iv = (0..4).map(|_| point(Fraction::zero())).collect();
        }
        let (g, b, g1) = (&iv[0], &iv[1], &iv[2]);
        let ss = div(g, &q);
        let gg = div(&sub(&mul(b, &q), &mul(g, &c)), &mul(&q, &q));
        let dd = div(&sub(&mul(g1, &q), &mul(g, &q1)), &mul(&q, &q));
        cells.push(Cell {
            residue: z,
            stationary_interval: outward(&ss),
            response_interval: outward(&gg),
            bias_derivative_interval: outward(&dd),
        });
        sigma.push(ss);
        gamma.push(gg);
        derivative.push(dd);
    }
    let sigma_sum = sum_intervals(sigma.iter().cloned());
    assert!(sigma_sum.0 <= Fraction::one() && Fraction::one() <= sigma_sum.1);
    let gamma_sum = sum_intervals(gamma.iter().cloned());
    assert!(gamma_sum.0 <= Fraction::zero() && Fraction::zero() <= gamma_sum.1);
    let projected = sum_intervals([1, 4, 7].map(|z| gamma[z].clone()));
    let e13 = BigInt::from(10u8).pow(13);
    assert!(fr(324829733946u64, e13.clone()) < projected.0 && projected.0 <= projected.1 && projected.1 < fr(324829733948u64, e13.clone()));
    let kappa = div(&sum_intervals(gamma.iter().map(absolute)), &point(frac(2)));
    assert!(fr(2769967137273u64, e13.clone()) < kappa.0 && kappa.0 <= kappa.1 && kappa.1 < fr(2769967137277u64, e13));
    let determinant = sub(&mul(&gamma[1], &derivative[5]), &mul(&gamma[5], &derivative[1]));
    let slope_sum = add(&absolute(&derivative[1]), &absolute(&derivative[5]));
    assert!(determinant.1 < -ratio(3, 4000) && slope_sum.1 < ratio(19, 100));
    assert!(gamma[1].0 > Fraction::zero() && derivative[1].0 > Fraction::zero());
    assert!(gamma[5].0 > Fraction::zero() && derivative[5].1 < Fraction::zero());
    // Independent closed base at depth one, then exits after the first letter.
    let (mut one_g, mut one_b) = (ratio(1, 3), ratio(4, 27));
    for row in &rows[1..] {
        let (j, h) = (int(row.j), int(row.h));
        let count = BigInt::from(&row.counts[1] + &row.counts[4] + &row.counts[7]);
        let w = fr(count, BigInt::one() << row.h);
        let d = h - 2 * j;
        one_g -= &w;
        one_b -= ratio(2 * j + 3 * d - d * d, 4) * &w;
    }
    let one_sigma = div(&(&one_g - &t0, &one_g + &t0), &q);
    let one_b_iv = (&one_b - &t2, &one_b + &t2);
    let one_g_iv = (&one_g - &t0, &one_g + &t0);
    let one_gamma = div(&sub(&mul(&one_b_iv, &q), &mul(&one_g_iv, &c)), &mul(&q, &q));
    let proj_sigma = sum_intervals([1, 4, 7].map(|z| sigma[z].clone()));
    assert!(one_sigma.0.clone().max(proj_sigma.0.clone()) <= one_sigma.1.clone().min(proj_sigma.1.clone()));
    assert!(one_gamma.0.clone().max(projected.0.clone()) <= one_gamma.1.clone().min(projected.1.clone()));
    let response = Response {
        exit_cutoff: N,
        prefix_total_cutoff: cutoff,
        second_exit_moment_partial: m2.to_string(),
        second_exit_moment_tail: t2.to_string(),
        second_exit_moment_upper: 13,
        base_probability_tail: b0.to_string(),
        base_second_moment_tail: b2.to_string(),
        q_derivative_interval: outward(&q1),
        q_second_derivative_interval: outward(&q2),
        cells,
        mod3_response_interval: outward(&projected),
        mod9_tv_coefficient_interval: outward(&kappa),
        determinant_interval: outward(&determinant),
        slope_sum_interval: outward(&slope_sum),
        nearby_tilt_lower_constant: "1/256",
        independent_mod3_closed_base_matches: 2,
        scope: "Exact finite sums with explicit written geometric remainder bounds",
    };
    (response, sigma, gamma)
}

/// The number of central coefficient-record words of length `n` in each residue, from the base table
/// and the exit rows.
fn central_fibre(n: u64, base: &Table, exits: &[Row]) -> Vec<BigUint> {
    let (ni, di) = (int(n), int(DEPTH));
    let denominator = combi(2 * ni - 1, ni - 1);
    let first: Vec<(usize, BigUint)> =
        (DEPTH..=n + DEPTH).map(|s| (ix(s), combi(2 * ni - int(s) - 1, ni - di - 1))).collect();
    let second: Vec<(&Row, BigUint)> =
        exits[ix(DEPTH)..ix(n - 1)].iter().map(|row| (row, combi(2 * ni - int(row.h) - 1, ni - int(row.j) - 1))).collect();
    let mut out = Vec::new();
    for z in 0..Q {
        let mut number = BigInt::zero();
        for (s, c) in &first {
            number += BigInt::from(&base[z][*s] * c);
        }
        for (row, c) in &second {
            number -= BigInt::from(&row.counts[z] * c);
        }
        assert!(!number.is_negative());
        out.push(number.magnitude().clone());
    }
    assert!(total(&out) <= denominator);
    out
}

#[derive(Serialize)]
struct Sample {
    depth: u64,
    central_record_probability: String,
    n_times_tv_interval: [String; 2],
    n_squared_corrected_l1_interval: [String; 2],
}

#[derive(Serialize)]
struct Central {
    independent_central_residue_vectors: u64,
    independent_central_residue_cells: u64,
    samples: Vec<Sample>,
    scope: &'static str,
}

fn central_checks(
    base: &Table,
    exits: &[Row],
    direct: &BTreeMap<u64, Vec<BigUint>>,
    sigma: &[Iv],
    gamma: &[Iv],
) -> Central {
    let mut checks = 0u64;
    for (n, vector) in direct {
        assert!(central_fibre(*n, base, exits) == *vector);
        checks += 1;
    }
    let mut samples = Vec::new();
    for n in [4u64, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] {
        let vector = central_fibre(n, base, exits);
        let mass = total(&vector);
        let p: Vec<Fraction> = vector.iter().map(|v| fr(BigInt::from(v.clone()), BigInt::from(mass.clone()))).collect();
        let distance = div(
            &sum_intervals((0..Q).map(|z| absolute(&sub(&point(p[z].clone()), &sigma[z])))),
            &point(frac(2)),
        );
        let n_point = point(Fraction::from_int(n));
        let corrected = sum_intervals((0..Q).map(|z| {
            absolute(&sub(&sub(&point(p[z].clone()), &sigma[z]), &div(&gamma[z], &n_point)))
        }));
        let denominator = combi(2 * int(n) - 1, int(n) - 1);
        samples.push(Sample {
            depth: n,
            central_record_probability: fr(BigInt::from(mass), BigInt::from(denominator)).to_string(),
            n_times_tv_interval: outward(&mul(&n_point, &distance)),
            n_squared_corrected_l1_interval: outward(&mul(&point(Fraction::from_int(n * n)), &corrected)),
        });
    }
    Central {
        independent_central_residue_vectors: checks,
        independent_central_residue_cells: checks * u64::try_from(Q).expect("small"),
        samples,
        scope: "Coefficient-record laws; actual-record transfer is the preceding written exponential theorem",
    }
}

#[derive(Serialize)]
struct PrefixRow {
    n: u64,
    prefix_length: u64,
    exact_tv: String,
    upper: String,
}

#[derive(Serialize)]
struct Instance {
    depth: u64,
    residue_depth: u64,
    tv_bound_interval: [String; 2],
    comparison: &'static str,
    population_enumerated: bool,
}

#[derive(Serialize)]
struct Prefix {
    pointwise_peak_checks: u64,
    exact_prefix_tv_checks: u64,
    informative_tv_bounds: u64,
    exit_likelihood_checks: u64,
    general_likelihood_remainder_checks: u64,
    rows: Vec<PrefixRow>,
    explicit_coarse_instance: Instance,
}

fn prefix_checks() -> Prefix {
    let (mut peak_checks, mut total_variations, mut informative) = (0u64, 0u64, 0u64);
    let mut rows = Vec::new();
    let sizes = [4u64, 8, 16, 32, 64, 128, 256];
    for n in sizes {
        let denominator = BigInt::from(combi(2 * int(n) - 1, int(n) - 1));
        let bn = fr(BigInt::from(combi(2 * int(n), int(n))), BigInt::from(4u8).pow(u32::try_from(n).unwrap()));
        let ms: BTreeSet<u64> = [1, 2, n / 4, n / 2, n - 2].into_iter().collect();
        for m in ms {
            let k = n - m - 1;
            let peak = fr(BigInt::from(combi(2 * int(k), int(k))), BigInt::from(4u8).pow(u32::try_from(k).unwrap())) / &bn;
            assert!(&peak * &peak <= fr(n, k));
            let (mut fair_mass, mut differences, mut central_mass) = (Fraction::zero(), Fraction::zero(), Fraction::zero());
            for s in m..=n + m {
                let c = BigInt::from(combi(int(s) - 1, int(m) - 1));
                let a = fr(c.clone(), BigInt::one() << s);
                let b = fr(c * BigInt::from(combi(2 * int(n) - int(s) - 1, int(n) - int(m) - 1)), denominator.clone());
                assert!(b <= &peak * &a);
                differences += (&a - &b).abs();
                fair_mass += a;
                central_mass += b;
                peak_checks += 1;
            }
            assert!(central_mass == Fraction::one());
            let tv = (differences + Fraction::one() - fair_mass) / frac(2);
            let bound = fr(m + 1, 2 * (n - m - 1));
            assert!(tv <= bound);
            total_variations += 1;
            informative += u64::from(bound < Fraction::one());
            rows.push(PrefixRow { n, prefix_length: m, exact_tv: tv.to_string(), upper: bound.to_string() });
        }
    }
    let mut exit_checks = 0u64;
    for n in sizes {
        for j in 1..=n / 2 {
            let h = bit_length(&pow3(j)) - 1;
            let top = (BigUint::one() << h) * combi(2 * int(n) - int(h) - 1, int(n) - int(j) - 1);
            let ratio_value = fr(BigInt::from(top), BigInt::from(combi(2 * int(n) - 1, int(n) - 1)));
            assert!(ratio_value <= frac(2) && (&ratio_value - Fraction::one()).abs() <= fr(6 * j * j, n));
            exit_checks += 1;
        }
    }
    let mut general_checks = 0u64;
    for j in 1..=32i64 {
        let ss: BTreeSet<i64> = [j, 2 * j, 4 * j, 8 * j].into_iter().collect();
        for s in ss {
            let n = 16 * s * s;
            let mut ratio_value = Fraction::one();
            for i in 1..=j {
                ratio_value *= ratio(n - i, n);
            }
            for i in 0..s - j {
                ratio_value *= ratio(n - i, n);
            }
            for i in 1..=s {
                ratio_value /= ratio(2 * n - i, 2 * n);
            }
            let d = bi(s) - bi(2 * j);
            let score = fr(bi(2 * j) + bi(3) * &d - &d * &d, 4);
            assert!(score.abs() <= frac(s * s));
            let deviation = (&ratio_value - Fraction::one() - &score / frac(n)).abs();
            assert!(deviation <= fr(bi(8) * BigInt::from(s).pow(4), bi(n) * bi(n)));
            general_checks += 1;
        }
    }
    let (n, m) = (4608i64, 64i64);
    let chi = frac(4) * frac((n + 1) * (n + 1) * (n + 1)) * ratio(3, 8).pow(n / 36);
    let coarse = frac(4)
        * (ratio(m + 1, n - m - 1) + ratio(78, n) + frac(36 * (4 * n + 1)) * r().pow(n / 2 + 1) + chi);
    assert!(coarse < ratio(1, 8));
    assert!(r().pow(256) < ratio(1, 1000));
    let e27 = BigInt::from(10u8).pow(27);
    let small = frac(4)
        * (ratio(65, 4543) + ratio(78, 4608) + fr(36 * 18433, e27) + fr(1, BigInt::one() << 128u32));
    assert!(small < ratio(1, 8));
    Prefix {
        pointwise_peak_checks: peak_checks,
        exact_prefix_tv_checks: total_variations,
        informative_tv_bounds: informative,
        exit_likelihood_checks: exit_checks,
        general_likelihood_remainder_checks: general_checks,
        rows,
        explicit_coarse_instance: Instance {
            depth: u64::try_from(n).unwrap(),
            residue_depth: u64::try_from(m).unwrap(),
            tv_bound_interval: outward(&point(coarse)),
            comparison: "<1/8",
            population_enumerated: false,
        },
    }
}

#[derive(Serialize)]
struct WordRow {
    depth: u64,
    coefficient_residue_counts: Vec<u64>,
    actual_residue_counts: Vec<u64>,
}

#[derive(Serialize)]
struct Words {
    valuation_words: u64,
    coefficient_record_words: u64,
    actual_record_words: u64,
    independent_exit_residue_cells: u64,
    positive_central_witness_lengths: u64,
    central_residue_rows: Vec<WordRow>,
    scope: &'static str,
}

fn is_odd(x: &BigInt) -> bool {
    (x % bi(2)).is_one()
}

fn word_checks(exits: &[Row], direct: &BTreeMap<u64, Vec<BigUint>>) -> Words {
    let max_total = 16u32;
    let mut full_exits: HashMap<(u64, usize), u64> = HashMap::new();
    let mut central_record: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut central_actual: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let (mut words, mut records, mut actual) = (0u64, 0u64, 0u64);
    for total_length in 1..=max_total {
        for word in compositions(total_length) {
            let n = u64::try_from(word.len()).unwrap();
            let (mut a_sum, mut b, mut offset) = (0u64, BigInt::zero(), 0u64);
            let mut first_exit: Option<u64> = None;
            for (j0, &a) in word.iter().enumerate() {
                let j = u64::try_from(j0).unwrap() + 1;
                b = (b << a) + BigInt::from(pow3(j - 1));
                a_sum += a;
                if j <= DEPTH {
                    offset = (offset + 3u64.pow(u32::try_from(j - 1).unwrap()) * inverse_two_power(a_sum)) % 9;
                }
                if first_exit.is_none() && (BigUint::one() << a_sum) < pow3(j) {
                    first_exit = Some(j);
                }
            }
            if first_exit == Some(n) {
                *full_exits.entry((n, ix(offset))).or_insert(0) += 1;
            }
            let modulus = BigInt::one() << (a_sum + 1);
            let inverse = inverse_mod_power_of_two(&BigInt::from(pow3(n)), a_sum + 1);
            let x = modp(&(((BigInt::one() << a_sum) - &b) * inverse), &modulus);
            assert!(x.is_positive() && is_odd(&x));
            let mut states = vec![x];
            for &a in word.iter().rev() {
                let v: BigInt = bi(3) * states.last().unwrap() + bi(1);
                let divisor: BigInt = BigInt::one() << a;
                assert!((&v % &divisor).is_zero() && is_odd(&(&v >> a)));
                states.push(&v >> a);
            }
            let y = states.last().unwrap().clone();
            let selected = first_exit.is_none();
            let is_actual = states[..states.len() - 1].iter().all(|s| y < *s);
            assert!(!is_actual || selected);
            if n >= DEPTH {
                assert!(BigInt::from(offset) == &y % bi(9));
            }
            records += u64::from(selected);
            actual += u64::from(is_actual);
            if n >= DEPTH && a_sum == 2 * n {
                let rec = central_record.entry(n).or_insert_with(|| vec![0; Q]);
                let act = central_actual.entry(n).or_insert_with(|| vec![0; Q]);
                if selected {
                    rec[ix(offset)] += 1;
                }
                if is_actual {
                    act[ix(offset)] += 1;
                }
            }
            words += 1;
        }
    }
    let mut exit_cells = 0u64;
    for row in exits {
        if row.h > u64::from(max_total) {
            break;
        }
        for (z, count) in row.counts.iter().enumerate() {
            assert!(BigUint::from(full_exits.get(&(row.j, z)).copied().unwrap_or(0)) == *count);
            exit_cells += 1;
        }
    }
    let mut rows = Vec::new();
    for (n, vector) in &central_record {
        if *n > DEPTH {
            let expected = &direct[n];
            assert!(vector.len() == expected.len() && vector.iter().zip(expected).all(|(a, b)| BigUint::from(*a) == *b));
        }
        rows.push(WordRow {
            depth: *n,
            coefficient_residue_counts: vector.clone(),
            actual_residue_counts: central_actual[n].clone(),
        });
    }
    // Positive actual central event via chronological (1,3,2,...,2).
    for n in 2..=128u64 {
        let mut word = vec![1u64, 3];
        word.extend(std::iter::repeat_n(2u64, ix(n - 2)));
        let (mut a_sum, mut b) = (0u64, BigInt::zero());
        for &a in &word {
            b = bi(3) * b + (BigInt::one() << a_sum);
            a_sum += a;
        }
        let modulus = BigInt::one() << (a_sum + 1);
        let inverse = inverse_mod_power_of_two(&BigInt::from(pow3(n)), a_sum + 1);
        let x = modp(&(((BigInt::one() << a_sum) - &b) * inverse), &modulus);
        let mut states = vec![x];
        for &a in &word {
            let v: BigInt = bi(3) * states.last().unwrap() + bi(1);
            let divisor: BigInt = BigInt::one() << a;
                assert!((&v % &divisor).is_zero() && is_odd(&(&v >> a)));
            states.push(&v >> a);
        }
        let last = states.last().unwrap();
        assert!(a_sum == 2 * n && states[..states.len() - 1].iter().all(|s| last < s) && *last > BigInt::one());
    }
    Words {
        valuation_words: words,
        coefficient_record_words: records,
        actual_record_words: actual,
        independent_exit_residue_cells: exit_cells,
        positive_central_witness_lengths: 127,
        central_residue_rows: rows,
        scope: "All positive words of total at most 16, plus the stated witness family",
    }
}

#[derive(Serialize)]
struct ExitRow {
    odd_count: u64,
    clock: u64,
    residue_counts: Vec<Big>,
}

#[derive(Serialize)]
struct ExitCounts {
    modulus: usize,
    max_exit_length: u64,
    max_exit_clock: u64,
    rows: Vec<ExitRow>,
}

#[derive(Serialize)]
struct Finite<'a> {
    response_intervals: &'a Response,
    central_counts: &'a Central,
    prefix_checks: &'a Prefix,
    actual_words: &'a Words,
}

#[derive(Serialize)]
struct Summary {
    new_kernel_roots: usize,
    reused_kernel_roots: usize,
    independent_exit_lengths: u64,
    independent_exit_residue_cells: u64,
    max_exit_clock: u64,
    central_residue_vectors: u64,
    exact_prefix_tv_checks: u64,
    informative_prefix_tv_bounds: u64,
    exit_likelihood_checks: u64,
    general_likelihood_remainders: u64,
    valuation_words: u64,
    actual_record_words: u64,
}

#[derive(Serialize)]
struct Report<'a> {
    status: &'static str,
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel: Kernel,
    authenticated_inputs: Ordered<Parent>,
    finite_summary: &'a Summary,
    written_claims: [&'static str; 6],
    external_mixing_used: bool,
    analytic_dependencies: [&'static str; 4],
    not_kernel_formalized: [&'static str; 3],
    not_proved: [&'static str; 6],
    commands: [String; 1],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Printed<'a> {
    status: &'static str,
    finite_summary: &'a Summary,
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
    let number = |v: String, name: &str| -> i64 { v.parse().unwrap_or_else(|_| panic!("{name} needs an integer")) };
    while let Some(arg) = args.next() {
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        let mut value = || inline.clone().or_else(|| args.next()).unwrap_or_else(|| panic!("{name} needs a value"));
        match name.as_str() {
            "--lean" => lean = Some(value()),
            "--threads" => threads = number(value(), "--threads"),
            _ => panic!("unrecognized argument {arg}"),
        }
    }
    let lean = lean.unwrap_or_else(|| {
        let home = env::var("HOME").expect("HOME is not set");
        format!("{home}/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
    });
    fs::create_dir_all(root(OUT)).unwrap();
    let parents = authenticate();
    let build = kernel(&lean, threads);
    println!("Kernel arithmetic passed.");
    let (cap, base, exits, direct) = gap_counts();
    let binary = binary_counts(cap);
    let finite_parent: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root("results/record-fair-transfer/finite-checks.json")).unwrap()).unwrap();
    let parent = &finite_parent["exit_certificate"];
    for (row, old) in exits.iter().zip(parent["counts"].as_array().expect("counts is a list")) {
        assert!(row.counts == binary[ix(row.j)]);
        let old_count: BigUint = old["count"].to_string().parse().expect("an integer count");
        assert!(row.j == old["odd_count"].as_u64().unwrap() && row.h == old["clock"].as_u64().unwrap());
        assert!(total(&row.counts) == old_count);
    }
    println!("Independent residue recurrences and parent exit counts passed.");
    let (response, sigma, gamma) = response_intervals(&base, &exits, parent);
    let central = central_checks(&base, &exits, &direct, &sigma, &gamma);
    let prefix = prefix_checks();
    let words = word_checks(&exits, &direct);
    let counts = ExitCounts {
        modulus: Q,
        max_exit_length: N,
        max_exit_clock: cap,
        rows: exits
            .iter()
            .map(|row| ExitRow {
                odd_count: row.j,
                clock: row.h,
                residue_counts: row.counts.iter().cloned().map(Big).collect(),
            })
            .collect(),
    };
    fs::write(root(OUT).join("exit-residues.json"), pretty(&counts) + "\n").unwrap();
    let finite = Finite {
        response_intervals: &response,
        central_counts: &central,
        prefix_checks: &prefix,
        actual_words: &words,
    };
    fs::write(root(OUT).join("finite-checks.json"), pretty(&finite) + "\n").unwrap();
    let summary = Summary {
        new_kernel_roots: build.new_roots,
        reused_kernel_roots: build.reused_roots_audited.len(),
        independent_exit_lengths: N,
        independent_exit_residue_cells: N * u64::try_from(Q).expect("small"),
        max_exit_clock: cap,
        central_residue_vectors: central.independent_central_residue_vectors,
        exact_prefix_tv_checks: prefix.exact_prefix_tv_checks,
        informative_prefix_tv_bounds: prefix.informative_tv_bounds,
        exit_likelihood_checks: prefix.exit_likelihood_checks,
        general_likelihood_remainders: prefix.general_likelihood_remainder_checks,
        valuation_words: words.valuation_words,
        actual_record_words: words.actual_record_words,
    };
    let mut files: Vec<String> = [
        "docs/RECORD-RESIDUE-RESPONSE.md",
        "lean/RecordResidueResponse.lean",
        "src/bin/verify-record-residue-response.rs",
        "lean/RecordFairTransfer.lean",
        "lean/CentralBridgeDensity.lean",
        "lean/RecordCorrectionTail.lean",
        "lean/SyracuseEnergy.lean",
        "lean/RecordTiltSingularity.lean",
        "docs/RECORD-FAIR-TRANSFER.md",
        "src/record_fair_transfer.rs",
        "src/record_stationarity.rs",
        "results/record-fair-transfer/finite-checks.json",
        "results/record-residue-response/axioms.txt",
        "results/record-residue-response/finite-checks.json",
        "results/record-residue-response/exit-residues.json",
    ]
    .iter()
    .map(|f| f.to_string())
    .collect();
    files.extend(parents.0.iter().map(|(name, _)| format!("results/{name}/verification.json")));
    let rec = Report {
        status: "passed",
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel: build,
        authenticated_inputs: parents,
        finite_summary: &summary,
        written_claims: [
            "Central actual residue law approaches stationary projections at O((m+1)/n) for m=o(n)",
            "Fixed-depth normalized law has the stated signed first-order correction and O(n^-2) remainder",
            "For every m=o(n^(1/4)), the first-order signed expansion has o(1/n) L1 remainder",
            "The consistent signed correction has L1 norm at most 8*(m+3/4*sqrt(2m)+13) at depth m",
            "The fixed-depth 1/n rate is sharp already modulo three",
            "No gap-bias sequence approaching 1/2 absorbs the correction modulo nine to o(1/n)",
        ],
        external_mixing_used: false,
        analytic_dependencies: [
            "Written negative-binomial counting and prefix-likelihood bounds",
            "Previous written first-exit and exponential actual-record transfer",
            "Written geometric remainders and termwise differentiation near bias 1/2",
            "Written finite-product expansion and normalization",
        ],
        not_kernel_formalized: [
            "Probability and counting interpretation of the recurrences",
            "Infinite tails, differentiability and asymptotic measure expansions",
            "Complete total-variation theorems and nearby-bias obstruction",
        ],
        not_proved: [
            "Full-depth central stationary limit without joint mixing",
            "Uniform lifting inside the retained coarse classes",
            "Uniform second-order control as residue depth grows",
            "A finite-variation derivative measure on all ternary integers",
            "Control of every exceptional deterministic trajectory",
            "Exclusion of all cycles or divergence",
        ],
        commands: [format!("cargo run --release --locked --bin verify-record-residue-response -- --threads {threads}")],
        sha256: Ordered(files.iter().map(|f| (f.clone(), sha(&root(f)))).collect()),
    };
    fs::write(root(OUT).join("verification.json"), pretty(&rec) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Printed {
            status: "passed",
            finite_summary: &summary,
            manifest_entries: files.len(),
            conjecture_status: "unresolved",
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Python: `outward((F(1,3), F(2,3)))` and a negative interval.
    #[test]
    fn outward_rounds_away() {
        assert_eq!(outward(&(ratio(1, 3), ratio(2, 3))), ["3333333333333/10000000000000", "6666666666667/10000000000000"]);
        assert_eq!(outward(&(ratio(-1, 3), ratio(0, 1))), ["-1666666666667/5000000000000", "0"]);
    }

    #[test]
    fn inverses() {
        assert_eq!(inverse_mod_power_of_two(&bi(3), 5), bi(11));
        assert_eq!(inverse_mod_power_of_two(&bi(27), 17) * bi(27) % (BigInt::one() << 17u32), BigInt::one());
        assert_eq!(inverse_two_power(0), 1);
        assert_eq!(inverse_two_power(3), 8);
    }

    #[test]
    fn interval_arithmetic() {
        let x = (ratio(-1, 2), ratio(1, 3));
        assert_eq!(absolute(&x), (frac(0), ratio(1, 2)));
        assert_eq!(mul(&x, &(frac(2), frac(3))), (ratio(-3, 2), frac(1)));
        assert_eq!(div(&x, &(frac(2), frac(4))), (ratio(-1, 4), ratio(1, 6)));
    }
}
