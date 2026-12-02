//! Checks the actual correction-weight refinements, moments and finite energies: exact
//! reciprocal affine moments through depth 18 against direct trajectories, the infinite
//! large-jump family (members 1..128), exact finite energy enclosures at seven offsets, and
//! fresh Lean builds of the kernel theorems.
//!
//! Kernel arithmetic, independent finite checks and written infinite energy arguments have
//! separate scopes. No bounded-energy subsequence or universal eventual periodicity is inferred
//! from these computations. It replaced `verify_escape_weight_refinements.py` and produces the
//! same output.

use collatz_search::python_dict::Counter;
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-escape-weight-refinements.rs";
const SOURCE: &str = "lean/EscapeWeightRefinements.lean";
const SOURCES: [&str; 3] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean", SOURCE];
const THEOREMS: [&str; 21] = [
    "even_refinement", "odd_refinement", "scale_identity",
    "scaled_orbit_identity", "correction_identity", "data_lift",
    "data_children", "scale_mass", "correction_mass", "orbit_add",
    "weight_add", "cycle_one", "zero_data", "halving_data", "lifted_one",
    "family_first_five", "family_target_two", "family_common_clock",
    "family_shell", "family_seed_equation", "two_step_jump_bound",
];
const OFFSETS: [usize; 7] = [0, 4, 8, 16, 32, 48, 64];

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

/// An integer of any size, written as a JSON number.
struct Big(BigInt);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).expect("a JSON number").serialize(serializer)
    }
}

fn big<T: Into<BigInt>>(x: T) -> Big {
    Big(x.into())
}

/// `[numerator, denominator]` of the fraction.
fn ratio(q: &Fraction) -> [Big; 2] {
    [Big(q.numerator().clone()), Big(q.denominator().clone())]
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

fn shortcut(n: u128) -> u128 {
    if n & 1 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

/// `t` steps of the shortcut map: the endpoint and the number of odd steps.
fn direct(t: usize, n: u128) -> (u128, usize) {
    let (mut x, mut a) = (n, 0usize);
    for _ in 0..t {
        a += usize::from(x & 1 == 1);
        x = shortcut(x);
    }
    (x, a)
}

fn direct_big(t: usize, n: &BigUint) -> (BigUint, u64) {
    let (mut x, mut a) = (n.clone(), 0u64);
    for _ in 0..t {
        if x.bit(0) {
            a += 1;
            x = (x * 3u8 + 1u8) >> 1usize;
        } else {
            x >>= 1usize;
        }
    }
    (x, a)
}

fn pow3(a: usize) -> BigUint {
    BigUint::from(3u8).pow(u32::try_from(a).expect("small exponent"))
}

fn index(x: u128) -> usize {
    usize::try_from(x).expect("fits in usize")
}

#[derive(Serialize)]
struct MomentRow {
    depth: usize,
    scale_mass: u128,
    correction_mass: u128,
    reciprocal_offset_mass: [Big; 2],
}

fn moment_checks(counts: &mut Counter) -> Vec<MomentRow> {
    let max_depth = 18usize;
    // Endpoint, odd count, scale D, correction Q at depth zero.
    let mut state: [Vec<u64>; 4] = [vec![0], vec![0], vec![1], vec![0]];
    let mut rows = Vec::new();
    let u = |v: u64| u128::from(v);
    for t in 1..=max_depth {
        let half: u128 = 1 << (t - 1);
        let mut child: [Vec<u64>; 4] = std::array::from_fn(|_| vec![0u64; index(2 * half)]);
        let p3: Vec<u128> = (0..=t).map(|a| 3u128.pow(u32::try_from(a).unwrap())).collect();
        for r in 0..index(half) {
            let (x, a, d, q) = (u(state[0][r]), index(u(state[1][r])), u(state[2][r]), u(state[3][r]));
            let (mut local_d, mut local_q) = (0u128, 0u128);
            for bit in 0..2u128 {
                let before = add(x, mul(bit, p3[a]));
                let odd = before & 1;
                let (xx, aa, rr) = (shortcut(before), a + index(odd), add(u128::try_from(r).unwrap(), mul(bit, half)));
                let dd = p3[t - aa];
                let bb = mul(1 << t, xx).checked_sub(mul(p3[aa], rr)).expect("nonnegative");
                let qq = mul(bb, dd);
                assert!((dd, qq) == if odd == 1 { (d, add(mul(3, q), mul(half, d))) } else { (mul(3, d), mul(3, q)) });
                assert!(mul(dd, p3[aa]) == p3[t]);
                assert!(mul(mul(dd, 1 << t), xx) == add(mul(p3[t], rr), qq));
                let rr = index(rr);
                for (column, value) in child.iter_mut().zip([xx, u128::try_from(aa).unwrap(), dd, qq]) {
                    column[rr] = u64::try_from(value).expect("fits the array type");
                }
                local_d = add(local_d, dd);
                local_q = add(local_q, qq);
                counts.add("exact_reciprocal_affine_data_rows", 1);
            }
            assert!((local_d, local_q) == (mul(4, d), add(mul(6, q), mul(half, d))));
            counts.add("paired_reciprocal_moment_identities", 1);
        }
        state = child;
        let mass_d: u128 = state[2].iter().map(|&v| u(v)).sum();
        let mass_q: u128 = state[3].iter().map(|&v| u(v)).sum();
        assert!(mass_d == 4u128.pow(u32::try_from(t).unwrap()));
        assert!(add(mul(2, mass_q), 6u128.pow(u32::try_from(t).unwrap())) == 8u128.pow(u32::try_from(t).unwrap()));
        counts.add("complete_reciprocal_moment_pairs", 1);
        let mut sample: BTreeSet<u128> = (0..(2 * half).min(2048)).collect();
        sample.extend((0..64u128).map(|j| (7919 * j + 104729) % (2 * half)));
        sample.insert(2 * half - 1);
        for &r in &sample {
            assert!(direct(t, r) == (u(state[0][index(r)]), index(u(state[1][index(r)]))));
            counts.add("independent_direct_residue_paths", 1);
        }
        for r in BTreeSet::from([0, 1, half - 1, half, 2 * half - 1]) {
            for block in [1u128, 5, 1 << 20] {
                let n = add(mul(1 << t, block), r);
                let (x, a) = direct(t, n);
                let ri = index(r);
                let a_r = index(u(state[1][ri]));
                assert!((x, a) == (add(u(state[0][ri]), mul(p3[a_r], block)), a_r));
                let lead = mul(1 << t, x).checked_sub(mul(p3[a], n)).expect("nonnegative");
                assert!(mul(lead, p3[t - a]) == u(state[3][ri]));
                counts.add("independent_lifted_corrections", 1);
            }
        }
        rows.push(MomentRow {
            depth: t,
            scale_mass: mass_d,
            correction_mass: mass_q,
            reciprocal_offset_mass: ratio(&Fraction::new(BigInt::from(mass_q), BigInt::from(p3[t]))),
        });
        println!("Exact reciprocal affine moments passed: {t}");
    }
    rows
}

#[derive(Serialize)]
struct FamilyRow {
    j: u64,
    parent: Big,
    target: Big,
    level: u64,
    time: u64,
    parent_minus_odd_child: [Big; 2],
}

fn family_checks(counts: &mut Counter) -> Vec<FamilyRow> {
    let mut rows = Vec::new();
    let one = BigUint::from(1u8);
    for j in 1..=128u64 {
        let ji = usize::try_from(j).unwrap();
        let power = BigUint::from(64u8).pow(u32::try_from(j).unwrap());
        let u = (&power - 1u8) / 9u8;
        assert!(&u * 9u8 + 1u8 == power);
        let (n, q, k, t) = (&u * 8u8, &u * 24u8 + 2u8, 6 * ji - 1, 6 * ji + 5);
        let a_big = pow3(3 * ji - 1);
        assert!((&one << k) <= n && n < (&one << (k + 1)));
        assert!(direct_big(5, &n) == ((&one << (6 * ji - 2)) + 1u8, 2));
        assert!(direct_big(t - 2, &n) == (&a_big + 1u8, j * 3 + 1));
        assert!(direct_big(t - 2, &q) == (one.clone(), 1));
        let (xn, an) = direct_big(t, &n);
        let (xq, aq) = direct_big(t, &q);
        let (xo, ao) = direct_big(t + 1, &(&n * 2u8 + 1u8));
        assert!((xq.clone(), aq) == (one.clone(), 2) && (xo.clone(), ao) == (one.clone(), 3));
        let parent = Fraction::new(BigInt::from(pow3(usize::try_from(an).unwrap())), BigInt::from(xn * 64u8));
        let child = Fraction::new(BigInt::from(pow3(usize::try_from(ao).unwrap())), BigInt::from(xo * 64u8));
        assert!(child == Fraction::new(27, 64));
        let expected = if j % 2 == 0 {
            Fraction::new(BigInt::from(&a_big * 9u8), BigInt::from((&a_big + 1u8) * 16u8))
        } else {
            Fraction::new(BigInt::from(&a_big * 27u8), BigInt::from((&a_big * 3u8 + 5u8) * 16u8))
        };
        assert!(parent == expected);
        let jump = &parent - &child;
        assert!(Fraction::new(27, 512) <= jump && jump < Fraction::new(9, 64));
        counts.add("independent_large_jump_family_members", 1);
        if j <= 8 || [16, 32, 64, 128].contains(&j) {
            rows.push(FamilyRow {
                j,
                parent: big(n),
                target: big(q),
                level: u64::try_from(k).unwrap(),
                time: u64::try_from(t).unwrap(),
                parent_minus_odd_child: ratio(&jump),
            });
        }
    }
    for a in (9u128..8192).step_by(2) {
        let (x, an) = direct(2, a + 1);
        assert!(mul(27, x) <= mul(mul(8, a), 3u128.pow(u32::try_from(an).unwrap())));
        counts.add("independent_two_step_jump_bounds", 1);
    }
    rows
}

#[derive(Serialize)]
struct EnergyRow {
    offset: usize,
    level: usize,
    energy_lower: [Big; 2],
    energy_upper: [Big; 2],
    partial_sum_lower: [Big; 2],
    partial_sum_upper: [Big; 2],
    display_only_partial_interval: [PyFloat; 2],
}

#[derive(Serialize)]
struct Certificate {
    #[serde(rename = "E_0_upper_using_written_all_depth_tail")]
    e0_upper: [Big; 2],
    #[serde(rename = "E_16_finite_partial_lower")]
    e16_lower: [Big; 2],
    strict_comparisons: [&'static str; 2],
    scope: &'static str,
}

#[derive(Serialize)]
struct Energy {
    offsets: [usize; 7],
    maximum_level: usize,
    positive_source_limit_exclusive: usize,
    precision: u64,
    rows: Vec<EnergyRow>,
    noncontraction_certificate: Certificate,
}

fn float_of(q: &Fraction) -> PyFloat {
    PyFloat(python_float::quotient(q.numerator(), q.denominator()))
}

/// `Fraction(3**a, 2**s * x)`.
fn weight(a: usize, s: usize, x: u128) -> Fraction {
    Fraction::new(BigInt::from(pow3(a)), BigInt::from(BigUint::from(1u8) << s) * BigInt::from(x))
}

fn energy_checks(counts: &mut Counter) -> Energy {
    let max_level = 12usize;
    let precision: u64 = 1 << 60;
    let limit = 1usize << (max_level + 2);
    let mut low = vec![vec![0u64; limit]; OFFSETS.len()];
    let mut high = vec![vec![0u64; limit]; OFFSETS.len()];
    let powers: Vec<BigUint> = (0..OFFSETS[6] + max_level + 3).map(pow3).collect();
    for n in 1..limit {
        let k = usize::try_from(usize::BITS - n.leading_zeros()).unwrap() - 1;
        let (mut x, mut a, mut ci) = (u128::try_from(n).unwrap(), 0usize, 0usize);
        for t in 0..k + OFFSETS[6] + 1 {
            if t == k + OFFSETS[ci] {
                let num = &powers[a];
                let den = (BigUint::from(1u8) << OFFSETS[ci]) * BigUint::from(x);
                assert!(*num > BigUint::from(0u8) && *num <= den);
                let top = BigUint::from(precision) * num;
                let (floor, rem) = (&top / &den, &top % &den);
                let floor = u64::try_from(floor).expect("fits the array type");
                low[ci][n] = floor;
                high[ci][n] = floor + u64::from(rem != BigUint::from(0u8));
                counts.add("exact_finite_weight_enclosures", 1);
                ci += 1;
                if ci == OFFSETS.len() {
                    break;
                }
            }
            a += usize::from(x & 1 == 1);
            x = shortcut(x);
        }
    }

    let (mut rows, mut totals) = (Vec::new(), Vec::new());
    let prec = BigInt::from(precision);
    let half = Fraction::new(1, 2);
    for (ci, &s) in OFFSETS.iter().enumerate() {
        let (mut total_low, mut total_high) = (Fraction::zero(), Fraction::zero());
        for k in 0..=max_level {
            let (lo, hi) = (1usize << k, 1usize << (k + 1));
            let (mut elow, mut ehigh) = (BigInt::from(0), BigInt::from(0));
            let (mut weighted_low, mut weighted_high) = (BigInt::from(0), BigInt::from(0));
            for n in lo..hi {
                assert!(low[ci][2 * n] == low[ci][n] && high[ci][2 * n] == high[ci][n]);
                let dl = i128::from(low[ci][2 * n + 1]) - i128::from(high[ci][n]);
                let du = i128::from(high[ci][2 * n + 1]) - i128::from(low[ci][n]);
                assert!(dl <= du);
                if dl * du > 0 {
                    elow += BigInt::from((dl * dl).min(du * du));
                }
                ehigh += BigInt::from((dl * dl).max(du * du));
                weighted_low += BigInt::from(n) * BigInt::from(low[ci][n]);
                weighted_high += BigInt::from(n) * BigInt::from(high[ci][n]);
                counts.add("exact_binary_energy_cells", 1);
                if n < lo + 8 || n % 1021 == 0 {
                    let nn = u128::try_from(n).unwrap();
                    let (xp, ap) = direct(s + k, nn);
                    let (xe, ae) = direct(s + k + 1, 2 * nn);
                    let (xo, ao) = direct(s + k + 1, 2 * nn + 1);
                    let (p, e, o) = (weight(ap, s, xp), weight(ae, s, xe), weight(ao, s, xo));
                    assert!(p == e);
                    let two = Fraction::new(2, 1);
                    assert!((&o - &p).pow(2) / &two == (o.pow(2) - p.pow(2)) / &two - &p * (&o - &p));
                    for (idx, vv) in [(n, &p), (2 * n, &e), (2 * n + 1, &o)] {
                        assert!(Fraction::new(low[ci][idx], precision) <= *vv && *vv <= Fraction::new(high[ci][idx], precision));
                    }
                    counts.add("independent_fraction_energy_cells", 1);
                }
            }
            let denom = &prec * &prec * BigInt::from(hi);
            let lower = Fraction::new(elow, denom.clone());
            let upper = Fraction::new(ehigh, denom);
            assert!(Fraction::zero() <= lower && lower <= upper && upper <= &half + Fraction::new(2, precision));
            total_low += &lower;
            total_high += &upper;
            let scale = &prec * BigInt::from(lo) * BigInt::from(lo);
            let loss_lo = Fraction::one() - Fraction::new(weighted_high, scale.clone());
            let loss_hi = Fraction::one() - Fraction::new(weighted_low, scale);
            let loss_bound = &half * Fraction::new(8, 3).pow(i64::try_from(s).unwrap()) * Fraction::new(2, 3).pow(i64::try_from(k).unwrap());
            assert!(loss_lo <= loss_hi && loss_hi <= loss_bound);
            counts.add("finite_mean_loss_bounds", 1);
            rows.push(EnergyRow {
                offset: s,
                level: k,
                energy_lower: ratio(&lower),
                energy_upper: ratio(&upper),
                partial_sum_lower: ratio(&total_low),
                partial_sum_upper: ratio(&total_high),
                display_only_partial_interval: [float_of(&total_low), float_of(&total_high)],
            });
        }
        assert!(&total_high - &total_low < Fraction::new(4 * i64::try_from(max_level + 1).unwrap(), precision));
        totals.push((total_low, total_high));
        println!("Exact finite energy enclosures passed at offset: {s}");
    }
    let kk = i64::try_from(max_level + 1).unwrap();
    let zero_tail_bound = &half * Fraction::new(1, 4).pow(kk) + Fraction::new(21, 4) * Fraction::new(2, 3).pow(kk);
    assert!(&totals[0].1 + &zero_tail_bound < Fraction::new(1, 7));
    assert!(totals[3].0 > Fraction::new(1, 4));
    Energy {
        offsets: OFFSETS,
        maximum_level: max_level,
        positive_source_limit_exclusive: limit,
        precision,
        rows,
        noncontraction_certificate: Certificate {
            e0_upper: ratio(&(&totals[0].1 + &zero_tail_bound)),
            e16_lower: ratio(&totals[3].0),
            strict_comparisons: ["E_0 < 1/7", "E_16 > 1/4"],
            scope: "This disproves monotone energy contraction, not a larger bound independent of offset.",
        },
    }
}

#[derive(Serialize)]
struct Finite {
    moment_rows: Vec<MomentRow>,
    jump_family_rows: Vec<FamilyRow>,
    energy: Energy,
    counts: Counter,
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

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-escape-refinement-")`.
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
    let path = env::temp_dir().join(format!("collatz-escape-refinement-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean(root: &Path, out: &Path) -> (String, Vec<Build>) {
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
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", &directory.0)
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
            let mut names: Vec<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let mut expected: Vec<String> = THEOREMS.iter().map(|t| format!("EscapeWeightRefinements.{t}")).collect();
            names.sort();
            names.dedup();
            expected.sort();
            assert!(names == expected);
            assert!(roots.len() == THEOREMS.len());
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
struct ExternalScope {
    fixed_offset_bounds_and_jump_family: &'static str,
    exclusion_criterion: &'static str,
    natural_passage_premise_used: bool,
    external_modules_rebuilt: bool,
    operator_sources_reviewed_not_adopted: [&'static str; 2],
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: Ordered<usize>,
    kernel_scope: [&'static str; 3],
    written_scope: [&'static str; 6],
    finite_scope: Counter,
    external_scope: ExternalScope,
    not_proved: [&'static str; 2],
    sha256: Ordered<String>,
}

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
    let out = root.join("results/escape-weight-refinements");
    fs::create_dir_all(&out).unwrap();
    let prior = [
        "results/grade-weight-moments/verification.json",
        "results/weighted-dissipation/verification.json",
        "results/dyadic-coalescence-defects/verification.json",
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
    let (version, builds) = build_lean(&root, &out);
    let mut counts = Counter::new();
    let moment_rows = moment_checks(&mut counts);
    let jump_family_rows = family_checks(&mut counts);
    let energy = energy_checks(&mut counts);
    let finite = Finite { moment_rows, jump_family_rows, energy, counts: counts.clone() };
    fs::write(out.join("replay.json"), json_text(&finite)).unwrap();
    let mut files: Vec<String> = [
        "CollatzAffine.lean", "lean/CoalescenceTail.lean", SOURCE, SELF_PATH,
        "docs/ESCAPE-WEIGHT-REFINEMENTS.md", "docs/GRADE-WEIGHT-MOMENTS.md",
        "docs/WEIGHTED-DISSIPATION.md", "docs/PREDECESSOR-DENSITY-REVIEW.md",
    ]
    .map(String::from)
    .to_vec();
    files.extend(prior.map(String::from));
    files.push("results/predecessor-density-review/verification.json".to_string());
    files.push("results/escape-weight-refinements/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: Ordered(prior_counts),
        kernel_scope: [
            "Exact even and odd refinement arithmetic for actual shortcut paths.",
            "All-depth reciprocal affine identities, periodicity, and moment formula.",
            "An infinite integer family with explicit paired endpoints, odd counts, source shells, and a two-step jump bound.",
        ],
        written_scope: [
            "A geometric tail bound at each fixed offset, yielding E_s <= 3s/2+23/4.",
            "The actual fixed-offset jump family has parent-minus-odd-child jump at least 27/512 and limit 9/64.",
            "Finite exact energy enclosures plus the written tail prove E_0<1/7 and E_16>1/4.",
            "A convergent dyadic-prefix indicator invariant under actual Collatz has constant zero-or-one scaling limit and natural density.",
            "Finite limiting escape-weight squared variation would exclude divergence using packing and external PLD, without the natural-passage premise.",
            "A bounded subsequence of E_s at offsets tending to infinity would suffice by Fatou; no such bound is proved.",
        ],
        finite_scope: counts,
        external_scope: ExternalScope {
            fixed_offset_bounds_and_jump_family: "No external dependencies.",
            exclusion_criterion: "Previously replayed target-dependent PLD; previous packing argument remains written.",
            natural_passage_premise_used: false,
            external_modules_rebuilt: false,
            operator_sources_reviewed_not_adopted: ["https://arxiv.org/html/2106.11859v9", "https://arxiv.org/html/2303.03203v1"],
        },
        not_proved: [
            "liminf_(s to infinity) E_s < infinity, or finite limiting escape-weight energy.",
            "No divergent positive orbit, exclusion of other cycles, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root.join(f)))).collect()),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: actual escape-weight refinements; full Collatz remains unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}
