//! Exact arithmetic and finite occupation laws for all count returns: the persistent return
//! family, finite inverse Bernoulli and generating-function constants, the complete finite
//! even-period occupation law with ternary projections and integer interval bounds, after
//! authenticating three prior records, with fresh Lean builds of ten files. The exponential cycle
//! moment and all infinite density conclusions stay written arguments. It reproduces the output
//! of the Python script `verify_return_occupation_density.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Serialize, Serializer};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/return-occupation-density";
const SELF_PATH: &str = "src/bin/verify-return-occupation-density.rs";
const SOURCE: &str = "lean/ReturnOccupationDensity.lean";
const SOURCES: [&str; 10] = ["CollatzAffine.lean", "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean", "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean", "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean", "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean", SOURCE];
const PRIOR: [&str; 3] = ["results/return-correction-moments/verification.json",
    "results/return-image-bounds/verification.json",
    "results/reversal-persistence/verification.json"];
const THEOREMS: [&str; 15] = ["return_class", "family_early_return", "weight_prefix_mono",
    "power_pair_no_return", "geometric_drift_arithmetic", "inverse_bernoulli_step",
    "inverse_bernoulli", "exponential_linearization", "attempt_denominator",
    "failed_attempt_contraction", "half_root_constants", "total_attempt_constant",
    "return_weight_bound", "return_level_mass", "cumulative_column_bound"];

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

/// A big integer written as a JSON number.
struct N(BigInt);

impl Serialize for N {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number: serde_json::Number = serde_json::from_str(&self.0.to_string()).unwrap();
        number.serialize(serializer)
    }
}

/// `[x.numerator, x.denominator]`.
fn rational(x: &Fraction) -> [N; 2] {
    [N(x.numerator().clone()), N(x.denominator().clone())]
}

fn big(n: impl Into<BigInt>) -> BigInt {
    n.into()
}

fn fr(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn pw(base: u32, e: u32) -> BigInt {
    BigInt::from(base).pow(e)
}

fn sh(e: u32) -> BigInt {
    BigInt::one() << e
}

/// `(3*n+1)//2 if n & 1 else n//2` for n >= 0.
fn step(n: &BigInt) -> BigInt {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1u32 } else { n >> 1u32 }
}

type Visit = (u32, u32, BigInt, BigInt);

fn direct_pair(n: &BigInt, horizon: u32) -> Vec<Visit> {
    let (mut x, mut y, mut a, mut b) = (n.clone(), n + 1u32, 0u32, 0u32);
    let mut visits = Vec::new();
    for t in 1..=horizon {
        a += u32::from(x.bit(0));
        b += u32::from(y.bit(0));
        x = step(&x);
        y = step(&y);
        if a == b {
            visits.push((t, a, x.clone(), y.clone()));
            if x == y {
                break;
            }
        }
    }
    visits
}

#[derive(Serialize)]
struct FamilyRow {
    j: u32,
    source_binary_level: u32,
    first_return: [u32; 3],
    last_checked_pair_clock_without_second_return: u32,
    guaranteed_negative_cost: [N; 2],
}

fn family_checks(counts: &mut Counter) -> Vec<FamilyRow> {
    let qs = (0..4096u32).map(BigInt::from)
        .chain((16..=256u32).step_by(16).map(|j| sh(j) + j));
    for q in qs {
        let visits = direct_pair(&(&q * 64u32 + 48u32), 6);
        assert!(visits == [(6, 2, &q * 9u32 + 8u32, &q * 9u32 + 7u32)]);
        counts.add("direct_fixed_return_cylinders", 1);
    }
    let mut rows = Vec::new();
    for j in (2..34u32).step_by(2) {
        let n = (pw(64, j) - 1u32) * 8u32 / 9u32;
        let (k, a) = (6 * j - 1, 3 * j - 1);
        let visits = direct_pair(&(&n * 2u32), 6 + 3 * a - 2);
        assert!(visits == [(6, 2, sh(2 * a) + 1u32, sh(2 * a))]);
        counts.add("full_persistent_second_excursions", 1);
        let (mut x, mut y, mut ax, mut ay) = (n.clone(), &n * 3u32 + 2u32, 0u32, 0u32);
        for _ in 0..k + 6 {
            ax += u32::from(x.bit(0));
            ay += u32::from(y.bit(0));
            x = step(&x);
            y = step(&y);
        }
        let mut negative_cost = Fraction::zero();
        for h in 0..3 * j - 4 {
            let p = fr(pw(3, ax), sh(6 + h) * &x);
            let b = fr(pw(3, ay + 1), sh(6 + h) * &y);
            assert!(p >= fr(1, 2) && b <= fr(27, 64));
            assert!(&p * (&p - &b) >= fr(5, 128));
            negative_cost += &p * (&p - &b);
            counts.add("exact_persistent_drift_offsets", 1);
            ax += u32::from(x.bit(0));
            ay += u32::from(y.bit(0));
            x = step(&x);
            y = step(&y);
        }
        assert!(negative_cost >= fr(5 * (3 * j - 4), 128));
        rows.push(FamilyRow {
            j,
            source_binary_level: k,
            first_return: [6, 2, 1],
            last_checked_pair_clock_without_second_return: 6 + 3 * a - 2,
            guaranteed_negative_cost: rational(&fr(5 * (3 * j - 4), 128)),
        });
    }
    rows
}

#[derive(Serialize)]
struct Arithmetic {
    failure_probability_exponent: u32,
    cycle_moment_base: &'static str,
    cycle_moment_upper: &'static str,
    scope: &'static str,
}

fn arithmetic_checks(counts: &mut Counter) -> Arithmetic {
    let zero = BigInt::zero();
    for m in 0..33u32 {
        for a in 0..9u32 {
            for b in 0..65u32 {
                let (bb, aa) = (big(b), big(a));
                let pos = |v: BigInt| if v.is_negative() { zero.clone() } else { v };
                assert!(pos(&bb - (m + 1) * a) * (&bb + &aa) <= &bb * pos(&bb - m * a));
                assert!(pos(&bb - m * a) * (&bb + &aa).pow(m) <= bb.pow(m + 1));
                counts.add("inverse_bernoulli_checks", 1);
                if b > 0 && 2 * m * a <= b {
                    assert!(&bb * (&bb + &aa).pow(m) <= (&bb + 2 * m * a) * bb.pow(m));
                    counts.add("exponential_linearization_checks", 1);
                }
            }
        }
    }
    for q in 1..129i64 {
        for p in 0..=q {
            assert!(2048 * q <= 4096 * q - 399 * p);
            assert!(280 * p <= 4096 * q);
            let lhs = big(2 * (4096 * q + 280 * p)) * big(4096 * q - 3296 * p);
            let rhs = big(4096i64 * 4096 * q * (2 * q - p));
            assert!(&lhs + big(7_929_856i64 * p * q) + big(1_845_760i64 * p * p) == rhs);
            assert!(lhs <= rhs);
            counts.add("failed_attempt_rational_comparisons", 1);
        }
    }
    assert!(140 * 140 < 2 * 101 * 101 && 3 * 140 * 140 < 2 * 172 * 172);
    assert!(fr(101 + 172, 280) == fr(39, 40));
    assert!((4096 + 280) * (4096 + 800) <= 2 * 4096 * 4096);
    let b = sh(5192);
    assert!(&b * (&b + 1u32).pow(140) <= (&b + 280u32) * b.pow(140));
    assert!(big(800) * (&b - 399u32) >= big(400) * &b);
    counts.add("explicit_cycle_constant_checks", 5);
    for denominator in 4..101i64 {
        for numerator in 1..denominator {
            let gamma = fr(numerator, denominator);
            if fr(1, 4) <= gamma && gamma < fr(1, 2) {
                let moment = fi(1) + fi(7) * &gamma / (fi(1) - fi(2) * &gamma);
                assert!(fi(2) * moment <= fi(7) / (fi(1) - fi(2) * &gamma));
                counts.add("near_half_moment_constant_checks", 1);
            }
        }
    }
    Arithmetic {
        failure_probability_exponent: 5180,
        cycle_moment_base: "1+2^-5192",
        cycle_moment_upper: "2^5182",
        scope: "Exact rational and integer comparisons; infinite cycle probability proof is written.",
    }
}

/// One nonfused return prefix of the all-return tree.
struct Rec {
    t: u32,
    r: u64,
    a: u32,
    x: u128,
    y: u128,
    d: u128,
    j: u32,
}

#[derive(Serialize)]
struct PrefixRow {
    horizon: u32,
    nonfused_prefixes: usize,
    nonfused_return_occupation: [N; 2],
    unfused_even_prefixes: usize,
    fused_mass: [N; 2],
}

#[derive(Serialize)]
struct Occupation {
    horizon: u32,
    rows: Vec<PrefixRow>,
    largest_return_index: u32,
    first_return_prefixes: usize,
    later_return_prefixes: usize,
    scope: &'static str,
}

fn u(v: &BigInt) -> u128 {
    v.to_u128().expect("fits in 128 bits")
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

fn tot(values: impl Iterator<Item = u128>) -> u128 {
    values.fold(0, add)
}

fn p3(e: u32) -> u128 {
    u(&pw(3, e))
}

fn pow_u(base: u128, e: u32) -> u128 {
    (0..e).fold(1, |acc, _| mul(acc, base))
}

type Live = (u64, BigInt, BigInt, u32, u32, u32);

fn occupation_prefixes(counts: &mut Counter) -> (Vec<Rec>, Occupation) {
    let horizon = 16u32;
    // (r, x, y, a, b, j) after the first step, even source.
    let mut live: Vec<Live> = vec![(0, big(0), big(2), 0, 1, 0)];
    let (mut records, mut fusions, mut rows): (Vec<Rec>, Vec<(u32, u32)>, Vec<PrefixRow>) =
        (Vec::new(), Vec::new(), Vec::new());
    for t in 2..=horizon {
        let mut following: Vec<Live> = Vec::new();
        for (r, x, y, a, b, j) in &live {
            for bt in 0..2u32 {
                let r1 = r + u64::from(bt) * (1u64 << (t - 1));
                let x0 = x + pw(3, *a) * bt;
                let y0 = y + pw(3, *b) * bt;
                let a1 = a + u32::from(x0.bit(0));
                let b1 = b + u32::from(y0.bit(0));
                let (x1, y1) = (step(&x0), step(&y0));
                let mut j1 = *j;
                counts.add("all_return_tree_edges", 1);
                if a1 == b1 {
                    j1 += 1;
                    if x1 == y1 {
                        fusions.push((t, j1));
                        continue;
                    }
                    let d = (&x1 - &y1).abs();
                    let bound = pw(3, a1) * 2u32;
                    assert!(r1 % 2 == 0 && r1 + 1 < 1u64 << t);
                    assert!(x1 < bound && y1 < bound && d < bound);
                    records.push(Rec { t, r: r1, a: a1, x: u(&x1), y: u(&y1), d: u(&d), j: j1 });
                    counts.add("nonfused_return_prefixes", 1);
                    counts.add("later_return_prefixes", u64::from(j1 > 1));
                }
                following.push((r1, x1, y1, a1, b1, j1));
            }
        }
        live = following;
        let mass = 1u128 << t;
        let fused_mass = tot(fusions.iter().map(|(clock, _)| 1u128 << (t - clock)));
        assert!(fused_mass + u128::try_from(live.len()).unwrap() == mass / 2);
        let occupation = tot(records.iter().map(|v| 1u128 << (t - v.t)));
        let leaves_occupation = tot(fusions.iter().map(|(clock, n)| mul(u128::from(n - 1), 1u128 << (t - clock))))
            + tot(live.iter().map(|v| u128::from(v.5)));
        assert!(occupation == leaves_occupation);
        for beta in 0..3u32 {
            let columns = tot(records.iter().map(|v| {
                mul(mul(1u128 << (t - v.t), p3(v.a)), pow_u(v.d, beta))
            }));
            assert!(columns <= mul(mul(1u128 << (beta + 1), pow_u(2 * 3u128.pow(beta), t)), mass));
            if beta == 0 {
                assert!(columns <= mul((1u128 << (t + 1)) - 2, mass));
            }
            counts.add("finite_all_return_column_bounds", 1);
        }
        rows.push(PrefixRow {
            horizon: t,
            nonfused_prefixes: records.len(),
            nonfused_return_occupation: rational(&fr(occupation, mass)),
            unfused_even_prefixes: live.len(),
            fused_mass: rational(&fr(fused_mass, mass)),
        });
    }
    // Independent direct trajectories through the complete even period.
    let mut direct_hist: HashMap<(u32, u64, u32, BigInt), u64> = HashMap::new();
    let mut direct_occupation = 0u128;
    for r in (0..1u64 << horizon).step_by(2) {
        let visits = direct_pair(&BigInt::from(r), horizon);
        direct_occupation += u128::try_from(visits.iter().filter(|v| v.2 != v.3).count()).unwrap();
        for (t, a, x, y) in &visits {
            if x != y {
                *direct_hist.entry((*t, r % (1u64 << t), *a, x - y)).or_insert(0) += 1;
            }
        }
        counts.add("direct_full_period_pair_trajectories", 1);
    }
    let mut expected_hist: HashMap<(u32, u64, u32, BigInt), u64> = HashMap::new();
    for v in &records {
        expected_hist.insert((v.t, v.r, v.a, BigInt::from(v.x) - BigInt::from(v.y)), 1u64 << (horizon - v.t));
    }
    assert!(direct_hist == expected_hist);
    assert!(direct_occupation == tot(records.iter().map(|v| 1u128 << (horizon - v.t))));
    counts.add("exact_occupation_prefix_identities", u64::try_from(rows.len() + 1).unwrap());
    let summary = Occupation {
        horizon,
        largest_return_index: records.iter().map(|v| v.j).max().unwrap(),
        first_return_prefixes: records.iter().filter(|v| v.j == 1).count(),
        later_return_prefixes: records.iter().filter(|v| v.j > 1).count(),
        rows,
        scope: "Complete finite even-period law, pruned only at balanced fusion.",
    };
    (records, summary)
}

fn projected_density(records: &[Rec], h: u32, l: u32, beta: u32) -> Vec<u128> {
    let mut values = vec![0u128; usize::try_from(p3(l)).unwrap()];
    for v in records {
        if v.t > h {
            continue;
        }
        let period = p3(v.a.min(l));
        let coefficient = mul(mul(1u128 << (h - v.t), pow_u(v.d, beta)), period);
        let start = usize::try_from(v.x % period).unwrap();
        for x in (start..values.len()).step_by(usize::try_from(period).unwrap()) {
            values[x] = add(values[x], coefficient);
        }
    }
    values
}

#[derive(Serialize)]
struct DensityRow {
    horizon: u32,
    integer_power: u32,
    coarse_depth: u32,
    mass: [N; 2],
    one_level_projection_error: [N; 2],
}

#[derive(Serialize)]
struct Density {
    rows: Vec<DensityRow>,
    scope: &'static str,
}

fn density_checks(records: &[Rec], counts: &mut Counter) -> Density {
    let mut rows = Vec::new();
    for h in [6u32, 8, 10, 12, 14, 16] {
        for beta in [0u32, 1] {
            let weight = |v: &Rec| mul(1u128 << (h - v.t), pow_u(v.d, beta));
            let mass_num = tot(records.iter().filter(|v| v.t <= h).map(weight));
            for l in [3u32, 5, 7] {
                let coarse = projected_density(records, h, l, beta);
                let fine = projected_density(records, h, l + 1, beta);
                let q = p3(l);
                let qu = usize::try_from(q).unwrap();
                assert!(tot(coarse.iter().copied()) == mul(q, mass_num)
                    && tot(fine.iter().copied()) == mul(3 * q, mass_num));
                assert!((0..qu).all(|x| add(add(fine[x], fine[x + qu]), fine[x + 2 * qu]) == mul(3, coarse[x])));
                let tail_num = tot(records.iter().filter(|v| l < v.t && v.t <= h).map(weight));
                let distance_num = tot(fine.iter().enumerate().map(|(x, &value)| value.abs_diff(coarse[x % qu])));
                assert!(distance_num <= mul(mul(2, tail_num), 3 * q));
                counts.add("ternary_occupation_projection_checks", 1);
                counts.add("ternary_density_values_checked", u64::try_from(coarse.len() + fine.len()).unwrap());
                rows.push(DensityRow {
                    horizon: h,
                    integer_power: beta,
                    coarse_depth: l,
                    mass: rational(&fr(mass_num, 1u128 << h)),
                    one_level_projection_error: rational(&fr(distance_num, mul(1u128 << h, 3 * q))),
                });
            }
        }
    }
    Density {
        rows,
        scope: "Finite powers zero and one test counting; the power-one infinite moment is not claimed.",
    }
}

#[derive(Serialize)]
struct Intervals {
    horizons: [u32; 3],
    integer_powers: [u32; 2],
    starts: [u32; 3],
    lengths: [u32; 4],
}

fn interval_checks(records: &[Rec], counts: &mut Counter) -> Intervals {
    for h in [6u32, 10, 14] {
        let selected: Vec<&Rec> = records.iter().filter(|v| v.t <= h).collect();
        for beta in [0u32, 1] {
            let weight = |v: &Rec| mul(1u128 << (h - v.t), pow_u(v.d, beta));
            let mass_num = tot(selected.iter().map(|v| weight(v)));
            let column_num = tot(selected.iter().map(|v| mul(weight(v), p3(v.a))));
            for start in [0u128, 17, 511] {
                for length in [1u128, 7, 31, 257] {
                    let mut density = vec![0u128; usize::try_from(length).unwrap()];
                    let mut sum_by_counts = 0u128;
                    for v in &selected {
                        let period = p3(v.a);
                        let residue = v.x % period;
                        let coefficient = mul(weight(v), period);
                        let first = i128::try_from(residue).unwrap() - i128::try_from(start).unwrap();
                        let first = u128::try_from(first.rem_euclid(i128::try_from(period).unwrap())).unwrap();
                        let multiplicity = (start..start + length).filter(|x| x % period == residue).count();
                        let floor_div = |n: u128| n / period;
                        let floor_count = floor_div(start + length + period - 1 - residue)
                            - floor_div(start + period - 1 - residue);
                        assert!(u128::try_from(multiplicity).unwrap() == floor_count);
                        for offset in (usize::try_from(first).unwrap()..density.len())
                            .step_by(usize::try_from(period).unwrap())
                        {
                            density[offset] = add(density[offset], coefficient);
                        }
                        sum_by_counts = add(sum_by_counts, mul(coefficient, floor_count));
                        counts.add("direct_occupation_residue_counts", 1);
                    }
                    let total = tot(density.iter().copied());
                    assert!(total == sum_by_counts);
                    assert!(total.abs_diff(mul(length, mass_num)) <= column_num);
                    assert!(column_num <= mul(mul(1u128 << (beta + 1), pow_u(2 * 3u128.pow(beta), h)), 1u128 << h));
                    counts.add("finite_occupation_interval_bounds", 1);
                    counts.add("integer_density_values_checked", u64::try_from(length).unwrap());
                }
            }
        }
    }
    Intervals { horizons: [6, 10, 14], integer_powers: [0, 1], starts: [0, 17, 511], lengths: [1, 7, 31, 257] }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-return-occupation-")`.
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
    let path = env::temp_dir().join(format!("collatz-return-occupation-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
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

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    elapsed_seconds: PyFloat,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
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
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("ReturnOccupationDensity.{t}")).collect();
            assert!(roots.len() == THEOREMS.len());
            assert!(names == expected.iter().map(String::as_str).collect());
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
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
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    persistent_return_family: Vec<FamilyRow>,
    generating_function_arithmetic: Arithmetic,
    return_occupation: Occupation,
    ternary_projections: Density,
    integer_intervals: Intervals,
    counts: &'a Counter,
}

#[derive(Serialize)]
struct Verification {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 7],
    finite_scope: Counter,
    floating_scope: &'static str,
    external_scope: &'static str,
    not_proved: [&'static str; 4],
    sha256: OrderedMap<String>,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap();
        assert!(record["status"] == "passed", "{name}");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    let persistent_return_family = family_checks(&mut counts);
    let generating_function_arithmetic = arithmetic_checks(&mut counts);
    println!("Exact return family and generating-function arithmetic passed.");
    let (records, return_occupation) = occupation_prefixes(&mut counts);
    println!("All-return prefixes matched independent complete-period trajectories.");
    let ternary_projections = density_checks(&records, &mut counts);
    let integer_intervals = interval_checks(&records, &mut counts);
    let replay = Replay {
        persistent_return_family,
        generating_function_arithmetic,
        return_occupation,
        ternary_projections,
        integer_intervals,
        counts: &counts,
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| s.to_string()).collect();
    files.push(SELF_PATH.to_string());
    files.extend(["docs/RETURN-OCCUPATION-DENSITY.md", "docs/RETURN-CORRECTION-MOMENTS.md",
        "docs/RETURN-IMAGE-BOUNDS.md", "docs/REVERSAL-PERSISTENCE.md"].map(String::from));
    files.extend(PRIOR.map(String::from));
    files.push("results/return-occupation-density/replay.json".to_string());
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        kernel_scope: [
            "A fixed first-return cylinder and the persistent family return at time six with separation one.",
            "Absence of another count return for the power-of-two adjacent pair through its long persistence window.",
            "Multiplicative drift arithmetic, finite inverse Bernoulli bounds, and failed/total attempt generating-function constants.",
            "Half-power root comparisons and cumulative all-return slope-column mass.",
        ],
        written_scope: [
            "No pointwise excursion cost depending only on first-return clock, common count, and separation can cover the persistent family.",
            "Exponential cycle moment E[(1+2^-5192)^N]<=2^5182 under the coherent binary law.",
            "All-return occupation clock and separation tails are O((1+log H)/sqrt(H)).",
            "All-return joint separation/physical-clock moments are finite when beta+alpha<1/2.",
            "The ternary all-return density K*_beta belongs to L(log L)^alpha in that range.",
            "Its Haar clock truncation error is O_beta((1+log H)*H^(beta-1/2)).",
            "Finite interval mean and logarithmic moment retain an explicit depth/length error, with column constant 2^(beta+1).",
        ],
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        external_scope: "No new external theorem; prior written return drift, physical-clock tail, and image Jensen argument are reused.",
        not_proved: [
            "An exponential physical fusion-clock moment, or a finite physical mean.",
            "An L^p occupation-density bound for p>1 or a separation moment at power 1/2.",
            "The actual future-gradient pairing or a bounded weighted-energy subsequence.",
            "Escape exclusion, exclusion of additional cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: all-return arithmetic and exact finite replay; probability remains written and Collatz unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn axiom_roots_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\nother\n";
        assert_eq!(
            axiom_roots(text),
            [("A.b".to_string(), "propext, Quot.sound".to_string()), ("A.c".to_string(), String::new())]
        );
    }

    #[test]
    fn direct_pair_finds_the_fixed_return() {
        // n = 48 (q = 0): one balanced visit at time six, count two, values 8 and 7.
        assert_eq!(direct_pair(&big(48), 6), [(6, 2, big(8), big(7))]);
        assert_eq!(SOURCES.len(), 10);
    }
}
