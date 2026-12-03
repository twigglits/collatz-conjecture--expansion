//! Exact oriented costs on finite convergent bands, with audited Lean inputs: for every parent in
//! levels 0 through 14 the signed (upward, downward, reversed-negative) all-future costs of the pair
//! `(n, 3n+2)` with the known-cycle tails certified, compared with the authenticated clock and annulus
//! records and with an independent exact replay, plus a fresh Lean build. It reproduces the output of
//! the Python script `verify_signed_arrival_windows.py`.

#[path = "../annulus_time_budgets.rs"]
mod annulus_time_budgets;
#[path = "../known_basin_nonfusion_trace.rs"]
mod known_basin_nonfusion_trace;
#[path = "../signed_arrival_windows.rs"]
mod signed_arrival_windows;

use annulus_time_budgets::{PRECISION, complete_pair};
use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{self, PyFloat};
use collatz_search::python_fraction::Fraction;
use known_basin_nonfusion_trace::first_arrivals;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use signed_arrival_windows::SOURCES;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-signed-arrival-windows.rs";
const OUT_DIR: &str = "results/signed-arrival-windows";
const SOURCE: &str = "lean/SignedArrivalWindows.lean";
const THEOREMS: [&str; 11] = [
    "first_arrival_odd", "cycle_after_arrival", "prearrival_endpoint",
    "gap_forces_reversal", "late_parent_reversal", "signed_window_length",
    "prearrival_partition", "finite_gap_floor", "finite_negative_product",
    "positive_clock_budget", "first_arrival_tail_constant",
];
const PRIOR: [&str; 5] = [
    "results/gradient-clock-obstruction/verification.json",
    "results/annulus-time-budgets/verification.json",
    "results/finite-path-packing/verification.json",
    "results/count-return-clock/verification.json",
    "results/return-correction-moments/verification.json",
];
const POWERS: [u32; 5] = [1, 2, 4, 8, 12];
const KINDS: [&str; 6] = [
    "upward_squared", "downward_squared", "reversed_negative",
    "before_both_arrivals", "late_parent_window", "after_parent_arrival",
];

/// An integer written to JSON with all its digits.
#[derive(Clone, PartialEq, Eq)]
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn j(v: impl Into<BigInt>) -> J {
    J(v.into())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

/// `ratio(x)`: numerator and denominator of the reduced fraction.
fn ratio(x: &Fraction) -> [J; 2] {
    [j(x.numerator().clone()), j(x.denominator().clone())]
}

fn frac(n: i64) -> Fraction {
    Fraction::from(n)
}

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

#[derive(Serialize)]
struct Interval {
    lower: [J; 2],
    upper: [J; 2],
}

/// `enclosure(lo, hi, denominator)`.
fn enclosure(lo: &BigInt, hi: &BigInt, denominator: &BigInt) -> Interval {
    Interval {
        lower: ratio(&Fraction::new(lo.clone(), denominator.clone())),
        upper: ratio(&Fraction::new(hi.clone(), denominator.clone())),
    }
}

fn precision() -> BigInt {
    BigInt::from(PRECISION)
}

/// `add(bounds, numerator, denominator)`: `divmod` rounds toward minus infinity (the numerators here
/// are not negative, as the denominators are positive).
fn add(bounds: &mut [BigInt; 2], numerator: &BigInt, denominator: &BigInt) {
    let top = precision() * numerator;
    assert!(top >= BigInt::zero() && *denominator > BigInt::zero());
    let (q, r) = (&top / denominator, &top % denominator);
    bounds[0] += &q;
    bounds[1] += q + u32::from(!r.is_zero());
}

fn step(n: &BigInt) -> BigInt {
    if n.bit(0) { (n * 3u32 + 1u32) >> 1usize } else { n >> 1usize }
}

fn shl(t: usize) -> BigInt {
    BigInt::one() << t
}

/// What `signed_pair` returns.
struct Pair {
    bounds: Vec<[BigInt; 2]>,
    mask: bool,
    plus: u64,
    minus: u64,
    parent_arrival: u64,
    child_arrival: u64,
    exact: Option<Vec<Fraction>>,
}

fn signed_pair(k: u64, n: u64, memo: &HashMap<u64, (u64, u64)>, counts: &mut Counter, exact: bool) -> Pair {
    let ku = usize::try_from(k).unwrap();
    let m_int = shl(ku);
    let q = 3 * n + 2;
    let (tn, an) = memo[&n];
    let (tq, aq) = memo[&q];
    assert!(memo[&(2 * n + 1)] == (tq + 1, aq + 1));
    assert!(tn >= k && tq >= k);
    assert!(big(4 * n) * BigInt::from(3).pow(u32::try_from(an).unwrap()) >= BigInt::from(3) * shl(usize::try_from(tn).unwrap()));
    assert!(big(4 * q) * BigInt::from(3).pow(u32::try_from(aq).unwrap()) >= BigInt::from(3) * shl(usize::try_from(tq).unwrap()));
    counts.add("certified_pair_first_hit_floors", 2);
    let (plus, minus) = (tq.saturating_sub(tn), tn.saturating_sub(tq));
    let terminal = k.max(tn).max(tq) + 2;
    let (mut x, mut y, mut a, mut b) = (big(n), big(q), 0u64, 1u64);
    let (mut p, mut r) = (BigInt::one(), BigInt::from(3));
    let mut reversed_history = false;
    let mut bounds: Vec<[BigInt; 2]> = KINDS.iter().map(|_| [BigInt::zero(), BigInt::zero()]).collect();
    let mut exact_values: Vec<Fraction> = KINDS.iter().map(|_| frac(0)).collect();
    let mut tails: Vec<Vec<Fraction>> = Vec::new();
    let mut mask = false;
    let mut parent_at_arrival = frac(0);
    let (one, two) = (BigInt::one(), BigInt::from(2));
    for t in 0..terminal + 4 {
        let tu = usize::try_from(t).unwrap();
        reversed_history |= a > b;
        if t < tn {
            assert!(x != one);
        } else if t == tn {
            assert!(x == one && a == an);
            parent_at_arrival = Fraction::new(&m_int * &p, shl(tu));
        } else {
            assert!(x == one || x == two);
        }
        if t < tq {
            assert!(y != one);
        } else if t == tq {
            assert!(y == one && b == aq + 1);
        } else {
            assert!(y == one || y == two);
        }
        if t == k {
            mask = (&x, a) != (&y, b);
            assert!(mask || plus == 0 && minus == 0);
        }
        if t >= k {
            let delta = &p * &y - &r * &x;
            let denominator = shl(2 * tu) * &x * &x * &y * &y;
            let energy = &m_int * &m_int * &delta * &delta;
            let negative = if reversed_history && delta > BigInt::zero() { &m_int * &m_int * &p * &delta * &y } else { BigInt::zero() };
            let zero = BigInt::zero();
            let terms: Vec<BigInt> = vec![
                if delta < zero { energy.clone() } else { zero.clone() },
                if delta > zero { energy.clone() } else { zero.clone() },
                negative.clone(),
                if t < tn.min(tq) { negative.clone() } else { zero.clone() },
                if tq <= t && t < tn { negative.clone() } else { zero.clone() },
                if t >= tn { negative.clone() } else { zero.clone() },
            ];
            assert!(negative == &terms[3] + &terms[4] + &terms[5]);
            if !mask {
                assert!(terms.iter().all(Zero::is_zero));
            }
            let lhs_t = shl(tu);
            if tn + 12 <= t && t < tq {
                assert!(BigInt::from(16) * &m_int * &p <= BigInt::from(3) * &lhs_t * &x);
                assert!(BigInt::from(8) * &m_int * &r >= BigInt::from(3) * &lhs_t * &y);
                assert!(delta < zero && BigInt::from(256) * &energy >= BigInt::from(9) * &denominator);
                counts.add("upward_arrival_window_terms", 1);
            }
            if tq + 12 <= t && t < tn {
                assert!(BigInt::from(8) * &m_int * &p >= BigInt::from(3) * &lhs_t * &x);
                assert!(BigInt::from(16) * &m_int * &r <= BigInt::from(3) * &lhs_t * &y);
                assert!(x >= two && (y == one || y == two) && a > b);
                assert!(reversed_history && delta > zero);
                assert!(BigInt::from(128) * &negative >= BigInt::from(9) * &denominator);
                assert!(BigInt::from(256) * &energy >= BigInt::from(9) * &denominator);
                counts.add("negative_window_current_reversals", 1);
            }
            if t < terminal {
                for (i, numerator) in terms.iter().enumerate() {
                    add(&mut bounds[i], numerator, &denominator);
                    if exact {
                        exact_values[i] += Fraction::new(numerator.clone(), denominator.clone());
                    }
                }
                counts.add("pre_tail_signed_cost_terms", 1);
            } else {
                assert!((x == one || x == two) && (y == one || y == two));
                tails.push(terms.iter().map(|v| Fraction::new(v.clone(), denominator.clone())).collect());
            }
        }
        let (px, py) = (u32::from(x.bit(0)), u32::from(y.bit(0)));
        a += u64::from(px);
        b += u64::from(py);
        p *= BigInt::from(3).pow(px);
        r *= BigInt::from(3).pow(py);
        x = step(&x);
        y = step(&y);
    }
    for i in 0..KINDS.len() {
        for jj in 0..2 {
            assert!(frac(16) * &tails[jj + 2][i] == frac(9) * &tails[jj][i]);
            counts.add("signed_known_cycle_tail_ratios", 1);
        }
        let tail = Fraction::new(16, 7) * (&tails[0][i] + &tails[1][i]);
        add(&mut bounds[i], tail.numerator(), tail.denominator());
        if exact {
            exact_values[i] += tail;
            assert!(Fraction::new(bounds[i][0].clone(), precision()) <= exact_values[i] && exact_values[i] <= Fraction::new(bounds[i][1].clone(), precision()));
        }
    }

    let (pl, mi, mk) = (BigInt::from(plus), BigInt::from(minus), BigInt::from(u8::from(mask)));
    let (pp, c12) = (precision(), BigInt::from(12));
    let over = |v: &BigInt| (v - &c12).max(BigInt::zero());
    assert!(BigInt::from(256) * &bounds[0][0] >= BigInt::from(9) * over(&pl) * &pp);
    assert!(BigInt::from(256) * &bounds[1][0] >= BigInt::from(9) * over(&mi) * &pp);
    assert!(BigInt::from(128) * &bounds[2][0] >= BigInt::from(9) * over(&mi) * &pp);
    assert!(BigInt::from(9) * &pl * &pp <= BigInt::from(108) * &mk * &pp + BigInt::from(256) * &bounds[0][0]);
    assert!(BigInt::from(9) * &mi * &pp <= BigInt::from(108) * &mk * &pp + BigInt::from(128) * &bounds[2][0]);
    counts.add("oriented_cell_window_bounds", 5);
    for i in 0..2 {
        assert!(bounds[2][i] == &bounds[3][i] + &bounds[4][i] + &bounds[5][i]);
    }
    assert!(bounds[4][1] <= &mi * &pp);
    assert!(
        Fraction::new(bounds[5][1].clone(), pp.clone())
            <= Fraction::new(25, 7) * &parent_at_arrival * &parent_at_arrival * Fraction::from(i64::from(mask))
    );
    counts.add("exact_prearrival_partitions_and_tail_bounds", 1);
    counts.add("pairs_with_independently_certified_arrivals", 1);
    Pair {
        bounds, mask, plus, minus, parent_arrival: tn, child_arrival: tq,
        exact: if exact { Some(exact_values) } else { None },
    }
}

/// The six exact values of a witness, flattened into it in the order of `KINDS`.
#[derive(Serialize)]
struct ExactSix {
    upward_squared: [J; 2],
    downward_squared: [J; 2],
    reversed_negative: [J; 2],
    before_both_arrivals: [J; 2],
    late_parent_window: [J; 2],
    after_parent_arrival: [J; 2],
}

#[derive(Serialize)]
struct Witness {
    level: u64,
    parent: u64,
    other_endpoint: u64,
    parent_arrival: u64,
    other_arrival: u64,
    positive_delay: u64,
    negative_delay: u64,
    #[serde(flatten)]
    values: ExactSix,
}

#[derive(Serialize)]
struct Costs {
    upward_squared: Interval,
    downward_squared: Interval,
    reversed_negative: Interval,
    before_both_arrivals: Interval,
    late_parent_window: Interval,
    after_parent_arrival: Interval,
}

#[derive(Serialize)]
struct MomentRow {
    band_mean: Interval,
    cumulative_mean: Interval,
    cumulative_lower_bound_from_positive_clocks: [J; 2],
}

#[derive(Serialize)]
struct Row {
    level: u64,
    parent_interval: [u64; 2],
    nonfused_at_prefix: u64,
    mean_positive_delay: [J; 2],
    mean_negative_delay: [J; 2],
    equal_arrival_pairs_with_positive_reversed_cost: u64,
    unhalved_mean_costs: Costs,
    cumulative_nonfusion_mass: [J; 2],
    cumulative_positive_delay: [J; 2],
    cumulative_negative_delay: [J; 2],
    positive_clock_margin: [J; 2],
    upward_moments: OrderedMap<MomentRow>,
}

#[derive(Serialize)]
struct Census {
    rows: Vec<Row>,
    exact_witnesses: Vec<Witness>,
    maximum_memoized_source_requirement: u64,
    scope: &'static str,
}

/// `Fraction(*pair)` of a JSON pair of integers.
fn pair_ints(value: &Value) -> [BigInt; 2] {
    let parts = value.as_array().expect("a pair");
    assert!(parts.len() == 2);
    let parse = |v: &Value| BigInt::from_str(&v.to_string()).expect("an integer");
    [parse(&parts[0]), parse(&parts[1])]
}

fn pair_fraction(value: &Value) -> Fraction {
    let [n, d] = pair_ints(value);
    Fraction::new(n, d)
}

fn same_ratio(value: &Value, x: &Fraction) -> bool {
    pair_ints(value) == [x.numerator().clone(), x.denominator().clone()]
}

fn census(counts: &mut Counter) -> Census {
    let memo = first_arrivals(1 << 16, counts);
    let old: Value = serde_json::from_str(&fs::read_to_string(root("results/annulus-time-budgets/replay.json")).unwrap()).unwrap();
    let old = old["annuli"]["rows"].as_array().unwrap();
    let clock_replay: Value =
        serde_json::from_str(&fs::read_to_string(root("results/gradient-clock-obstruction/replay.json")).unwrap()).unwrap();
    let clocks = clock_replay["first_arrival_clocks"]["bands"].as_array().unwrap();
    let (mut rows, mut witnesses) = (Vec::new(), Vec::new());
    let (mut qq, mut positive_sum, mut negative_sum) = (frac(0), frac(0), frac(0));
    let mut power_sums_lo: Vec<Fraction> = POWERS.iter().map(|_| frac(0)).collect();
    let mut power_sums_hi = power_sums_lo.clone();
    for k in 0..15u64 {
        let ku = usize::try_from(k).unwrap();
        let m = 1u64 << k;
        let mb = big(m);
        let mut totals: Vec<[BigInt; 2]> = KINDS.iter().map(|_| [BigInt::zero(), BigInt::zero()]).collect();
        let mut powers: Vec<[BigInt; 2]> = POWERS.iter().map(|_| [BigInt::zero(), BigInt::zero()]).collect();
        let (mut nonfused, mut plus, mut minus, mut equal_clock_positive) = (0u64, 0u64, 0u64, 0u64);
        for n in m..2 * m {
            let exact = [1, 37, 823, 925, 1235, 1388, 21845].contains(&n);
            let cell = signed_pair(k, n, &memo, counts, exact);
            nonfused += u64::from(cell.mask);
            plus += cell.plus;
            minus += cell.minus;
            for i in 0..KINDS.len() {
                for s in 0..2 {
                    totals[i][s] += &cell.bounds[i][s];
                }
            }
            for (pi, p) in POWERS.into_iter().enumerate() {
                for s in 0..2 {
                    powers[pi][s] += cell.bounds[0][s].pow(p);
                }
            }
            equal_clock_positive += u64::from(cell.plus == 0 && cell.minus == 0 && cell.bounds[2][0] > BigInt::zero());
            if exact {
                let independent = complete_pair(&big(n), &big(3 * n + 2), &mb, ku, 1, counts, true).exact.expect("exact values");
                let values = cell.exact.as_ref().unwrap();
                assert!(&values[0] + &values[1] == independent.energy);
                assert!(values[2] == independent.reversed_negative);
                counts.add("independent_exact_signed_sum_comparisons", 1);
                witnesses.push(Witness {
                    level: k,
                    parent: n,
                    other_endpoint: 3 * n + 2,
                    parent_arrival: cell.parent_arrival,
                    other_arrival: cell.child_arrival,
                    positive_delay: cell.plus,
                    negative_delay: cell.minus,
                    values: ExactSix {
                        upward_squared: ratio(&values[0]),
                        downward_squared: ratio(&values[1]),
                        reversed_negative: ratio(&values[2]),
                        before_both_arrivals: ratio(&values[3]),
                        late_parent_window: ratio(&values[4]),
                        after_parent_arrival: ratio(&values[5]),
                    },
                });
            }
        }
        let band = &clocks[ku];
        assert!(band["nonfused_edges_at_prefix"] == nonfused);
        assert!(same_ratio(&band["mean_positive_clock_increment"], &Fraction::new(plus, m)));
        assert!(same_ratio(&band["mean_negative_clock_increment"], &Fraction::new(minus, m)));
        counts.add("authenticated_clock_band_comparisons", 1);
        let signed_energy = [&totals[0][0] + &totals[1][0], &totals[0][1] + &totals[1][1]];
        for (current, previous) in [(&signed_energy, &old[ku]["all_time_energy"]), (&totals[2], &old[ku]["all_time_reversed_negative"])] {
            let denominator = BigInt::from(2) * &mb * precision();
            assert!(Fraction::new(current[0].clone(), denominator.clone()) <= pair_fraction(&previous["upper"]));
            assert!(pair_fraction(&previous["lower"]) <= Fraction::new(current[1].clone(), denominator));
            counts.add("authenticated_all_time_annulus_enclosure_comparisons", 1);
        }
        qq += Fraction::new(nonfused, m);
        positive_sum += Fraction::new(plus, m);
        negative_sum += Fraction::new(minus, m);
        assert!(&positive_sum - &negative_sum == frac(2) * pair_fraction(&clocks[ku + 1]["mean_remaining_first_arrival"]));
        assert!(positive_sum >= frac(i64::try_from(k + 1).unwrap()));
        let margin = (&positive_sum - frac(12) * &qq).max(frac(0));
        let required = Fraction::new(9, 256) * &margin;
        let mut moment_rows = OrderedMap::new();
        for (pi, p) in POWERS.into_iter().enumerate() {
            let pe = i64::from(p);
            let denominator = &mb * precision().pow(p);
            power_sums_lo[pi] += Fraction::new(powers[pi][0].clone(), denominator.clone());
            power_sums_hi[pi] += Fraction::new(powers[pi][1].clone(), denominator.clone());
            assert!(required.pow(pe) <= qq.pow(pe - 1) * &power_sums_lo[pi]);
            counts.add("upward_clock_holder_bounds", 1);
            moment_rows.insert(&p.to_string(), MomentRow {
                band_mean: enclosure(&powers[pi][0], &powers[pi][1], &denominator),
                cumulative_mean: Interval { lower: ratio(&power_sums_lo[pi]), upper: ratio(&power_sums_hi[pi]) },
                cumulative_lower_bound_from_positive_clocks: ratio(&(required.pow(pe) / qq.pow(pe - 1))),
            });
        }
        if margin > frac(0) {
            counts.add("positive_clock_margin_prefixes", 1);
        }
        let cost_den = &mb * precision();
        let e = |i: usize| enclosure(&totals[i][0], &totals[i][1], &cost_den);
        rows.push(Row {
            level: k,
            parent_interval: [m, 2 * m],
            nonfused_at_prefix: nonfused,
            mean_positive_delay: ratio(&Fraction::new(plus, m)),
            mean_negative_delay: ratio(&Fraction::new(minus, m)),
            equal_arrival_pairs_with_positive_reversed_cost: equal_clock_positive,
            unhalved_mean_costs: Costs {
                upward_squared: e(0), downward_squared: e(1), reversed_negative: e(2),
                before_both_arrivals: e(3), late_parent_window: e(4), after_parent_arrival: e(5),
            },
            cumulative_nonfusion_mass: ratio(&qq),
            cumulative_positive_delay: ratio(&positive_sum),
            cumulative_negative_delay: ratio(&negative_sum),
            positive_clock_margin: ratio(&margin),
            upward_moments: moment_rows,
        });
        println!("Exact signed annulus passed: {k} equal-clock positive costs: {equal_clock_positive}");
    }
    let w = witnesses.iter().find(|w| w.parent == 823).expect("a witness for 823");
    assert!(w.parent_arrival == 86 && w.other_arrival == 86);
    let target = [j(6289513358589u64), j(491370708992000u64)];
    assert!(w.values.reversed_negative == target && w.values.before_both_arrivals == target);
    assert!(w.values.after_parent_arrival == [j(0), j(1)]);
    Census {
        rows,
        exact_witnesses: witnesses,
        maximum_memoized_source_requirement: 1 << 16,
        scope: "All 32767 parents in levels 0 through 14; every future offset certified using known-cycle tails. No infinite-source conclusion.",
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-signed-arrival-')`.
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
    let path = env::temp_dir().join(format!("collatz-signed-arrival-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if i > 0 && text.as_bytes()[i - 1] != b'\n' {
            match text[i..].find('\n') {
                Some(k) => i += k + 1,
                None => break,
            }
            continue;
        }
        let step = text[i..].chars().next().unwrap().len_utf8();
        if text.as_bytes()[i] == b'\'' {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(r) = rest.strip_prefix(" depends on axioms:") {
                    let r2 = r.trim_start();
                    if let Some(inner) = r2.strip_prefix('[') {
                        if let Some(k) = inner.find(']') {
                            blocks.push((name.to_owned(), inner[..k].to_owned()));
                            i = text.len() - (inner.len() - k - 1);
                            continue;
                        }
                    }
                } else if rest.starts_with(" does not depend on any axioms") {
                    blocks.push((name.to_owned(), String::new()));
                    i = end + 1 + " does not depend on any axioms".len();
                    continue;
                }
            }
        }
        i += step;
    }
    blocks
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

fn build_lean() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> =
            ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()].to_vec();
        let start = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let roots = axiom_blocks(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("SignedArrivalWindows.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (name, axioms) in &roots {
                assert!(
                    axioms
                        .split(',')
                        .map(str::trim)
                        .filter(|a| !a.is_empty())
                        .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)),
                    "{name}"
                );
            }
        }
        // `round(seconds, 3)`: the exact binary value rounded to three decimals.
        let elapsed = python_float::round(start.elapsed().as_secs_f64(), 3);
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            elapsed_seconds: PyFloat(elapsed),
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

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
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
        rem / 3600, rem / 60 % 60, rem % 60
    )
}

#[derive(Serialize)]
struct Replay {
    finite_signed_bands: Census,
    counts: Counter,
    infinite_scope: &'static str,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    floating_scope: &'static str,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 3],
    external_scope: &'static str,
    not_proved: [&'static str; 5],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary {
    status: &'static str,
    kernel_roots: usize,
    finite_counts: Counter,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(name)).unwrap()).unwrap();
        if record.get("status").is_some() {
            assert!(record["status"] == "passed", "{name}");
        }
        let builds = record["builds"].as_array().expect("builds");
        assert!(!builds.is_empty() && builds.iter().all(|b| b["returncode"] == 0));
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    let replay = Replay {
        finite_signed_bands: census(&mut counts),
        counts: counts.clone(),
        infinite_scope: "None. Upward power growth is a written theorem conditional on universal convergence.",
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([
        SELF_PATH, "src/bin/verify-gradient-clock-obstruction.rs",
        "src/known_basin_nonfusion_trace.rs", "src/bin/verify-dyadic-coalescence-defects.rs",
        "src/annulus_time_budgets.rs", "docs/SIGNED-ARRIVAL-WINDOWS.md",
        "docs/CONDITIONAL-GRADIENT-POWER-OBSTRUCTION.md", "docs/FINITE-PATH-PACKING.md",
        "docs/COUNT-RETURN-CLOCK.md", "docs/RETURN-CORRECTION-MOMENTS.md",
    ].map(str::to_owned));
    files.extend(PRIOR.map(str::to_owned));
    files.extend(
        ["results/annulus-time-budgets/replay.json", "results/gradient-clock-obstruction/replay.json",
         "results/signed-arrival-windows/replay.json"].map(str::to_owned),
    );
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for path in &files {
        sha256.insert(path, digest(&root(path)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        floating_scope: "None in verification decisions.",
        kernel_scope: [
            "Odd first-arrival transfer and known-cycle continuation.",
            "A late parent with positive downward gap has reversed current count order.",
            "Oriented clock windows, prearrival partition and denominator-cleared finite product bound.",
            "The positive clock increment sum pays for mean remaining-clock growth.",
        ],
        written_scope: [
            "Oriented profile windows and the reversed-negative lower bound from negative arrival advances.",
            "Conditional on universal convergence, upward accumulated-gradient pth moments have cumulative growth at least K^((p+1)/2), p>1.",
            "Reversed cost is comparable, up to fixed constants and nonfusion slack, to prearrival cost plus the negative clock advance.",
        ],
        external_scope: "No external analytic theorem or external source replay is used.",
        not_proved: [
            "Universal convergence or a counterexample.",
            "Unconditional infinite upward moment divergence.",
            "Boundedness or unboundedness of downward powers or reversed budgets on all source bands.",
            "A uniform bound for prearrival cost or negative clock advances.",
            "Integer image sampling, Q, escape exclusion or additional-cycle exclusion.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), finite_counts: counts }));
}
