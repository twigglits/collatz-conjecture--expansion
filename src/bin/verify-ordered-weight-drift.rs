//! Replays finite inputs to the written bound on ordered negative drift: the adjacent-pair order
//! checks, the exact shifted moments and one-turn annulus counts, the exact rational drift cells
//! with fixed-precision enclosures and cumulative budgets, the even-jump reversal family, the
//! prior records are authenticated and the Lean sources are rebuilt fresh with an axiom audit.
//! Kernel arithmetic, finite rational checks and written Cesaro estimates have distinct scopes;
//! the post-reversal mean and full Collatz are open. It reproduces the output of the Python
//! script `verify_ordered_weight_drift.py`.
//!
//! Floating point: only the diagnostic midpoint display is a float (a correctly rounded quotient).

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::PyFloat;
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Serialize, Serializer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-ordered-weight-drift.rs";
const OUT_DIR: &str = "results/ordered-weight-drift";
const SOURCE: &str = "lean/OrderedWeightDrift.lean";
const SOURCES: [&str; 4] =
    ["CollatzAffine.lean", "lean/CoalescenceTail.lean", "lean/EscapeWeightRefinements.lean", SOURCE];
const THEOREMS: [&str; 31] = [
    "shifted_step", "halving_order", "shifted_order_step",
    "ordered_shifted_endpoints", "ordered_cross_product",
    "refinement_shifted_order", "alive_even_count_order", "alive_prefix",
    "first_return_order", "reciprocal_downward_bound",
    "odd_charge_denominator", "even_charge_denominator",
    "shifted_orbit_identity", "shifted_correction_lift",
    "shifted_correction_mass", "reversal_example",
    "reversed_shifted_order_fails", "odd_power_mod_eight",
    "family_even_clock", "family_even_reversed",
    "unshifted_order_step", "initial_positive_transition",
    "positive_even_transitions", "first_odd_after_even_closes",
    "all_odd_one_turn", "one_turn_lift", "all_odd_children",
    "one_turn_children", "all_odd_mass", "one_turn_mass", "one_turn_annulus",
];
const PRIOR: [&str; 2] = [
    "results/escape-weight-refinements/verification.json",
    "results/coalescence-energy-caps/verification.json",
];

/// A big integer written to JSON as a number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).expect("a JSON number").serialize(serializer)
    }
}

fn ratio(x: &Fraction) -> [J; 2] {
    [J(x.numerator().clone()), J(x.denominator().clone())]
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

fn big(n: u128) -> BigUint {
    BigUint::from(n)
}

fn int(n: &BigUint) -> BigInt {
    BigInt::from(n.clone())
}

fn pow3(e: u64) -> BigUint {
    BigUint::from(3u8).pow(u32::try_from(e).expect("small"))
}

fn fr(n: &BigUint, d: &BigUint) -> Fraction {
    Fraction::new(int(n), int(d))
}

fn fint(n: u128) -> Fraction {
    Fraction::from_int(BigInt::from(n))
}

fn frac(n: i64, d: i64) -> Fraction {
    Fraction::new(n, d)
}

fn odd(n: u128) -> bool {
    n & 1 == 1
}

fn step(n: u128) -> u128 {
    if odd(n) { n.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow") / 2 } else { n / 2 }
}

fn step_big(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u8 + 1u8) >> 1u32 } else { n >> 1u32 }
}

fn direct(t: u64, mut n: u128) -> (u128, u64) {
    let mut a = 0;
    for _ in 0..t {
        a += u64::from(odd(n));
        n = step(n);
    }
    (n, a)
}

fn direct_big(t: u64, n: &BigUint) -> (BigUint, u64) {
    let (mut n, mut a) = (n.clone(), 0);
    for _ in 0..t {
        a += u64::from(n.bit(0));
        n = step_big(&n);
    }
    (n, a)
}

fn direct_with_pattern(t: u64, mut n: u128) -> (u128, u64, bool) {
    let (mut a, mut seen_even, mut one_turn) = (0, false, true);
    for _ in 0..t {
        let bit = odd(n);
        if bit && seen_even {
            one_turn = false;
        }
        seen_even = seen_even || !bit;
        a += u64::from(bit);
        n = step(n);
    }
    (n, a, one_turn)
}

type Acc = [BigUint; 2];

fn precision() -> BigUint {
    BigUint::one() << 64u32
}

fn new_acc() -> Acc {
    [BigUint::zero(), BigUint::zero()]
}

fn add_enclosure(acc: &mut Acc, value: &Fraction) {
    assert!(!value.is_negative());
    let top = value.numerator().magnitude() * precision();
    let den = value.denominator().magnitude();
    let (q, r) = (&top / den, &top % den);
    acc[0] += &q;
    acc[1] += &q + u8::from(!r.is_zero());
}

fn lower(acc: &Acc) -> Fraction {
    fr(&acc[0], &precision())
}

fn upper(acc: &Acc) -> Fraction {
    fr(&acc[1], &precision())
}

#[derive(Serialize)]
struct Display {
    lower: [J; 2],
    upper: [J; 2],
    midpoint_float_display_only: PyFloat,
}

fn display(acc: &Acc) -> Display {
    let (lo, up) = (lower(acc), upper(acc));
    let mid = (&lo + &up) / frac(2, 1);
    Display { lower: ratio(&lo), upper: ratio(&up), midpoint_float_display_only: PyFloat(mid.to_f64()) }
}

#[derive(Serialize)]
struct OrderChecks {
    sources: [u32; 2],
    max_pair_clock: u32,
    first_return_histogram: BTreeMap<u64, u64>,
    no_return_within_clock: u64,
}

fn order_checks(counts: &mut Counter) -> OrderChecks {
    let mut first_returns: BTreeMap<u64, u64> = BTreeMap::new();
    for n in 1..=8192u128 {
        let (mut x, mut y, mut a, mut b) = (2 * n, 2 * n + 1, 0u64, 0u64);
        let (mut p, mut q) = (BigUint::one(), BigUint::one());
        let (mut ordered, mut returned) = (true, false);
        let (mut seen_even, mut one_turn) = (false, true);
        for t in 1..=128u64 {
            if t > 1 {
                if odd(x) && seen_even {
                    one_turn = false;
                }
                seen_even = seen_even || !odd(x);
            }
            a += u64::from(odd(x));
            b += u64::from(odd(y));
            if odd(x) {
                p *= 3u8;
            }
            if odd(y) {
                q *= 3u8;
            }
            assert!(step(x) + 1 == 3u128.pow(u32::from(odd(x))) * (x / 2 + 1));
            assert!(step(y) + 1 == 3u128.pow(u32::from(odd(y))) * (y / 2 + 1));
            x = step(x);
            y = step(y);
            ordered = ordered && a <= b;
            if ordered {
                let scale = pow3(b - a);
                assert!(big(y + 1) <= &scale * big(x + 1));
                assert!(&p * big(y + 1) <= &q * big(x + 1));
                let (py, qx) = (&p * big(y), &q * big(x));
                let gap = if py > qx { &py - &qx } else { BigUint::zero() };
                assert!(gap * big(x + 1) <= py);
                counts.add("ordered_endpoint_and_reciprocal_checks", 1);
                if py > qx {
                    let d = BigInt::from(y) - int(&(&scale * big(x)));
                    assert!(one_turn && (d == BigInt::from(1) || d == BigInt::from(2)));
                    let k = u64::from(u128::BITS - n.leading_zeros()) - 1;
                    assert!(t - 1 <= 3 * k + 2);
                    counts.add("ordered_negative_pattern_and_height_checks", 1);
                }
            }
            if a == b && !returned {
                assert!(ordered && y <= x);
                *first_returns.entry(t).or_insert(0) += 1;
                returned = true;
                counts.add("first_positive_count_returns", 1);
            }
            if !returned {
                assert!(a < b);
            }
            counts.add("adjacent_pair_clocks", 1);
        }
    }
    let returned_total: u64 = first_returns.values().sum();
    OrderChecks {
        sources: [1, 8192],
        max_pair_clock: 128,
        first_return_histogram: first_returns,
        no_return_within_clock: 8192 - returned_total,
    }
}

#[derive(Serialize)]
struct MomentRow {
    depth: u64,
    scale_sum: J,
    shifted_correction_sum: J,
    one_turn_residue_count: u64,
    one_turn_annulus_count: u64,
}

fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}

fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("no overflow")
}

fn sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b).expect("no overflow")
}

fn p3(e: u64) -> i128 {
    3i128.checked_pow(u32::try_from(e).expect("small")).expect("no overflow")
}

fn signed(n: u128) -> i128 {
    i128::try_from(n).expect("fits")
}

fn moment_checks(counts: &mut Counter) -> Vec<MomentRow> {
    let mut rows = Vec::new();
    for t in 0..19u64 {
        let two: u128 = 1 << t;
        let three = p3(t);
        let (mut dsum, mut rsum, mut turns, mut annulus_turns) = (0i128, 0i128, 0u64, 0u64);
        for n in 0..two {
            let (x, a, one_turn) = direct_with_pattern(t, n);
            turns += u64::from(one_turn);
            let (xann, aann, annulus_turn) = direct_with_pattern(t, n + two);
            assert!((signed(xann), aann, annulus_turn) == (add(p3(a), signed(x)), a, one_turn));
            annulus_turns += u64::from(annulus_turn);
            let (p, d) = (p3(a), p3(t - a));
            let b = sub(mul(signed(two), signed(x)), mul(p, signed(n)));
            assert!(b >= 0);
            let r = mul(d, add(b, signed(two)));
            assert!(mul(mul(d, signed(two)), signed(x) + 1) == add(mul(three, signed(n)), r));
            dsum = add(dsum, d);
            rsum = add(rsum, r);
            counts.add("direct_shifted_affine_rows", 1);
            if n < 8 {
                for lift in [1u128, 7, (1 << 63) + 1] {
                    let source = two * lift + n;
                    let (xx, aa) = direct(t, source);
                    let rr = mul(
                        p3(t - aa),
                        sub(mul(signed(two), signed(xx) + 1), mul(p3(aa), signed(source))),
                    );
                    assert!(
                        (signed(xx), aa, rr) == (add(mul(p, signed(lift)), signed(x)), a, r)
                    );
                    counts.add("nonzero_quotient_shifted_lifts", 1);
                }
            }
        }
        assert!(dsum == 4i128.pow(u32::try_from(t).unwrap()));
        assert!(2 * rsum + 6i128.pow(u32::try_from(t).unwrap()) == 3 * 8i128.pow(u32::try_from(t).unwrap()));
        assert!(turns == annulus_turns && turns == t + 1);
        counts.add("one_turn_annulus_rows", u64::try_from(two).unwrap());
        rows.push(MomentRow {
            depth: t,
            scale_sum: J(BigInt::from(dsum)),
            shifted_correction_sum: J(BigInt::from(rsum)),
            one_turn_residue_count: turns,
            one_turn_annulus_count: annulus_turns,
        });
        println!("Exact shifted moment passed: {t}");
    }
    rows
}

#[derive(Serialize)]
struct Selected {
    offset: usize,
    energy: Display,
    ordered_negative: Display,
    reversed_negative: Display,
    original_deficit: Display,
    shifted_deficit: Display,
}

#[derive(Serialize)]
struct Budget {
    offset_count: u64,
    ordered_negative_sum: Display,
    finite_deficit_budget_lower: [J; 2],
    written_all_level_budget: [J; 2],
}

#[derive(Serialize)]
struct Level {
    level: u32,
    cells_per_offset: u64,
}

#[derive(Serialize)]
struct Drift {
    max_level: u32,
    max_offset: usize,
    precision_denominator: J,
    finite_partial_sums: Vec<Selected>,
    cumulative_budgets: Vec<Budget>,
    levels: Vec<Level>,
    scope: &'static str,
}

// Indices into the five accumulators of a cell.
const ENERGY: usize = 0;
const ORDERED_NEGATIVE: usize = 1;
const REVERSED_NEGATIVE: usize = 2;
const ORIGINAL_DEFICIT: usize = 3;
const SHIFTED_DEFICIT: usize = 4;

fn drift_checks(counts: &mut Counter) -> Drift {
    let (max_level, max_offset) = (10u32, 96usize);
    let mut cells: Vec<[Acc; 5]> = (0..max_offset + 2).map(|_| std::array::from_fn(|_| new_acc())).collect();
    let mut by_level = Vec::new();
    for k in 0..=max_level {
        let level: u128 = 1 << k;
        // Fixed-precision enclosures avoid huge common denominators in sums.
        let mut mass_bounds: Vec<[Acc; 2]> =
            (0..max_offset + 2).map(|_| [new_acc(), new_acc()]).collect();
        for n in level..2 * level {
            let (mut x, mut y, mut a, mut b) = (2 * n, 2 * n + 1, 0u64, 0u64);
            let (mut p, mut q) = (BigUint::one(), BigUint::one());
            let mut ordered = true;
            for tt in 1..u64::from(k) + max_offset as u64 + 3 {
                a += u64::from(odd(x));
                b += u64::from(odd(y));
                if odd(x) {
                    p *= 3u8;
                }
                if odd(y) {
                    q *= 3u8;
                }
                x = step(x);
                y = step(y);
                ordered = ordered && a <= b;
                if tt < u64::from(k) + 1 {
                    continue;
                }
                let s = usize::try_from(tt - u64::from(k) - 1).unwrap();
                let sh = u32::try_from(s).unwrap();
                let a_ = fr(&p, &(big(x) << sh));
                let z = fr(&p, &(big(x + 1) << sh));
                let b_ = fr(&q, &(big(y) << sh));
                let bshift = fr(&q, &(big(y + 1) << sh));
                let g = fr(&big(level), &big(n));
                let one = fint(1);
                assert!(!z.is_negative() && !z.is_zero() && z <= a_ && a_ <= g && g <= one);
                assert!(!bshift.is_zero() && bshift <= b_ && b_ <= one);
                let pp = if odd(x) { &p * 3u8 } else { p.clone() };
                let xs = step(x);
                let anext = fr(&pp, &(big(xs) << (sh + 1)));
                let znext = fr(&pp, &(big(xs + 1) << (sh + 1)));
                assert!(anext <= a_ && znext <= z);
                if odd(x) {
                    assert!(&a_ - &anext == &a_ / fint(3 * x + 1) && (&z - &znext).is_zero());
                } else {
                    assert!((&a_ - &anext).is_zero());
                    assert!(&z - &znext == &(&a_ * fint(x)) / &fint((x + 1) * (x + 2)));
                }
                let charge = frac(3, 1) * (&a_ - &anext) + frac(2, 1) * (&z - &znext);
                let a_sq_over = &(&a_ * &a_) / &fint(x + 1);
                assert!(a_sq_over <= charge);
                let diff = &a_ - &b_;
                let negative = if diff.is_positive() { &a_ * &diff } else { Fraction::zero() };
                if ordered {
                    assert!(z <= bshift && bshift <= b_);
                    assert!(negative <= a_sq_over && a_sq_over <= charge);
                    if !negative.is_zero() {
                        assert!(s <= 2 * usize::try_from(k).unwrap() + 2);
                    }
                    counts.add("ordered_rational_time_charges", 1);
                }
                counts.add("rational_cells_and_time_losses", 1);
                if s <= max_offset {
                    add_enclosure(&mut cells[s][ENERGY], &(&diff.pow(2) / &fint(2 * level)));
                    let kind = if ordered { ORDERED_NEGATIVE } else { REVERSED_NEGATIVE };
                    add_enclosure(&mut cells[s][kind], &(&negative / &fint(2 * level)));
                }
                let original = &(&g - &a_) / &fint(level);
                let shifted = &(&g - &z) / &fint(level);
                add_enclosure(&mut cells[s][ORIGINAL_DEFICIT], &original);
                add_enclosure(&mut mass_bounds[s][0], &original);
                add_enclosure(&mut cells[s][SHIFTED_DEFICIT], &shifted);
                add_enclosure(&mut mass_bounds[s][1], &shifted);
            }
        }
        for (s, bound) in mass_bounds.iter().enumerate() {
            let base_bound = frac(8, 3).pow(i64::try_from(s).unwrap()) * frac(2, 3).pow(i64::from(k));
            assert!(upper(&bound[0]) <= &base_bound / &frac(2, 1));
            assert!(upper(&bound[1]) <= frac(3, 1) * &base_bound / frac(2, 1));
            counts.add("finite_annulus_deficit_bounds", 2);
        }
        by_level.push(Level { level: k, cells_per_offset: u64::try_from(level).unwrap() });
        println!("Exact rational drift cells passed at level: {k}");
    }

    let mut cumulative = new_acc();
    let mut budgets = Vec::new();
    for ss in 1..=max_offset + 1 {
        for i in 0..2 {
            cumulative[i] += &cells[ss - 1][ORDERED_NEGATIVE][i];
        }
        let original_budget = lower(&cells[ss][ORIGINAL_DEFICIT]) - upper(&cells[0][ORIGINAL_DEFICIT]);
        let shifted_budget = lower(&cells[ss][SHIFTED_DEFICIT]) - upper(&cells[0][SHIFTED_DEFICIT]);
        let certified = frac(3, 2) * original_budget + shifted_budget;
        assert!(upper(&cumulative) <= certified);
        let jj = (121 * i64::try_from(ss).unwrap() + 49) / 50;
        let universal = frac(5, 2) * Fraction::from(jj) + frac(27, 4);
        assert!(upper(&cumulative) <= universal);
        assert!(upper(&cumulative) <= frac(14, 1));
        assert!(universal < frac(121, 20) * Fraction::from(i64::try_from(ss).unwrap()) + frac(37, 4));
        counts.add("finite_cumulative_ordered_budgets", 1);
        if [1, 2, 4, 8, 16, 32, 64, 97].contains(&ss) {
            budgets.push(Budget {
                offset_count: u64::try_from(ss).unwrap(),
                ordered_negative_sum: display(&cumulative),
                finite_deficit_budget_lower: ratio(&certified),
                written_all_level_budget: ratio(&universal),
            });
        }
    }
    let mut selected = Vec::new();
    for s in [0usize, 4, 8, 16, 32, 64, 96] {
        assert!(upper(&cells[s][ORDERED_NEGATIVE]) <= frac(2, 1));
        selected.push(Selected {
            offset: s,
            energy: display(&cells[s][ENERGY]),
            ordered_negative: display(&cells[s][ORDERED_NEGATIVE]),
            reversed_negative: display(&cells[s][REVERSED_NEGATIVE]),
            original_deficit: display(&cells[s][ORIGINAL_DEFICIT]),
            shifted_deficit: display(&cells[s][SHIFTED_DEFICIT]),
        });
    }
    Drift {
        max_level,
        max_offset,
        precision_denominator: J(BigInt::from(precision())),
        finite_partial_sums: selected,
        cumulative_budgets: budgets,
        levels: by_level,
        scope: "Finite partial sums only; no asymptotic or late-offset reversal bound.",
    }
}

#[derive(Serialize)]
struct FamilyRow {
    j: u64,
    level: u64,
    source_bits: u64,
    parent: [J; 2],
    odd_child: [J; 2],
    downward_product: [J; 2],
    parent_time_loss: [J; 2],
    required_charge_factor: [J; 2],
}

fn family_checks(counts: &mut Counter) -> Vec<FamilyRow> {
    let mut rows = Vec::new();
    for j in (2..130u64).step_by(2) {
        let n = (BigUint::from(8u8) * (BigUint::from(64u8).pow(u32::try_from(j).unwrap()) - 1u8)) / 9u8;
        let k = 6 * j - 1;
        let aa = pow3(3 * j - 1);
        let t = k + 6;
        let (x, a) = direct_big(t, &n);
        let (y, b) = direct_big(t, &(&n * 3u8 + 2u8));
        assert!(x == (&aa + 1u8) / 4u8 && a == 3 * j + 1 && y == BigUint::one() && b == 2);
        assert!(x.bit(0) && (BigUint::one() << k) <= n && n < (BigUint::one() << (k + 1)));
        assert!(1 + b < a);
        let parent = fr(&pow3(a), &(&x * 64u8));
        let child = fr(&pow3(1 + b), &(&y * 64u8));
        assert!(parent == fr(&(&aa * 9u8), &((&aa + 1u8) * 16u8)) && child == frac(27, 64));
        let delta = &parent / &fr(&(&x * 3u8 + 1u8), &BigUint::one());
        let negative_product = &parent * &(&parent - &child);
        let charge_ratio = &negative_product / &delta;
        let am3 = &aa - 3u8;
        assert!(
            charge_ratio
                == fr(&(am3.clone() * 9u8 * (&aa * 3u8 + 7u8)), &((&aa + 1u8) * 256u32))
        );
        assert!(charge_ratio >= fr(&(&am3 * 27u8), &BigUint::from(256u32)));
        assert!(negative_product > frac(3, 1) * &delta);
        counts.add("even_jump_family_exact_paths", 1);
        if [2, 4, 8, 16, 32, 64, 128].contains(&j) {
            rows.push(FamilyRow {
                j,
                level: k,
                source_bits: n.bits(),
                parent: ratio(&parent),
                odd_child: ratio(&child),
                downward_product: ratio(&negative_product),
                parent_time_loss: ratio(&delta),
                required_charge_factor: ratio(&charge_ratio),
            });
        }
    }
    assert!(direct(12, 74) == (5, 5) && direct(12, 75) == (2, 4));
    assert!(direct(16, 74).0 == 1 && direct(13, 75).0 == 1);
    for s in 0..1024u64 {
        let jj = (121 * s + 49) / 50;
        assert!(BigUint::from(2u8).pow(u32::try_from(3 * s + jj).unwrap()) <= pow3(s + jj));
        assert!(
            frac(5, 2) * Fraction::from(i64::try_from(jj).unwrap()) + frac(27, 4)
                < frac(121, 20) * Fraction::from(i64::try_from(s).unwrap()) + frac(37, 4)
        );
        counts.add("cutoff_and_cesaro_constant_checks", 1);
    }
    rows
}

/// The text with the line ends that Python's text mode gives.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap().replace("\r\n", "\n").replace('\r', "\n")
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-ordered-drift-')`.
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
    let path = env::temp_dir().join(format!("collatz-ordered-drift-{suffix}"));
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
        let output = text(result.stdout);
        fs::write(&log, &output).unwrap();
        assert!(result.status.success(), "{output}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| output.contains(s)));
        if source == SOURCE {
            let roots = axiom_blocks(&output);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(roots.len() == THEOREMS.len());
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (_, axioms) in &roots {
                assert!(axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            }
        }
        // `round(seconds, 3)`: the exact binary value rounded to three decimals.
        let elapsed: f64 = format!("{:.3}", start.elapsed().as_secs_f64()).parse().unwrap();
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
    order_checks: OrderChecks,
    shifted_moments: Vec<MomentRow>,
    drift_checks: Drift,
    reversal_family: Vec<FamilyRow>,
    counts: Counter,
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
    kernel_scope: [&'static str; 7],
    written_scope: [&'static str; 8],
    finite_scope: Counter,
    external_scope: &'static str,
    not_proved: [&'static str; 2],
    sha256: OrderedMap<String>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for prior in PRIOR {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(prior)).unwrap()).unwrap();
        assert!(record["status"] == "passed");
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(*expected == digest(&root(path)).as_str(), "{prior} {path}");
        }
        validated.insert(prior, hashes.len());
    }
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    let order = order_checks(&mut counts);
    let moments = moment_checks(&mut counts);
    let drift = drift_checks(&mut counts);
    let family = family_checks(&mut counts);
    let replay = Replay {
        order_checks: order,
        shifted_moments: moments,
        drift_checks: drift,
        reversal_family: family,
        counts: counts.clone(),
    };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend(
        [
            "lean/CoalescenceEnergyCaps.lean", SELF_PATH, "docs/ORDERED-WEIGHT-DRIFT.md",
            "docs/ESCAPE-WEIGHT-REFINEMENTS.md", "docs/COALESCENCE-ENERGY-CAPS.md", PRIOR[0], PRIOR[1],
            "results/ordered-weight-drift/replay.json",
        ]
        .map(str::to_owned),
    );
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
            "Shifted one-step identity, all-depth count-order propagation, and first-return endpoint order.",
            "Cross-multiplied downward reciprocal estimate and time-charge denominator inequalities.",
            "All-depth shifted affine identity, periodicity, and exact moment.",
            "A convergent example has reversed counts and violates shifted refinement order.",
            "Even-indexed jump-family endpoint formulas and count reversal at every parameter.",
            "All positive-offset transition formulas and persistence of unshifted order while count order remains nonnegative.",
            "Exactly k+1 one-turn parity prefixes on every depth-k period and on its actual source annulus.",
        ],
        written_scope: [
            "Ordered negative drift is at most three halves of the original deficit increment plus the shifted deficit increment.",
            "The original and shifted total deficits are finite and have explicit linear upper bounds.",
            "Sum over offsets s<S of ordered negative drift <= (5/2)*ceil(121*S/50)+27/4 < (121/20)*S+37/4.",
            "The positive-offset transitions force a one-turn parent parity prefix for any ordered negative change; the source-height bound gives s<=2k+2.",
            "Stronger unconditional bounds: ordered negative drift is <=2 at each offset, tends to zero exponentially, and its sum over all offsets is <=14.",
            "The full drift series is absolutely convergent at each fixed offset, without a uniform bound.",
            "A bounded subsequence of reversal Cesaro means would imply the existing sufficient escape-exclusion criterion.",
            "No fixed immediate parent time-loss multiplier bounds all reversed downward changes; an exact family makes the required factor unbounded.",
        ],
        finite_scope: counts,
        external_scope: "No new external theorem adopted or replayed. New bounds need neither passage mixing nor PLD. The conditional implication to no escape reuses the prior packing/PLD route.",
        not_proved: [
            "A bound on the reversal Cesaro means or the full late-offset energies.",
            "Absence of escape, exclusion of other positive cycles, or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("PASS: ordered weight drift; reversal bound and Collatz remain open.");
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::ToPrimitive;

    #[test]
    fn steps_and_directs_agree() {
        assert_eq!(direct(12, 74), (5, 5));
        assert_eq!(direct(12, 75), (2, 4));
        let (v, a) = direct_big(12, &BigUint::from(74u8));
        assert_eq!((v.to_u128().unwrap(), a), (5, 5));
        assert_eq!(direct_with_pattern(3, 5), (2, 1, true));
    }

    #[test]
    fn enclosure_rounds_outward() {
        let mut acc = new_acc();
        add_enclosure(&mut acc, &frac(1, 3));
        assert!(lower(&acc) < frac(1, 3) && frac(1, 3) < upper(&acc));
    }
}
