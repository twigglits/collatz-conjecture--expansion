//! Exact finite support for docs/SURVIVOR-COUNT-MOST-LENGTHS.md.
//!
//! Rust only; there is no Python counterpart. Everything is integer or exact
//! rational arithmetic. The JSON output contains integers and strings only.
//!
//! `--checks-only PATH` writes the finite checks to PATH without a manifest.
//! `--quick PATH` does the same on a reduced grid, as a smoke test.
//!
//! What is certified here is finite: exact counts at small lengths, the
//! deterministic steps of the proof of Theorem 2 at small lengths, and the
//! exact value of the bound of Theorem 2 at large lengths. Theorems 1 and 2
//! themselves are written mathematics. No Collatz proof.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-count-most-lengths.rs";
const DOC: &str = "docs/SURVIVOR-COUNT-MOST-LENGTHS.md";
const OUT: &str = "results/survivor-count-most-lengths";

/// Exact counts M(t, L) are computed for WINDOW <= t <= COUNT_TO. The means
/// are taken over the dyadic window WINDOW <= t < 2 * WINDOW.
const WINDOW: usize = 16;
const COUNT_TO: usize = 36;
const QUICK_WINDOW: usize = 8;
const QUICK_COUNT_TO: usize = 18;
/// Largest continuation depth for the exact counts.
const L_MAX: usize = 8;
/// Cases (t, L, r) for the deterministic steps of the proof of Theorem 2.
const STEPS: [(usize, usize, usize); 12] = [
    (12, 1, 1), (12, 2, 3), (14, 1, 2), (14, 3, 4), (16, 2, 2), (16, 2, 6),
    (18, 1, 3), (18, 3, 5), (20, 2, 4), (20, 4, 6), (22, 1, 8), (22, 3, 7),
];
const QUICK_STEPS: [(usize, usize, usize); 3] = [(10, 1, 1), (12, 2, 3), (12, 3, 4)];
/// Cases (t, l, L) for the decomposition of survivors into a prefix and a suffix of length l.
const SPLIT: [(usize, usize, usize); 6] = [(12, 4, 1), (14, 5, 2), (16, 6, 3), (18, 6, 1), (20, 7, 2), (22, 8, 4)];
const QUICK_SPLIT: [(usize, usize, usize); 2] = [(10, 3, 1), (12, 4, 2)];
/// Exponents j of T = 2^j for the exact mass of the classes far above the lowest.
const MASS_J: [usize; 5] = [4, 5, 6, 7, 8];
const QUICK_MASS_J: [usize; 2] = [4, 5];
/// Suffix lengths for the count of distinct suffix sets.
const SUFFIX: [usize; 8] = [1, 2, 3, 4, 5, 6, 8, 10];
const QUICK_SUFFIX: [usize; 4] = [1, 2, 3, 4];
/// Exponents j of T = 2^j for the exact evaluation of the bound of Theorem 2.
const BOUND_J: [usize; 6] = [40, 60, 100, 200, 400, 1000];
/// Depths L for that evaluation; the fractions of j are added in the code.
const BOUND_L: [usize; 6] = [1, 2, 4, 8, 16, 32];
/// Largest r tried when the bound is minimised over r.
const R_MAX: usize = 600;
/// The bound for L = 1 is checked to be below one at T = 2^j for every j from
/// the least such j up to this value.
const BELOW_ONE_TO: usize = 400;

static QUICK: AtomicBool = AtomicBool::new(false);

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sha(path: &Path) -> String {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn threads() -> usize {
    std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1)
}

/// Run `f` on every index below `n`, on all cores, and collect the results in order.
fn parallel_indexed<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<R>>> = (0..n).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..threads().min(n.max(1)) {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    *slots[i].lock().unwrap() = Some(f(i));
                }
            });
        }
    });
    slots.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
}

/// kmin[s] is the least k with 3^k > 2^s.
fn kmin_table(max_s: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(max_s + 1);
    let (mut k, mut p3, mut p2) = (0u32, BigUint::one(), BigUint::one());
    for _ in 0..=max_s {
        while p3 <= p2 {
            p3 *= 3u32;
            k += 1;
        }
        out.push(k);
        p2 <<= 1;
    }
    out
}

/// Survivor counts by the (length, ones) recursion: totals for every length
/// up to `max_s`, and the class rows for lengths up to `keep`.
fn survivor_counts(max_s: usize, keep: usize, kmin: &[u32]) -> (Vec<BigUint>, Vec<Vec<BigUint>>) {
    let mut totals = vec![BigUint::one()];
    let mut rows = vec![vec![BigUint::one()]];
    let mut prev = vec![BigUint::one()];
    for s in 1..=max_s {
        let mut cur = vec![BigUint::zero(); s + 1];
        for k in kmin[s] as usize..=s {
            let mut x = if k < prev.len() { prev[k].clone() } else { BigUint::zero() };
            if k >= 1 {
                x += &prev[k - 1];
            }
            cur[k] = x;
        }
        totals.push(cur.iter().sum());
        if s <= keep {
            rows.push(cur.clone());
        }
        prev = cur;
    }
    (totals, rows)
}

/// A survivor word, by its number of ones, least start and image after its length.
#[derive(Clone, Copy)]
struct Node {
    k: u32,
    start: u64,
    image: u128,
}

/// Depth-first enumeration of the survivors of length `t` that extend `from`,
/// a survivor of length `s`. Calls `f` on each.
fn descend(from: Node, s: usize, t: usize, kmin: &[u32], p3: &[u128], f: &mut impl FnMut(Node)) {
    let mut stack = vec![(s, from)];
    while let Some((len, node)) = stack.pop() {
        if len == t {
            f(node);
            continue;
        }
        for lift in 0..2u64 {
            let x = node.image + lift as u128 * p3[node.k as usize];
            let start = node.start + (lift << len);
            let (k, image) = if x & 1 == 1 { (node.k + 1, (3 * x + 1) / 2) } else { (node.k, x / 2) };
            if k >= kmin[len + 1] {
                stack.push((len + 1, Node { k, start, image }));
            }
        }
    }
}

/// All survivors of length `t`.
fn enumerate(t: usize, kmin: &[u32], p3: &[u128]) -> Vec<Node> {
    let mut out = Vec::new();
    descend(Node { k: 0, start: 0, image: 0 }, 0, t, kmin, p3, &mut |n| out.push(n));
    out
}

/// The number of further steps, up to `cap`, for which the word of the start
/// stays a coefficient survivor: the largest i <= cap with a survivor word of
/// length t + i.
fn follow(node: Node, t: usize, cap: usize, kmin: &[u32]) -> usize {
    let (mut x, mut ones) = (node.image, node.k);
    for i in 1..=cap {
        if x & 1 == 1 {
            ones += 1;
            x = (3 * x + 1) / 2;
        } else {
            x /= 2;
        }
        if ones < kmin[t + i] {
            return i - 1;
        }
    }
    cap
}

/// The largest x with num * 2^x <= den, for positive num and den (x may be negative).
fn log2_floor_ratio(den: &BigUint, num: &BigUint) -> i64 {
    assert!(!num.is_zero() && !den.is_zero());
    let mut x = den.bits() as i64 - num.bits() as i64;
    let fits = |x: i64| if x >= 0 { (num << x as usize) <= *den } else { *num <= (den << (-x) as usize) };
    while !fits(x) {
        x -= 1;
    }
    while fits(x + 1) {
        x += 1;
    }
    x
}

// ---------------------------------------------------------------------------
// Exact counts at small lengths
// ---------------------------------------------------------------------------

/// M(t, L) for WINDOW <= t <= COUNT_TO and 0 <= L <= L_MAX, by following
/// every survivor of length t. Reports the exact counts, the mean over the
/// dyadic window of the squared relative deviation from #G_(t+L) / 2^L, and
/// the largest value of (M - P)^2 / P, where P is that prediction.
fn check_counts(kmin: &[u32], totals: &[BigUint], p3: &[u128]) -> Value {
    let quick = QUICK.load(Ordering::Relaxed);
    let (window, last) = if quick { (QUICK_WINDOW, QUICK_COUNT_TO) } else { (WINDOW, COUNT_TO) };
    assert!(last >= 2 * window - 1);
    let mut table = Vec::new();
    let mut m_all: Vec<Vec<u64>> = Vec::new();
    for t in window..=last {
        let depth = t.min(14);
        let prefixes = enumerate(depth, kmin, p3);
        let parts = parallel_indexed(prefixes.len(), |i| {
            // exits[i]: survivors of length t whose word of length t + i survives and no longer one
            // (for i = L_MAX: at least that long).
            let mut exits = vec![0u64; L_MAX + 1];
            descend(prefixes[i], depth, t, kmin, p3, &mut |n| exits[follow(n, t, L_MAX, kmin)] += 1);
            exits
        });
        let mut exits = vec![0u64; L_MAX + 1];
        for part in parts {
            for (i, x) in part.iter().enumerate() {
                exits[i] += x;
            }
        }
        let mut m = vec![0u64; L_MAX + 1];
        let mut acc = 0u64;
        for l in (0..=L_MAX).rev() {
            acc += exits[l];
            m[l] = acc;
        }
        assert_eq!(BigUint::from(m[0]), totals[t], "M(t,0) is the survivor count");
        for l in 1..=L_MAX {
            assert!(m[l] <= m[l - 1]);
            assert!(&totals[t] * &totals[l] <= totals[t + l], "#G_t #G_L <= #G_(t+L)");
        }
        table.push(json!({"t": t, "M_for_L_0_to_8": m, "G_(t+L)_for_L_0_to_8": (0..=L_MAX).map(|l| totals[t + l].to_string()).collect::<Vec<_>>()}));
        m_all.push(m);
    }
    // For each L: the mean over the window of ((2^L M - G) / G)^2, as an exact rational, reported
    // through the largest x with mean <= 2^(-x); and the largest single relative deviation over the window.
    let mut means = Vec::new();
    for l in 1..=L_MAX {
        let mut num = BigUint::zero();
        let mut den = BigUint::one();
        let mut worst_ppm = 0u64;
        for (i, m) in m_all.iter().enumerate().take(window) {
            let t = window + i;
            let g = &totals[t + l];
            let a = BigUint::from(m[l]) << l;
            let diff = if a >= *g { &a - g } else { g - &a };
            let ppm = (&diff * BigUint::from(1_000_000u32) / g).iter_u64_digits().next().unwrap_or(0);
            worst_ppm = worst_ppm.max(ppm);
            num = num * (g * g) + &diff * &diff * &den;
            den *= g * g;
        }
        den *= BigUint::from(window);
        let bits = if num.is_zero() { Value::Null } else { Value::from(log2_floor_ratio(&den, &num)) };
        means.push(json!([l, bits, worst_ppm]));
    }
    // The largest (M - P)^2 / P = (2^L M - G)^2 / (2^L G) over all lengths and depths, in parts per million.
    let mut top: (BigUint, BigUint, usize, usize) = (BigUint::zero(), BigUint::one(), 0, 0);
    for (i, m) in m_all.iter().enumerate() {
        let t = window + i;
        for l in 1..=L_MAX {
            let g = &totals[t + l];
            let a = BigUint::from(m[l]) << l;
            let diff = if a >= *g { &a - g } else { g - &a };
            let (num, den) = (&diff * &diff, g << l);
            if &num * &top.1 > &top.0 * &den {
                top = (num, den, t, l);
            }
        }
    }
    let top_ppm = (&top.0 * BigUint::from(1_000_000u32) / &top.1).to_string();
    json!({"lengths": [window, last], "window": [window, 2 * window - 1], "rows": table,
        "mean_square_relative_deviation": {"columns": ["L", "largest_x_with_mean_at_most_2^(-x)", "largest_relative_deviation_ppm_rounded_down"], "rows": means},
        "largest_squared_deviation_over_prediction": {"ppm_rounded_down": top_ppm, "t": top.2, "L": top.3},
        "checked": ["M(t,0) equals the survivor count of the exact recursion", "#G_t #G_L <= #G_(t+L) on the grid"]})
}

// ---------------------------------------------------------------------------
// The deterministic steps of the proof of Theorem 2
// ---------------------------------------------------------------------------

/// The inverse of an odd number modulo 2^64.
fn inverse_mod_2_64(a: u64) -> u64 {
    let mut x = a;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    assert_eq!(a.wrapping_mul(x), 1);
    x
}

/// For a class (t, k) and depth L: the set of residues j modulo 2^L such that
/// a survivor w of the class with j_L(w) = j continues to a survivor of
/// length t + L. By Lemma 2 of the continuation note the image of w is
/// congruent to -3^k j modulo 2^L, and its next L parities depend only on
/// that residue.
fn admissible(t: usize, k: u32, l: usize, kmin: &[u32]) -> Vec<bool> {
    let mask = (1u64 << l) - 1;
    let p3k = 3u64.wrapping_pow(k);
    (0..1u64 << l).map(|j| {
        let v = p3k.wrapping_mul(j).wrapping_neg() & mask;
        // Parities of a number congruent to v modulo 2^L under T, for L steps.
        // The first L parities are determined by the residue modulo 2^L.
        follow(Node { k, start: 0, image: v as u128 }, t, l, kmin) == l
    }).collect()
}

/// 6 h^3 B(d / h), where B is the convolution square of the triangle of
/// half-width one: B(u) = 2/3 - u^2 + u^3/2 on [0,1] and (2-u)^3/6 on [1,2].
fn spline6(d: u128, h: u128) -> u128 {
    if d >= 2 * h {
        0
    } else if d <= h {
        4 * h * h * h + 3 * d * d * d - 6 * h * d * d
    } else {
        let e = 2 * h - d;
        e * e * e
    }
}

/// The sum of `spline6` over all ordered pairs of the given points on the
/// circle of the given length, the diagonal included. The points must be
/// distinct and 4 h must not exceed the length, so that at most one of the
/// two arcs between two points is shorter than 2 h.
fn pair_sum(points: &mut [u128], h: u128, length: u128) -> BigUint {
    assert!(4 * h <= length && h < 1 << 30);
    points.sort_unstable();
    assert!(points.windows(2).all(|p| p[0] < p[1]) && points.last().is_none_or(|x| *x < length));
    let n = points.len();
    let mut total = BigUint::from(n) * BigUint::from(spline6(0, h));
    for i in 0..n {
        let mut part = 0u128;
        for step in 1..n {
            let j = i + step;
            let d = if j < n { points[j] - points[i] } else { points[j - n] + length - points[i] };
            if d >= 2 * h {
                break;
            }
            part += 2 * spline6(d, h);
        }
        total += BigUint::from(part);
    }
    total
}

fn check_steps(kmin: &[u32], totals: &[BigUint], p3: &[u128]) -> Value {
    let list: &[(usize, usize, usize)] = if QUICK.load(Ordering::Relaxed) { &QUICK_STEPS } else { &STEPS };
    let rows = parallel_indexed(list.len(), |case| {
        let (t, l, r) = list[case];
        assert!(r >= 1 && r + 2 <= t && l >= 1);
        let words = enumerate(t, kmin, p3);
        assert_eq!(BigUint::from(words.len()), totals[t]);
        let big = |x: u128| BigInt::from(x);
        let h = 1u128 << (t - r - 1); // delta 2^(t+L), the half-width of the kernel in units of x
        let period = 1u128 << (t + l);
        let cell = 1u128 << t;
        // The exact count, and the boundary words.
        let m = words.iter().filter(|n| follow(**n, t, l, kmin) == l).count() as u64;
        let low = words.iter().filter(|n| (n.start as u128) < h).count() as u64;
        let high = words.iter().filter(|n| cell - (n.start as u128) < h).count() as u64;
        assert!(BigUint::from(low) <= totals[t - r - 1] && BigUint::from(high) <= totals[t - r - 1], "boundary words");
        assert!(&totals[t - r - 1] * &totals[r + 1] <= totals[t], "#G_(t-r-1) #G_(r+1) <= #G_t");
        assert!(&totals[t] * &totals[l] <= totals[t + l], "#G_t #G_L <= #G_(t+L)");
        let boundary = low + high;
        let mut by_class: Vec<Vec<Node>> = vec![Vec::new(); t + 1];
        for n in &words {
            by_class[n.k as usize].push(*n);
        }
        let mut in_admissible = 0u64;
        let mut continuations = BigUint::zero(); // sum of n_k a_k
        let mut smoothed_total = BigInt::zero(); // sum over classes of S_k, times 2 h^2
        let mut classes = 0usize;
        let mut worst: Option<(BigInt, BigInt)> = None; // largest left / right over the classes
        for k in kmin[t] as usize..=t {
            let class = &by_class[k];
            if class.is_empty() {
                continue;
            }
            classes += 1;
            let n = class.len() as u128;
            let set = admissible(t, k as u32, l, kmin);
            let a = set.iter().filter(|&&b| b).count() as u128;
            continuations += BigUint::from(n) * BigUint::from(a);
            let inv = inverse_mod_2_64(3u64.wrapping_pow(k as u32));
            let mask = (1u64 << l) - 1;
            // x_w = N_w + 2^t j_L(w), with j_L(w) = -v_w 3^(-k) modulo 2^L.
            let mut xs: Vec<u128> = Vec::with_capacity(class.len());
            let mut starts: Vec<u128> = Vec::with_capacity(class.len());
            let mut smoothed = BigInt::zero(); // S_k times 2 h^2
            for node in class {
                let j = (node.image as u64).wrapping_mul(inv).wrapping_neg() & mask;
                let here = set[j as usize];
                if here {
                    in_admissible += 1;
                }
                let left = set[(j.wrapping_sub(1) & mask) as usize];
                let right = set[((j + 1) & mask) as usize];
                let start = node.start as u128;
                let sign = |other: bool| BigInt::from(other as i32 - here as i32);
                let mut value = if here { big(2 * h * h) } else { BigInt::zero() };
                // The mass of the kernel that falls into a neighbouring cell.
                if start < h {
                    value += sign(left) * big((h - start) * (h - start));
                }
                if cell - start < h {
                    let d = h - (cell - start);
                    value += sign(right) * big(d * d);
                }
                smoothed += value;
                xs.push(start + ((j as u128) << t));
                starts.push(start);
            }
            smoothed_total += &smoothed;
            // Q_k and Q_k^0, each times 6 h^3.
            let q = BigInt::from(pair_sum(&mut xs, h, period) << (l + r + 1));
            let q0 = BigInt::from(pair_sum(&mut starts, h, cell) << (r + 1));
            let floor = big(6) * big(h) * big(h) * big(h) * big(n) * big(n);
            assert!(q0 >= floor, "Q_k^0 >= n_k^2");
            assert!(q >= q0, "Q_k >= Q_k^0");
            // 3 (2^L S' - 2 h^2 n a)^2 <= 2 h a (2^L - a) (Q' - Q0').
            let dev = (&smoothed << l) - big(2 * h * h) * big(n) * big(a);
            let left_side = big(3) * &dev * &dev;
            let right_side = big(2 * h) * big(a) * big((1u128 << l) - a) * (&q - &q0);
            assert!(left_side <= right_side, "Cauchy-Schwarz and Parseval for the class");
            if !right_side.is_zero() && worst.as_ref().is_none_or(|(x, y)| &left_side * y > x * &right_side) {
                worst = Some((left_side, right_side));
            }
        }
        assert_eq!(in_admissible, m, "M(t,L) counts the words whose j_L lies in the admissible set");
        assert_eq!(continuations, totals[t + l], "the sum of n_k a_k is #G_(t+L)");
        // |M - sum_k S_k| <= number of boundary words.
        let gap = (big(m as u128) * big(2 * h * h) - &smoothed_total).abs();
        assert!(gap <= big(boundary as u128) * big(2 * h * h), "smoothing changes the count by at most the boundary words");
        let worst_ppm = worst.map(|(x, y)| (x * big(1_000_000) / y).to_string());
        json!({"t": t, "L": l, "r": r, "M": m, "G_(t+L)": totals[t + l].to_string(), "boundary_words": boundary,
            "bound_2_G_(t-r-1)": (&totals[t - r - 1] * 2u32).to_string(), "classes": classes,
            "largest_left_over_right_ppm_rounded_down": worst_ppm})
    });
    json!({"rows": rows,
        "checked": ["M(t,L) is the number of survivors w of length t whose j_L(w) lies in the admissible set of its class, and the sum of n_k a_k is #G_(t+L)",
            "the number of words with N_w < 2^(t-r-1), and of words with N_w > 2^t - 2^(t-r-1), is at most #G_(t-r-1); #G_(t-r-1) #G_(r+1) <= #G_t; #G_t #G_L <= #G_(t+L)",
            "the smoothed count differs from M(t,L) by at most the number of boundary words",
            "for every class: Q_k >= Q_k^0 >= n_k^2 and (S_k - n_k a_k / 2^L)^2 <= (a_k/2^L)(1 - a_k/2^L)(Q_k - Q_k^0), with S_k, Q_k and Q_k^0 computed exactly"]})
}

// ---------------------------------------------------------------------------
// Ingredients of Theorem 1
// ---------------------------------------------------------------------------

/// For a suffix length l: the family of the sets A(t', k') of suffixes u of
/// length l such that a survivor of length t' with k' ones followed by u is a
/// survivor. Counts the distinct sets over a range of (t', k') and checks
/// that there are at most l (l + 3) / 2 + 1 of them and that each contains G_l.
fn check_suffix_sets(kmin: &[u32]) -> Value {
    let list: &[usize] = if QUICK.load(Ordering::Relaxed) { &QUICK_SUFFIX } else { &SUFFIX };
    let mut rows = Vec::new();
    for &l in list {
        let mut family: BTreeSet<Vec<bool>> = BTreeSet::new();
        let range = 6 * l + 40;
        for tp in 1..=range {
            for kp in kmin[tp] as usize..=tp {
                let set: Vec<bool> = (0..1u32 << l).map(|u| {
                    let mut ones = kp as u32;
                    (0..l).all(|i| {
                        ones += u >> i & 1;
                        ones >= kmin[tp + i + 1]
                    })
                }).collect();
                // Contains the survivors of length l.
                for u in 0..1u32 << l {
                    let mut ones = 0u32;
                    let survivor = (0..l).all(|i| {
                        ones += u >> i & 1;
                        ones >= kmin[i + 1]
                    });
                    assert!(!survivor || set[u as usize], "each suffix set contains G_l");
                }
                family.insert(set);
            }
        }
        assert!(family.len() <= l * (l + 3) / 2 + 1, "number of suffix sets");
        rows.push(json!([l, range, family.len(), l * (l + 3) / 2 + 1]));
    }
    json!({"columns": ["l", "lengths_t'_up_to", "distinct_suffix_sets", "bound"], "rows": rows})
}

/// For T = 2^j: J = ceil(4.1 j) + 8 satisfies 40 T^3 (3/5)^(J+1) <= 1.
fn check_tail() -> Value {
    let top = 1000usize;
    for j in 4..=top {
        let big_j = (41 * j).div_ceil(10) + 8;
        let left = (BigUint::from(40u32) << (3 * j)) * BigUint::from(3u32).pow(big_j as u32 + 1);
        assert!(left <= BigUint::from(5u32).pow(big_j as u32 + 1), "tail estimate");
    }
    json!({"checked": "40 T^3 3^(J+1) <= 5^(J+1) for T = 2^j, J = ceil(4.1 j) + 8", "range_of_j": [4, top]})
}

/// The parity word of a start under T, as bits (bit i is letter i).
fn word_of(start: u64, len: usize) -> u64 {
    let (mut x, mut bits) = (start as u128, 0u64);
    for i in 0..len {
        if x & 1 == 1 {
            bits |= 1 << i;
            x = (3 * x + 1) / 2;
        } else {
            x /= 2;
        }
    }
    bits
}

/// X_w modulo 2^64 from the definition: minus the sum of 2^(tau_i) / 3^(i+1).
fn x_of(bits: u64, len: usize) -> u64 {
    const INV3: u64 = 0xAAAA_AAAA_AAAA_AAAB;
    let (mut acc, mut inv) = (0u64, 1u64);
    for i in 0..len {
        if bits >> i & 1 == 1 {
            inv = inv.wrapping_mul(INV3);
            acc = acc.wrapping_add((1u64 << i).wrapping_mul(inv));
        }
    }
    acc.wrapping_neg()
}

/// The number of suffixes u of length l with m ones such that a survivor of
/// length tp with kp ones followed by u is a survivor, for m = 0..=l.
fn suffix_counts(tp: usize, kp: usize, l: usize, kmin: &[u32]) -> Vec<BigUint> {
    let mut cur = vec![BigUint::zero(); l + 1];
    cur[0] = BigUint::one();
    for j in 1..=l {
        let mut next = vec![BigUint::zero(); l + 1];
        for m in 0..=j {
            if kp + m < kmin[tp + j] as usize {
                continue;
            }
            let mut x = if m < j { cur[m].clone() } else { BigUint::zero() };
            if m >= 1 {
                x += &cur[m - 1];
            }
            next[m] = x;
        }
        cur = next;
    }
    cur
}

/// The decomposition of a survivor into a prefix and a suffix of length l,
/// used in the proof of Theorem 1, as integer statements.
fn check_split(kmin: &[u32], rows: &[Vec<BigUint>], p3: &[u128]) -> Value {
    let list: &[(usize, usize, usize)] = if QUICK.load(Ordering::Relaxed) { &QUICK_SPLIT } else { &SPLIT };
    let out = parallel_indexed(list.len(), |case| {
        let (t, ell, l) = list[case];
        assert!(t + l <= 60 && ell < t);
        let tp = t - ell;
        let mask = |bits: usize| (1u64 << bits) - 1;
        // The residues X_u modulo 2^l determine u.
        let mut seen = vec![false; 1 << ell];
        for u in 0..1u64 << ell {
            let x = (x_of(u, ell) & mask(ell)) as usize;
            assert!(!seen[x], "the residues X_u modulo 2^l are distinct");
            seen[x] = true;
        }
        let words = enumerate(t, kmin, p3);
        let mut tally = vec![vec![0u64; ell + 1]; t + 1]; // by (k', m)
        let mut class = vec![0u64; t + 1];
        for node in &words {
            let bits = word_of(node.start, t);
            assert_eq!(bits.count_ones(), node.k);
            let x = x_of(bits, t) & mask(t + l);
            // Lemma 1: X_w modulo 2^t is the least start. Lemma 2: the next L digits.
            assert_eq!(x & mask(t), node.start, "X_w modulo 2^t is N_w");
            let inv = inverse_mod_2_64(3u64.wrapping_pow(node.k));
            assert_eq!(x >> t, (node.image as u64).wrapping_mul(inv).wrapping_neg() & mask(l), "j_L(w) from the image");
            // Lemma 9, part 1: X_(w'u) = X_w' + 2^t' 3^(-k') X_u.
            let (prefix, suffix) = (bits & mask(tp), bits >> tp);
            let kp = prefix.count_ones();
            let inv_p = inverse_mod_2_64(3u64.wrapping_pow(kp));
            let rebuilt = x_of(prefix, tp).wrapping_add((1u64 << tp).wrapping_mul(inv_p).wrapping_mul(x_of(suffix, ell)));
            assert_eq!(rebuilt & mask(t + l), x, "X of a concatenation");
            // The phase of w is the phase of w' at depth L + l times the phase of u at the frequency h 3^(-k').
            // As a congruence: X_w = X_w' + 2^t' (3^(-k') X_u mod 2^(l+L)) modulo 2^(t+L).
            let g = inv_p.wrapping_mul(x_of(suffix, ell)) & mask(ell + l);
            assert_eq!((x_of(prefix, tp).wrapping_add(g << tp)) & mask(t + l), x);
            tally[kp as usize][suffix.count_ones() as usize] += 1;
            class[node.k as usize] += 1;
        }
        // The number of words with prefix class k' and m ones in the suffix is n'_k' #A_m(t', k').
        let mut cells = 0usize;
        for kp in 0..=tp {
            let counts = suffix_counts(tp, kp, ell, kmin);
            for m in 0..=ell {
                let expected = &rows[tp][kp] * &counts[m];
                assert_eq!(BigUint::from(tally[kp][m]), expected, "n'_k' #A_m");
                if tally[kp][m] > 0 {
                    cells += 1;
                }
            }
        }
        for k in 0..=t {
            assert_eq!(BigUint::from(class[k]), rows[t][k]);
            let sum: u64 = (0..=k.min(tp)).filter(|kp| k - kp <= ell).map(|kp| tally[kp][k - kp]).sum();
            assert_eq!(sum, class[k], "the weights of the Cauchy-Schwarz step add up to n_k");
        }
        json!([t, ell, l, words.len(), cells])
    });
    json!({"columns": ["t", "l", "L", "survivors", "nonempty_cells_(k',m)"], "rows": out,
        "checked": ["X_w modulo 2^t is N_w and the next L binary digits of X_w are j_L(w) = -v_w 3^(-k) modulo 2^L",
            "X_(w'u) = X_w' + 2^t' 3^(-k') X_u modulo 2^(t+L), for every survivor w = w'u",
            "the residues X_u modulo 2^l, u of length l, are distinct",
            "the number of survivors with prefix class k' and m ones in the suffix is #G_(t',k') #A_m(t',k'), and these numbers add up to #G_(t,k) over k' + m = k"]})
}

/// The mass of the classes far above the lowest: for T = 2^j, l = j + 2 and
/// T <= t < 2T, p_t(k') = #G_(t',k') #A(t',k') / #G_t is at most
/// t' 2^l (3/5)^(k' - kmin(t')). Also: kmin takes each value at most twice.
fn check_mass(kmin: &[u32], totals: &[BigUint], rows: &[Vec<BigUint>]) -> Value {
    let list: &[usize] = if QUICK.load(Ordering::Relaxed) { &QUICK_MASS_J } else { &MASS_J };
    let mut out = Vec::new();
    for &j in list {
        let (big_t, ell) = (1usize << j, j + 2);
        let mut cases = 0usize;
        for t in big_t..2 * big_t {
            let tp = t - ell;
            let low = kmin[tp] as usize;
            let mut sum = BigUint::zero();
            for kp in low..=tp {
                let a: BigUint = suffix_counts(tp, kp, ell, kmin).iter().sum();
                assert!(a >= totals[ell] && a <= BigUint::one() << ell, "#G_l <= #A <= 2^l");
                let mass = &rows[tp][kp] * &a;
                let d = (kp - low) as u32;
                assert!(&mass * BigUint::from(5u32).pow(d) <= &totals[t] * BigUint::from(tp) * BigUint::from(3u32).pow(d) << ell, "mass of a class");
                sum += mass;
                cases += 1;
            }
            assert_eq!(sum, totals[t], "p_t is a probability vector");
        }
        out.push(json!([j, ell, cases]));
    }
    for s in 0..kmin.len() - 2 {
        assert!(kmin[s + 2] > kmin[s], "kmin takes each value at most twice");
    }
    json!({"columns": ["j_with_T_2^j", "l", "pairs_(t,k')_checked"], "rows": out,
        "checked": ["p_t(k') = #G_(t',k') #A(t',k') / #G_t sums to one over k' and is at most t' 2^l (3/5)^(k' - kmin(t')), with t' = t - l",
            "#G_l <= #A(t',k') <= 2^l", "kmin(s+2) > kmin(s) on the whole table"]})
}

/// The order of 3 modulo 2^n is 2^(n-2), for 3 <= n <= 64.
fn check_order() -> Value {
    for n in 3..=64u32 {
        let modulus: u128 = 1 << n;
        let power = |e: u128| {
            let (mut base, mut acc, mut e) = (3u128, 1u128, e);
            while e > 0 {
                if e & 1 == 1 {
                    acc = acc * base % modulus;
                }
                base = base * base % modulus;
                e >>= 1;
            }
            acc
        };
        assert_eq!(power(1 << (n - 2)), 1);
        assert_ne!(power(1 << (n - 3)), 1);
    }
    json!({"checked": "3^(2^(n-2)) = 1 and 3^(2^(n-3)) != 1 modulo 2^n", "range_of_n": [3, 64]})
}

// ---------------------------------------------------------------------------
// The bound of Theorem 2 at large lengths
// ---------------------------------------------------------------------------

/// The right side of Theorem 2 for T = 2^j, as a fraction.
fn bound(j: usize, l: usize, r: usize, totals: &[BigUint]) -> (BigUint, BigUint) {
    let ell = j + 2;
    let big_j = (41 * j).div_ceil(10) + 8;
    let c1 = BigUint::from(2 * (big_j + 1) * (ell + 1) * (ell * (ell + 3) / 2 + 1));
    let (g_ell, g_l, g_r) = (&totals[ell], &totals[l], &totals[r + 1]);
    // first = 4 * 2^(2L+r+1) (c1 2^(ell+L) + G_ell) / (3 G_L G_ell 2^j)
    // second = 8 * 2^(2L) / (G_L^2 G_(r+1)^2)
    let first_num = (BigUint::from(4u32) << (2 * l + r + 1)) * ((&c1 << (ell + l)) + g_ell);
    let first_den = BigUint::from(3u32) * g_l * g_ell << j;
    let second_num = BigUint::from(8u32) << (2 * l);
    let second_den = g_l * g_l * g_r * g_r;
    (&first_num * &second_den + &second_num * &first_den, first_den * second_den)
}

fn check_bounds(totals: &[BigUint]) -> Value {
    let mut rows = Vec::new();
    for j in BOUND_J {
        let mut depths: Vec<usize> = BOUND_L.to_vec();
        for (a, b) in [(1usize, 5usize), (3, 10), (2, 5), (9, 20)] {
            depths.push(a * j / b);
        }
        depths.sort_unstable();
        depths.dedup();
        for l in depths {
            if l == 0 {
                continue;
            }
            // Minimise over r: the largest x with bound <= 2^(-x).
            let mut best: Option<(i64, usize)> = None;
            for r in 0..=R_MAX {
                let (num, den) = bound(j, l, r, totals);
                let x = log2_floor_ratio(&den, &num);
                if best.is_none_or(|b| x > b.0) {
                    best = Some((x, r));
                }
            }
            let (x, r) = best.unwrap();
            rows.push(json!([j, l, r, x]));
        }
    }
    // The least j >= 4 (T >= 16) at which the bound for L = 1, minimised over r, is below one,
    // and a check that it stays below one for every larger j up to BELOW_ONE_TO.
    let below_one = |j: usize| (0..=R_MAX).any(|r| {
        let (num, den) = bound(j, 1, r, totals);
        num < den
    });
    let first = (4..=BELOW_ONE_TO).find(|&j| below_one(j)).expect("the bound falls below one");
    let flags = parallel_indexed(BELOW_ONE_TO - first + 1, |i| below_one(first + i));
    assert!(flags.iter().all(|&b| b), "the bound for L = 1 stays below one up to j = BELOW_ONE_TO");
    json!({"columns": ["j_with_T_2^j", "L", "best_r", "largest_x_with_bound_at_most_2^(-x)"], "rows": rows,
        "least_j_with_bound_below_one_for_L_1": first,
        "bound_for_L_1_below_one_for_every_j_in": [first, BELOW_ONE_TO]})
}

fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = t.as_secs() as i64;
    let micros = t.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    // Civil-from-days (Howard Hinnant).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}.{micros:06}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

fn pretty(v: &Value) -> String {
    serde_json::to_string_pretty(v).unwrap() + "\n"
}

fn self_test(kmin: &[u32], totals: &[BigUint], p3: &[u128]) {
    // 3^k > 2^s exactly from kmin[s] on.
    for s in 0..200usize {
        let k = kmin[s];
        assert!(BigUint::from(3u32).pow(k) > BigUint::one() << s);
        assert!(k == 0 || BigUint::from(3u32).pow(k - 1) <= BigUint::one() << s);
    }
    // Known survivor counts.
    for (t, n) in [(16usize, 2114u64), (20, 27328)] {
        assert_eq!(totals[t], BigUint::from(n));
        assert_eq!(enumerate(t, kmin, p3).len() as u64, n);
    }
    // 27 has coefficient stopping time 59 under the shortcut map.
    let mut node = Node { k: 0, start: 27, image: 27 };
    for _ in 0..5 {
        node = if node.image & 1 == 1 { Node { k: node.k + 1, image: (3 * node.image + 1) / 2, ..node } } else { Node { image: node.image / 2, ..node } };
    }
    assert_eq!(follow(node, 5, 100, kmin), 58 - 5);
    // The ratio helper.
    assert_eq!(log2_floor_ratio(&BigUint::from(8u32), &BigUint::from(1u32)), 3);
    assert_eq!(log2_floor_ratio(&BigUint::from(7u32), &BigUint::from(1u32)), 2);
    assert_eq!(log2_floor_ratio(&BigUint::from(1u32), &BigUint::from(3u32)), -2);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    let top = BOUND_J.iter().max().unwrap() + R_MAX + 64;
    let kmin = kmin_table(top + 8);
    let (totals, rows) = survivor_counts(top, 512, &kmin);
    let p3: Vec<u128> = (0..=80u32).map(|i| 3u128.pow(i)).collect();
    self_test(&kmin, &totals, &p3);
    let counts = check_counts(&kmin, &totals, &p3);
    let steps = check_steps(&kmin, &totals, &p3);
    let split = check_split(&kmin, &rows, &p3);
    let suffix = check_suffix_sets(&kmin);
    let mass = check_mass(&kmin, &totals, &rows);
    let tail = check_tail();
    let order = check_order();
    let bounds = check_bounds(&totals);
    let checks = json!({"counts": counts, "proof_steps": steps, "decomposition": split, "suffix_sets": suffix,
        "class_mass": mass, "tail": tail, "order_of_three": order, "bounds": bounds});
    if args.len() == 3 && (args[1] == "--checks-only" || args[1] == "--quick") {
        std::fs::write(&args[2], pretty(&checks)).unwrap();
        return;
    }
    let root = root();
    let out = root.join(OUT);
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join("finite-checks.json"), pretty(&checks)).unwrap();
    let mut hashes = Map::new();
    for f in [DOC, SELF, &format!("{OUT}/finite-checks.json")] {
        hashes.insert(f.to_string(), Value::from(sha(&root.join(f))));
    }
    let summary = json!({
        "count_lengths": checks["counts"]["lengths"],
        "count_window": checks["counts"]["window"],
        "largest_squared_deviation_over_prediction": checks["counts"]["largest_squared_deviation_over_prediction"],
        "mean_square_relative_deviation": checks["counts"]["mean_square_relative_deviation"]["rows"],
        "proof_step_cases": checks["proof_steps"]["rows"].as_array().unwrap().iter().map(|r| json!([r["t"], r["L"], r["r"]])).collect::<Vec<_>>(),
        "bounds": checks["bounds"]["rows"],
        "least_j_with_bound_below_one_for_L_1": checks["bounds"]["least_j_with_bound_below_one_for_L_1"],
        "bound_for_L_1_below_one_for_every_j_in": checks["bounds"]["bound_for_L_1_below_one_for_every_j_in"]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": summary,
        "certified_finite_claims": [
            "The exact number M(t,L) of starts below 2^t whose parity word of length t+L is a coefficient survivor, for the listed lengths and L up to 8, and its deviation from #G_(t+L)/2^L",
            "The deterministic steps of the proof of Theorem 2 for the listed (t,L,r): the description of M(t,L) by admissible sets, the count of boundary words, the effect of smoothing, and for every class the inequality between the smoothed count and the pair sums Q_k and Q_k^0, in exact rational arithmetic",
            "The integer statements behind the decomposition in the proof of Theorem 1 for the listed (t,l,L): the congruence for X of a concatenation, for every survivor, and the weights of the Cauchy-Schwarz step",
            "For the listed suffix lengths, the number of distinct suffix sets is at most l(l+3)/2+1 and each contains G_l",
            "For T = 2^j, 4 <= j <= 8, and every T <= t < 2T: the class masses p_t(k') sum to one and obey the stated geometric bound",
            "The tail estimate 40 T^3 (3/5)^(J+1) <= 1 for T = 2^j, 4 <= j <= 1000, and the order of 3 modulo 2^n for 3 <= n <= 64",
            "The exact value of the right side of Theorem 2 at T = 2^j for the listed j and L, minimised over r up to 600",
            "For L = 1 the right side of Theorem 2 at T = 2^j, minimised over r up to 600, is at least one for 4 <= j < j0 and below one for every j0 <= j <= 400, where j0 is the recorded least_j_with_bound_below_one_for_L_1"],
        "written_claims": ["Theorems 1 and 2 and Corollary 3 of the note; they use Lemmas 1, 2, 3 and 9 and the proof of Theorem 10 of docs/SURVIVOR-BINARY-CONTINUATION.md"],
        "external_dependencies": [],
        "not_kernel_formalized": ["All of the above"],
        "not_proved": [
            "Any statement for an individual length t",
            "Any statement for continuation depths L beyond 0.4518 log2 t",
            "Any improvement of the exponent of the survivor count",
            "Any statement separating 3x+1 from 3x-1",
            "Exclusion of nontrivial cycles or divergent trajectories"],
        "commands": ["cargo run --release --locked --bin verify-survivor-count-most-lengths"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
