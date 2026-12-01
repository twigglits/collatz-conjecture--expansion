//! Finite checks for docs/SURVIVOR-DECAY-UNIFORM.md.
//!
//! Exact integer arithmetic, except where a block is labelled floating
//! point. The checks are:
//! - Lemma 1 (the cut at the minimum) on words: every word up to the
//!   listed length has exactly one cut;
//! - Lemma 1 as a formula: at every state of every class up to the listed
//!   length, the number of completions equals the sum over the cuts;
//! - Lemma 2 (zeros, with an absolute constant) at every state of height
//!   at least eta + 2 of every class up to the listed length, and of the
//!   listed larger classes;
//! - the steps of the proof of Lemma 2 for every pair (A, B) in the listed
//!   range: the two numbers m, the two ballot bounds for descending words,
//!   the inequality between integers, and the ratio itself;
//! - the inequalities between constants that the proofs use, and an
//!   illustration of the sizes in Theorem 4 (floating point).
//! No Collatz proof.

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-decay-uniform.rs";
const DOC: &str = "docs/SURVIVOR-DECAY-UNIFORM.md";
const OUT: &str = "results/survivor-decay-uniform";

/// rho_* = RHO_NUM / RHO_DEN, the constant of Lemma 2.
const RHO_NUM: u32 = 456;
const RHO_DEN: u32 = 49;
/// R_t = floor(J_t / KAPPA) - 1 in Theorem 4.
const KAPPA: f64 = 310.0;

/// Every word of length at most WORD_MAX is cut by enumeration.
const WORD_MAX: usize = 20;
const QUICK_WORD_MAX: usize = 12;
/// The formula of Lemma 1 is checked at every state of every class of length at most CUT_MAX.
const CUT_MAX: usize = 64;
const QUICK_CUT_MAX: usize = 24;
/// Lemma 2 is checked at every state of every class of length at most LAW_ALL_MAX.
const LAW_ALL_MAX: usize = 160;
const QUICK_LAW_ALL_MAX: usize = 40;
/// Further classes (t, r0), K = kmin(t) + r0, for Lemma 2.
const LAW: [(usize, usize); 20] = [
    (200, 0), (200, 1), (200, 3), (200, 10), (200, 40),
    (300, 0), (300, 1), (300, 3), (300, 10), (300, 60),
    (450, 0), (450, 1), (450, 3), (450, 10), (450, 100),
    (600, 0), (600, 1), (600, 3), (600, 10), (600, 150),
];
const QUICK_LAW: [(usize, usize); 2] = [(60, 0), (60, 10)];
/// Pairs (A, B) with A at most PAIR_MAX for the steps of the proof of Lemma 2.
const PAIR_MAX: usize = 300;
const QUICK_PAIR_MAX: usize = 40;
/// The range of R for the inequalities between constants.
const R_BOUND: usize = 200;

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

fn parallel_indexed<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<R>>> = (0..n).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..threads().min(n.max(1)) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                *slots[i].lock().unwrap() = Some(f(i));
            });
        }
    });
    slots.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
}

/// len3[a] = bit length of 3^a. For a >= 0 and b >= 0: 3^a < 2^b iff len3[a] <= b.
/// For a >= 1 and b >= 0: 3^a > 2^b iff len3[a] > b.
fn len3_table(max_a: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(max_a + 1);
    let mut p = BigUint::one();
    for _ in 0..=max_a {
        out.push(p.bits() as usize);
        p *= 3u32;
    }
    out
}

/// 3^a < 2^b.
fn below(len3: &[usize], a: usize, b: usize) -> bool {
    len3[a] <= b
}

/// 3^a > 2^b.
fn above(len3: &[usize], a: usize, b: usize) -> bool {
    a >= 1 && len3[a] > b
}

/// (s, k) is a state: it is (0, 0) or 3^k > 2^s.
fn is_state(len3: &[usize], s: usize, k: usize) -> bool {
    (s == 0 && k == 0) || above(len3, k, s)
}

fn kmin_of(len3: &[usize], s: usize) -> usize {
    let mut k = 1;
    while len3[k] <= s {
        k += 1;
    }
    k
}

fn ppm(num: &BigUint, den: &BigUint) -> u64 {
    (num * BigUint::from(1_000_000u32) / den).to_u64().unwrap()
}

// ---------------------------------------------------------------------------
// Lemma 1 on words
// ---------------------------------------------------------------------------

/// For every word of the given length: the number of indices i such that the
/// first i letters form a descending word and the other letters a survivor word.
/// Returns the number of words, after checking that the number of such indices is one.
fn check_words(len: usize, len3: &[usize]) -> u64 {
    let mut ones = vec![0usize; len + 1];
    for w in 0u64..(1u64 << len) {
        for i in 0..len {
            ones[i + 1] = ones[i] + ((w >> i) & 1) as usize;
        }
        let mut cuts = 0;
        for i in 0..=len {
            // descending: every nonempty suffix of the first i letters has 3^ones < 2^length
            let desc = (0..i).all(|j| below(len3, ones[i] - ones[j], i - j));
            // survivor word: every nonempty prefix of the other letters has 3^ones > 2^length
            let surv = (i + 1..=len).all(|j| above(len3, ones[j] - ones[i], j - i));
            if desc && surv {
                cuts += 1;
            }
        }
        assert_eq!(cuts, 1, "a word of length {len} has exactly one cut");
    }
    1u64 << len
}

// ---------------------------------------------------------------------------
// The two counts
// ---------------------------------------------------------------------------

/// g[m][b] = #G_(m,b): words of length m with b ones, every nonempty prefix with 3^ones > 2^length.
fn survivor_table(max: usize, len3: &[usize]) -> Vec<Vec<BigUint>> {
    let mut g: Vec<Vec<BigUint>> = (0..=max).map(|m| vec![BigUint::zero(); m + 1]).collect();
    g[0][0] = BigUint::one();
    for m in 1..=max {
        for b in 0..=m {
            if !above(len3, b, m) {
                continue;
            }
            // by the last letter: the word without it is a survivor word
            let mut x = BigUint::zero();
            if b >= 1 {
                x += &g[m - 1][b - 1];
            }
            if b <= m - 1 {
                x += &g[m - 1][b];
            }
            g[m][b] = x;
        }
    }
    g
}

/// d[a][b] = GR(a, b): descending words with a zeros and b ones (every nonempty suffix has
/// 3^ones < 2^length). By the first letter: the word without it is descending.
fn descending_table(max_a: usize, max_b: usize, len3: &[usize]) -> Vec<Vec<BigUint>> {
    let mut d: Vec<Vec<BigUint>> = (0..=max_a).map(|_| vec![BigUint::zero(); max_b + 1]).collect();
    d[0][0] = BigUint::one();
    for a in 0..=max_a {
        for b in 0..=max_b {
            if a + b == 0 || !below(len3, b, a + b) {
                continue;
            }
            let mut x = BigUint::zero();
            if a >= 1 {
                x += &d[a - 1][b];
            }
            if b >= 1 {
                x += &d[a][b - 1];
            }
            d[a][b] = x;
        }
    }
    d
}

/// N(s, k): the number of completions from the state (s, k) in the class (t, K).
fn completions(t: usize, big_k: usize, len3: &[usize]) -> Vec<Vec<BigUint>> {
    let mut n: Vec<Vec<BigUint>> = (0..=t).map(|_| vec![BigUint::zero(); big_k + 2]).collect();
    n[t][big_k] = BigUint::one();
    for s in (0..t).rev() {
        for k in 0..=big_k {
            if !is_state(len3, s, k) {
                continue;
            }
            let mut x = n[s + 1][k + 1].clone();
            if is_state(len3, s + 1, k) {
                x += &n[s + 1][k];
            }
            n[s][k] = x;
        }
    }
    n
}

// ---------------------------------------------------------------------------
// Lemma 1 as a formula
// ---------------------------------------------------------------------------

/// Every class of length t: at every state, N(s, k) is the sum over A, B of
/// [(s + A + B, k + B) is a state] GR(A, B) #G_(n - A - B, a - B). Returns (classes, states).
fn check_cut(t: usize, len3: &[usize], g: &[Vec<BigUint>], d: &[Vec<BigUint>]) -> (u64, u64) {
    let (mut classes, mut states) = (0u64, 0u64);
    for big_k in kmin_of(len3, t)..=t {
        classes += 1;
        let n = completions(t, big_k, len3);
        for s in 0..t {
            for k in 0..=big_k {
                if !is_state(len3, s, k) {
                    continue;
                }
                let (len, a) = (t - s, big_k - k);
                if a > len {
                    continue;
                }
                let mut sum = BigUint::zero();
                for left in 0..=len {
                    for b in 0..=left.min(a) {
                        let (za, right) = (left - b, len - left);
                        if a - b > right || d[za][b].is_zero() || g[right][a - b].is_zero() {
                            continue;
                        }
                        if is_state(len3, s + left, k + b) {
                            sum += &d[za][b] * &g[right][a - b];
                        }
                    }
                }
                assert_eq!(sum, n[s][k], "Lemma 1 at the state ({s}, {k}) of the class ({t}, {big_k})");
                states += 1;
            }
        }
    }
    (classes, states)
}

// ---------------------------------------------------------------------------
// Lemma 2 at every state of a class
// ---------------------------------------------------------------------------

/// Returns (states of height at least eta + 2 with a >= 1, the largest rho in millionths, its state).
fn check_law(t: usize, big_k: usize, len3: &[usize]) -> (u64, u64, (usize, usize)) {
    let n = completions(t, big_k, len3);
    let (mut states, mut worst, mut at) = (0u64, 0u64, (0, 0));
    for s in 0..t {
        for k in 0..=big_k {
            if !is_state(len3, s, k) {
                continue;
            }
            let (len, a) = (t - s, big_k - k);
            if a == 0 || a > len {
                continue;
            }
            // H >= eta + 2, that is theta = len - a log2 3 >= 2, that is ceil(theta) >= 3
            if len as i64 + 1 - (len3[a] as i64) < 3 {
                continue;
            }
            states += 1;
            assert!(is_state(len3, s + 1, k));
            let (after_one, after_zero) = (&n[s + 1][k + 1], &n[s + 1][k]);
            assert!(!after_zero.is_zero(), "N(s+1, k) > 0");
            assert!(after_one * RHO_DEN <= after_zero * RHO_NUM, "Lemma 2 at the state ({s}, {k}) of the class ({t}, {big_k})");
            let r = ppm(after_one, after_zero);
            if r > worst {
                (worst, at) = (r, (s, k));
            }
        }
    }
    (states, worst, at)
}

// ---------------------------------------------------------------------------
// The steps of the proof of Lemma 2
// ---------------------------------------------------------------------------

fn check_pairs(max_a: usize, len3: &[usize]) -> Value {
    // 12 A > 7 B + 31 for every pair of the range, so B < 12 A / 7.
    let max_b = 12 * max_a / 7 + 1;
    let d = descending_table(max_a, max_b + 1, len3);
    let (mut pairs, mut worst, mut worst_at, mut worst_bound, mut worst_bound_at) = (0u64, 0u64, (0, 0), 0u64, (0, 0));
    for a in 1..=max_a {
        // c = C(a + b, a), updated with b
        let mut c = BigUint::one();
        for b in 0..=max_b {
            if b >= 1 {
                c = c * BigUint::from(a + b) / BigUint::from(b);
            }
            // the range: 2^(A+B) > 2 * 3^(B+1), that is 3^(B+1) < 2^(A+B-1)
            if a + b < 1 || !below(len3, b + 1, a + b - 1) {
                continue;
            }
            pairs += 1;
            // m0: 2^(m0-1) 3^(B+1) < 2^(A+B) < 2^m0 3^(B+1)
            let m0 = a + b + 1 - len3[b + 1];
            assert!(m0 >= 2);
            assert!(below(len3, b + 1, a + b + 1 - m0) && above(len3, b + 1, a + b - m0));
            // m1: the least m with 2^(A+B) < 2^m 3^B
            let m1 = if b == 0 { a + 1 } else { a + b + 1 - len3[b] };
            assert!(m1 >= 1 && (b == 0 || (above(len3, b, a + b - m1) && !above(len3, b, a + b + 1 - m1))));
            assert!(m1 <= m0 + 2, "the second number m is at most the first plus two");
            // beta > 19/12
            assert!(12 * a > 7 * b + 31);
            // the bound for descending words with A zeros and B ones
            let upper = &d[a][b];
            assert!(upper * BigUint::from(a + 1) <= &c * BigUint::from(m1), "the upper ballot bound");
            // C(a + b, a - 1) = C(a + b, a) a / (b + 1)
            let c_low = &c * BigUint::from(a) / BigUint::from(b + 1);
            let lower = &d[a - 1][b + 1];
            assert!(&c_low * BigUint::from(m0) <= lower * BigUint::from(a + b), "the lower ballot bound");
            // the inequality between integers
            let lhs = BigUint::from(RHO_DEN) * BigUint::from(m0 + 2) * BigUint::from(b + 1) * BigUint::from(a + b);
            let rhs = BigUint::from(RHO_NUM) * BigUint::from(m0) * BigUint::from(a) * BigUint::from(a + 1);
            assert!(lhs <= rhs, "49 (m + 2)(B + 1)(A + B) <= 456 m A (A + 1)");
            let bound = ppm(
                &(BigUint::from(m0 + 2) * BigUint::from(b + 1) * BigUint::from(a + b)),
                &(BigUint::from(m0) * BigUint::from(a) * BigUint::from(a + 1)),
            );
            if bound > worst_bound {
                (worst_bound, worst_bound_at) = (bound, (a, b));
            }
            // the ratio
            assert!(!lower.is_zero());
            assert!(upper * RHO_DEN <= lower * RHO_NUM, "GR(A, B) <= rho_* GR(A - 1, B + 1)");
            let r = ppm(upper, lower);
            if r > worst {
                (worst, worst_at) = (r, (a, b));
            }
        }
    }
    json!({
        "A_up_to": max_a, "pairs": pairs,
        "largest_GR(A,B)/GR(A-1,B+1)_in_millionths": worst, "at_(A,B)": [worst_at.0, worst_at.1],
        "largest_(m+2)(B+1)(A+B)/(m_A_(A+1))_in_millionths": worst_bound, "at_(A,B)_": [worst_bound_at.0, worst_bound_at.1]})
}

// ---------------------------------------------------------------------------
// Constants and sizes (floating point)
// ---------------------------------------------------------------------------

const C1: f64 = 1.17e11;

fn one_minus_lambda() -> f64 {
    let c = RHO_DEN as f64 / (RHO_DEN + RHO_NUM) as f64;
    (1.0 - 0.5f64.sqrt()) * c * c / (2.0 * 3f64.log2())
}

fn check_constants() -> Value {
    // exact: beta > 19/12
    assert!(BigUint::from(3u32).pow(12) > BigUint::from(2u32).pow(19));
    let beta = 3f64.log2();
    let x = beta - 1.0;
    let rho = 2.0 * beta / (x * x);
    assert!(rho > 9.2638 && rho < 9.2639 && rho < RHO_NUM as f64 / RHO_DEN as f64);
    assert!(2.0 * (12.0 / 7.0) * (19.0 / 7.0) == RHO_NUM as f64 / RHO_DEN as f64 || (2.0f64 * 12.0 * 19.0 / 49.0 - 456.0 / 49.0).abs() < 1e-12);
    assert!(RHO_DEN + RHO_NUM == 505);
    let oml = one_minus_lambda();
    assert!(oml > 8.699e-4 && oml < 8.7e-4);
    let half_log = 0.5 * (1.0 / x).ln();
    assert!(half_log < 0.2682 && KAPPA * oml > 0.2696, "310 (1 - lambda_*) > log(1/(beta-1)) / 2");
    for r in 0..=R_BOUND {
        let rf = r as f64;
        // the tail of the class masses: beta * sum_{r' > R} (1 + 3r') x^r' < 31.5 (R+1) x^(R+1)
        let tail = beta * ((3.0 * rf + 4.0) / (1.0 - x) + 3.0 * x / ((1.0 - x) * (1.0 - x)));
        assert!(tail < 31.5 * (rf + 1.0));
        // c_1(R) <= 25521 (R+1)^3 25^(R+1)
        assert!(57.0 * (rf + 5.2) * (2.71 * rf + 12.3) * (2.0 * rf + 7.0) <= 25521.0 * (rf + 1.0).powi(3));
    }
    assert!(4.0 + 31.5 + 1.0 <= 40.0);
    // the proof of Theorem 4
    let tau0 = 2.0 * 25.4 * KAPPA;
    assert!(C1.ln() > 25.4 && tau0 == 15748.0);
    assert!(25f64.ln() / tau0 < 0.00021 && half_log / tau0 < 0.0000171);
    for tau in [tau0, 1e5, 1e6, 1e9, 1e12, 1e20] {
        // R + 1 <= tau / 15748 =: r1
        let r1 = tau / tau0;
        // n_0 = ceil(sqrt t) >= 50 (R + 3)
        assert!(tau / 2.0 >= (50.0 * (r1 + 2.0)).ln());
        // 2 * 25521 (R+1)^3 25^(R+1) <= t^(1/8), the first term of Theorem 3 with n_0 = ceil(sqrt t)
        assert!((2.0 * 25521.0f64).ln() + 3.0 * tau.ln() + 0.00021 * tau <= tau / 8.0);
        // 21 t e^(-sqrt(t)/21) <= 1/t, in logarithms
        assert!((21f64.ln() + 2.0 * tau).ln() + 21f64.ln() <= tau / 2.0);
        // 2 t^(-1/8) <= (beta - 1)^((R+1)/2)
        assert!(2f64.ln() - tau / 8.0 <= -0.0000171 * tau);
        // 1 / #G_t <= 2^(-floor(t/3)) <= x^(R+1)
        assert!(r1 * (1.0 / x).ln() <= (tau.exp().min(1e300) / 3.0 - 1.0) * 2f64.ln());
        // Corollary 5: L + r + 1 <= 0.7 log2(1/eps) < log t / 28000 <= sqrt(t)/2, and eps^(1/10) >= 2^(-sqrt(t)/4)
        assert!(0.7 * (1.0 / x).log2() < 0.55 && 0.55 / tau0 < 1.0 / 28000.0);
        assert!((tau / 28000.0).ln() <= tau / 2.0 - 2f64.ln());
        assert!((1.0 / x).ln() * r1 / 10.0 <= (tau / 2.0).exp().min(1e300) * 2f64.ln() / 4.0);
    }
    // asymptotics: log(1/eps_t) ~ log(1/x) log t / (2 * 310 log log t), and 2 * 310 / log(1/x) = 1156.3...
    let limit = 2.0 * KAPPA / (1.0 / x).ln();
    assert!(limit > 1156.2 && limit < 1156.4);
    // the explicit bound for log t >= 10^7: the steps of its proof
    assert!(C1.ln() < 25.49 && 25.49 + 1.0000001f64.ln() < 25.5, "log(C_1 log(t+2)) <= 25.5 + log log t");
    let lam7 = 25.5 + 1e7f64.ln();
    let m7 = (5e6 - 7f64.ln()) / (KAPPA * lam7) - 1.0 - 1.0 / KAPPA;
    assert!(m7 >= 386.0 && (40.0f64 * 386.0).ln() / 386.0 < 0.025, "R_t + 1 >= 386 and log(40m)/m < 0.025");
    let slope = ((1.0 / x).ln() - 0.025) / (2.0 * KAPPA);
    assert!(slope > 1.0 / 1212.9 && ((1.0 / x).ln() - 0.025) * (1.0 + 1.0 / KAPPA + 7f64.ln() / (KAPPA * 25.5)) < 0.52);
    assert!((1.0 / 1212.9 - 1.0 / 1250.0) * 1e7 / lam7 > 0.52);
    // Corollaries 5 and 6 for log t >= 10^7
    assert!(10.0 * 1250.0 * 2f64.ln() < 8700.0 && 10.0 * 1250.0 == 12500.0 && 200.0 * 1250.0 == 250000.0);
    json!({
        "exact": ["3^12 > 2^19"],
        "floating_point": {
            "2beta/(beta-1)^2": format!("{rho:.5}"),
            "456/49": format!("{:.5}", RHO_NUM as f64 / RHO_DEN as f64),
            "c_*": format!("{:.6}", RHO_DEN as f64 / 505.0),
            "1-lambda_*": format!("{oml:.5e}"),
            "310(1-lambda_*)": format!("{:.5}", KAPPA * oml),
            "log(1/(beta-1))/2": format!("{half_log:.5}"),
            "inequalities_checked_for_R_up_to": R_BOUND}})
}

fn j_of_tau(tau: f64) -> f64 {
    ((tau / 2.0 - 7f64.ln()) / (C1.ln() + tau.ln())).floor()
}

/// R_t = floor(J_t / 310) - 1, defined when J_t >= 310.
fn r_of_j(j: f64) -> Option<f64> {
    if j < KAPPA { None } else { Some((j / KAPPA).floor() - 1.0) }
}

/// log10 of epsilon_t = 40 (R + 1) (log2(3) - 1)^(R + 1).
fn log10_epsilon(r: f64) -> f64 {
    (40.0 * (r + 1.0)).log10() + (r + 1.0) * (3f64.log2() - 1.0).log10()
}

fn least_tau(pred: impl Fn(f64) -> bool) -> f64 {
    let (mut lo, mut hi) = (1e2f64, 1e30f64);
    assert!(!pred(lo) && pred(hi));
    for _ in 0..200 {
        let mid = (lo * hi).sqrt();
        if pred(mid) { hi = mid } else { lo = mid }
    }
    hi
}

fn three_digits(x: f64) -> String {
    format!("{x:.2e}")
}

fn illustration() -> Value {
    let rows: Vec<Value> = [1e5f64, 1e6, 1e7, 1e8, 1e10, 1e12, 1e15, 1e20]
        .iter()
        .map(|&tau| {
            let j = j_of_tau(tau);
            let r = r_of_j(j);
            let eps = r.map(|r| format!("{:.2}", log10_epsilon(r)));
            // log t / (log(1/eps_t) log log t), which tends to 2 * 310 / log(1/(beta-1)) = 1156.3
            let ratio = r.map(|r| format!("{:.0}", tau / (-log10_epsilon(r) * 10f64.ln() * tau.ln())));
            json!([format!("{tau:e}"), format!("{j:.0}"), r.map(|r| format!("{r:.0}")), eps, ratio])
        })
        .collect();
    let t_defined = least_tau(|tau| j_of_tau(tau) >= KAPPA);
    let t_below_one = least_tau(|tau| r_of_j(j_of_tau(tau)).is_some_and(|r| log10_epsilon(r) < 0.0));
    let t_corollary = least_tau(|tau| r_of_j(j_of_tau(tau)).is_some_and(|r| log10_epsilon(r) <= -10.0 * 2f64.log10()));
    let beta = 3f64.log2();
    let gamma = -(1.0 / beta) * (1.0 / beta).log2() - (1.0 - 1.0 / beta) * (1.0 - 1.0 / beta).log2();
    // Corollary 6 is below the sieve count when 760 * 2^(-(1 - gamma) L_t) < 1, L_t = floor(log2(1/epsilon_t) / 10).
    let t_sieve = least_tau(|tau| {
        r_of_j(j_of_tau(tau)).is_some_and(|r| {
            let l_t = (-log10_epsilon(r) * 10f64.log2() / 10.0).floor();
            l_t >= 1.0 && 760f64.log2() - (1.0 - gamma) * l_t < 0.0
        })
    });
    // the explicit bound of Theorem 4 on a grid: log(1/eps_t) >= tau / (1250 (log tau + 25.5)) for tau >= 10^7
    let (mut tau, mut grid, mut least_margin) = (1e7f64, 0u64, f64::INFINITY);
    while tau <= 1e30 {
        let r = r_of_j(j_of_tau(tau)).expect("R_t is defined on the grid");
        let log_inverse_eps = -log10_epsilon(r) * 10f64.ln();
        let bound = tau / (1250.0 * (tau.ln() + 25.5));
        assert!(log_inverse_eps >= bound, "the explicit bound at tau = {tau}");
        least_margin = least_margin.min(log_inverse_eps / bound);
        grid += 1;
        tau *= 1.01;
    }
    // the least R + 1 with 40 (R+1) x^(R+1) below one, and at most 2^(-10)
    let first = |bound: f64| (0u64..10_000).find(|&r| log10_epsilon(r as f64) <= bound).unwrap() + 1;
    json!({
        "note": "floating point; tau = log t, and log(t + 2) is replaced by tau",
        "columns": ["tau", "J_t", "R_t", "log10 of epsilon_t of Theorem 4", "tau / (log(1/epsilon_t) log tau)"],
        "rows": rows,
        "explicit_bound_for_tau_at_least_1e7": {"grid_points": grid, "grid_ratio": "1.01", "up_to_tau": "1e30", "least_value_of_log(1/epsilon_t)_over_the_bound": format!("{least_margin:.4}")},
        "least_R_plus_1_with_epsilon_below_one": first(-1e-12),
        "least_R_plus_1_with_epsilon_at_most_2^(-10)": first(-10.0 * 2f64.log10()),
        "least_tau_with_J_t_at_least_310": three_digits(t_defined),
        "least_tau_with_epsilon_t_below_one": three_digits(t_below_one),
        "least_tau_with_epsilon_t_at_most_2^(-10)": three_digits(t_corollary),
        "least_tau_with_the_bound_of_Corollary_6_below_the_sieve_count": three_digits(t_sieve)})
}

fn utc_now() -> String {
    let d = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = d.as_secs() as i64;
    let micros = d.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let quick = args.len() == 3 && args[1] == "--quick";
    let len3 = len3_table(5000);
    // self-tests
    assert_eq!(kmin_of(&len3, 16), 11);
    assert!(is_state(&len3, 3, 2) && !is_state(&len3, 2, 1) && is_state(&len3, 0, 0));
    assert!(below(&len3, 0, 1) && !below(&len3, 0, 0) && below(&len3, 1, 2) && !below(&len3, 1, 1));
    assert!(above(&len3, 1, 1) && !above(&len3, 1, 2) && !above(&len3, 0, 0));
    {
        // #G_3 = 2 and #G_(5,4) = 3. Descending words: 0; 10; 100 and 010; 1000, 0100 and 0010;
        // 1100 and 1010; and no word that ends in a one.
        let g = survivor_table(6, &len3);
        let d = descending_table(4, 4, &len3);
        assert_eq!(&g[3][2] + &g[3][3], BigUint::from(2u32));
        assert_eq!(g[5][4], BigUint::from(3u32));
        assert_eq!(d[1][0], BigUint::one());
        assert_eq!(d[1][1], BigUint::one());
        assert_eq!(d[2][1], BigUint::from(2u32));
        assert_eq!(d[3][1], BigUint::from(3u32));
        assert_eq!(d[2][2], BigUint::from(2u32));
        assert!(d[0][1].is_zero() && d[1][2].is_zero());
    }
    let constants = check_constants();
    let word_max = if quick { QUICK_WORD_MAX } else { WORD_MAX };
    let words: u64 = parallel_indexed(word_max + 1, |len| check_words(len, &len3)).iter().sum();
    let cut_max = if quick { QUICK_CUT_MAX } else { CUT_MAX };
    let g = survivor_table(cut_max, &len3);
    let d = descending_table(cut_max, cut_max, &len3);
    let cut = parallel_indexed(cut_max, |i| check_cut(cut_max - i, &len3, &g, &d));
    let (cut_classes, cut_states) = cut.iter().fold((0, 0), |x, y| (x.0 + y.0, x.1 + y.1));
    let law_all_max = if quick { QUICK_LAW_ALL_MAX } else { LAW_ALL_MAX };
    let all_jobs: Vec<(usize, usize)> = (1..=law_all_max).rev().flat_map(|t| (kmin_of(&len3, t)..=t).map(move |k| (t, k))).collect();
    let all = parallel_indexed(all_jobs.len(), |i| check_law(all_jobs[i].0, all_jobs[i].1, &len3));
    let (mut all_states, mut all_worst, mut all_at) = (0u64, 0u64, (0, 0, 0, 0));
    for (job, res) in all_jobs.iter().zip(&all) {
        all_states += res.0;
        if res.1 > all_worst {
            (all_worst, all_at) = (res.1, (job.0, job.1, res.2.0, res.2.1));
        }
    }
    let law_jobs: &[(usize, usize)] = if quick { &QUICK_LAW } else { &LAW };
    let law: Vec<Value> = parallel_indexed(law_jobs.len(), |i| {
        let (t, r0) = law_jobs[i];
        let big_k = kmin_of(&len3, t) + r0;
        let (states, worst, at) = check_law(t, big_k, &len3);
        json!([t, r0, len3[big_k] - t, states, worst, [at.0, at.1]])
    });
    let pairs = check_pairs(if quick { QUICK_PAIR_MAX } else { PAIR_MAX }, &len3);
    let checks = json!({
        "constants": constants,
        "lemma_1_words": {"lengths_up_to": word_max, "words": words},
        "lemma_1_formula": {"lengths_up_to": cut_max, "classes": cut_classes, "states": cut_states},
        "lemma_2_all_classes": {"lengths_up_to": law_all_max, "classes": all_jobs.len(), "states_with_height_at_least_eta_plus_2": all_states, "largest_rho_in_millionths": all_worst, "at_(t,K,s,k)": [all_at.0, all_at.1, all_at.2, all_at.3]},
        "lemma_2_larger_classes": {"columns": ["t", "r0", "q", "states_with_height_at_least_eta_plus_2", "largest_rho_in_millionths", "at_(s,k)"], "rows": law},
        "lemma_2_steps": pairs,
        "sizes_floating_point": illustration()});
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
        "lemma_1_words": checks["lemma_1_words"], "lemma_1_formula": checks["lemma_1_formula"],
        "lemma_2_all_classes": checks["lemma_2_all_classes"], "lemma_2_steps": checks["lemma_2_steps"]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": summary,
        "certified_finite_claims": [
            "Lemma 1 on words: every word of length at most the listed length has exactly one index i such that its first i letters form a descending word and its other letters a survivor word",
            "Lemma 1 as a formula: at every state (s, k) with a <= n of every class of length at most the listed length, the number of completions equals the sum over A, B of [(s+A+B, k+B) is a state] GR(A, B) #G_(n-A-B, a-B)",
            "Lemma 2 in the form 49 N(s+1, k+1) <= 456 N(s+1, k), with N(s+1, k) > 0, at every state with a >= 1 and height at least eta + 2 of every class of length at most the listed length and of the listed larger classes",
            "The steps of the proof of Lemma 2 for every pair (A, B) with 1 <= A <= the listed bound and 2^(A+B) > 2 * 3^(B+1): the number m with 2^(m-1) 3^(B+1) < 2^(A+B) < 2^m 3^(B+1) is at least 2; the least m' with 2^(A+B) < 2^m' 3^B is at most m + 2; 12 A > 7 B + 31; (A+1) GR(A, B) <= m' C(A+B, A); m C(A+B, A-1) <= (A+B) GR(A-1, B+1); 49 (m+2)(B+1)(A+B) <= 456 m A (A+1); and 49 GR(A, B) <= 456 GR(A-1, B+1)",
            "3^12 > 2^19"],
        "floating_point_checks": [
            "The inequalities between constants used in the proofs of Lemma 2, Theorem 4 and Corollary 5",
            "The illustration of sizes"],
        "written_claims": ["Lemmas 1 and 2, Theorems 3 and 4 and Corollaries 5 and 6 of the note in general"],
        "external_dependencies": ["K. Yu's theorem on linear forms in p-adic logarithms, through docs/SURVIVOR-DECAY-EFFECTIVE.md", "docs/SURVIVOR-DECAY-EFFECTIVE.md and the notes it rests on", "docs/SURVIVOR-BALLOT-BOUNDS.md and docs/SURVIVOR-DECAY-EVERY-LENGTH.md for the ballot bounds of the walk read backwards"],
        "not_kernel_formalized": ["Theorems 3 and 4 and Corollaries 5 and 6", "Of Lemmas 1 and 2: the case of the state (0, 0) in part 3 of Lemma 1, the descriptions by heights, that N(s+1, k) > 0, the reading of Lemma 2 as a probability, and its bound with real numbers. Integer forms of Lemma 1, for states with 3^k > 2^s, and of Lemma 2, with the constant 456/49, are the theorems NC_eq_cutSum and zero_law_uniform of lean/SurvivorBallotBounds.lean; that file is checked by the verifier of the ballot note, and this program does not run Lean"],
        "not_checked_by_this_computation": ["Theorems 3 and 4 and Corollaries 5 and 6 at any length: their first nontrivial lengths are far beyond computation", "The results of docs/SURVIVOR-DECAY-EFFECTIVE.md that the proofs use"],
        "not_proved": ["Any power saving", "Any statement at a depth proportional to t", "Any statement about individual Collatz trajectories, cycles or divergence"],
        "commands": ["cargo run --release --locked --bin verify-survivor-decay-uniform"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
