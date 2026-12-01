//! Finite checks for docs/SURVIVOR-DECAY-EFFECTIVE.md.
//!
//! Exact integer arithmetic (num-bigint), except where a block is labelled
//! floating point. The checks are:
//! - the constants j_0(q), rho_0(q) and the inequalities between the
//!   constants that the proofs use;
//! - Lemma 5 (zeros) at every state of height at least eta + 2 of the
//!   listed classes: the identity (3.1), the tail bound (3.2) for every j,
//!   and rho <= rho_0(q);
//! - Lemma 6 (the bulk on a long range) on the listed ranges: the size
//!   conditions, inequality (4.1), the per-state bound (4.2) with the
//!   constants of the lemma, a bound for the high states, and the exact
//!   probability of leaving the bulk;
//! - Lemma 8: the survivor counts #G_s against 2^(gamma s) / s^(3/2), and
//!   #G_(t+L) <= 190 * 2^(gamma L) * #G_t in bit lengths;
//! - data on the runs of h 3^(-n): the largest value of
//!   (b + 1) / (max(a, log2 h, 1) log n) on a grid (floating point);
//! - an illustration of the sizes in Theorems 1 and 2 (floating point).
//! No Collatz proof.

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-decay-effective.rs";
const DOC: &str = "docs/SURVIVOR-DECAY-EFFECTIVE.md";
const OUT: &str = "results/survivor-decay-effective";

/// Classes (t, r0), K = kmin(t) + r0, for Lemma 5.
const LAW: [(usize, usize); 22] = [
    (60, 0), (60, 1), (60, 2), (60, 3), (60, 6), (60, 10),
    (120, 0), (120, 1), (120, 2), (120, 3), (120, 6), (120, 10),
    (200, 0), (200, 1), (200, 2), (200, 3), (200, 6), (200, 10),
    (300, 0), (300, 1), (300, 2), (300, 3),
];
const QUICK_LAW: [(usize, usize); 3] = [(60, 0), (60, 3), (60, 10)];
/// Ranges (t, r0, R, n0) for Lemma 6; each satisfies n0 >= 50 (R + 3) and t >= 2 n0.
const BULK: [(usize, usize, usize, usize); 6] =
    [(1200, 0, 0, 150), (1200, 0, 0, 300), (1600, 1, 1, 200), (2400, 0, 0, 150), (2400, 0, 0, 600), (2400, 2, 2, 250)];
const QUICK_BULK: [(usize, usize, usize, usize); 1] = [(600, 0, 0, 150)];
/// Digit grid for the run data.
const GRID_H: [u64; 16] = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31];
const GRID_N: usize = 512;
const GRID_M: usize = 1024;
const QUICK_GRID_H: [u64; 2] = [1, 5];
const QUICK_GRID_N: usize = 64;
const QUICK_GRID_M: usize = 160;
/// Lemma 8: the survivor counts #G_s are compared for 500 <= t <= t + L <= COUNT_MAX.
const COUNT_MAX: usize = 2000;
const QUICK_COUNT_MAX: usize = 700;
/// The table of rho_0(q), and the range of R for the inequality used in the proof of Theorem 2.
const Q_TABLE: usize = 24;
const R_BOUND: usize = 200;
const QUICK_R_BOUND: usize = 20;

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

/// len3[a] = bit length of 3^a. For a >= 1 and b >= 0: 3^a > 2^b iff len3[a] > b,
/// and ceil(a log2 3) = len3[a].
fn len3_table(max_a: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(max_a + 1);
    let mut p = BigUint::one();
    for _ in 0..=max_a {
        out.push(p.bits() as usize);
        p *= 3u32;
    }
    out
}

/// (s, k) is a state: it is (0, 0) or 3^k > 2^s.
fn is_state(len3: &[usize], s: usize, k: usize) -> bool {
    (s == 0 && k == 0) || (k >= 1 && len3[k] > s)
}

fn kmin_of(len3: &[usize], s: usize) -> usize {
    let mut k = 1;
    while len3[k] <= s {
        k += 1;
    }
    k
}

fn binom(n: usize, k: usize) -> BigUint {
    let k = k.min(n - k);
    let mut x = BigUint::one();
    for i in 0..k {
        x = x * BigUint::from(n - i) / BigUint::from(i + 1);
    }
    x
}

fn ppm(num: &BigUint, den: &BigUint) -> u64 {
    (num * BigUint::from(1_000_000u32) / den).to_u64().unwrap()
}

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

/// The least j >= 0 with (3/2)^j >= (3 (1 + q))^q, that is 3^j >= 2^j (3 (1 + q))^q.
fn j0(q: usize) -> usize {
    let target = BigUint::from(3 * (1 + q)).pow(q as u32);
    let mut lhs = BigUint::one();
    let mut rhs = target;
    let mut j = 0;
    while lhs < rhs {
        lhs *= 3u32;
        rhs <<= 1;
        j += 1;
    }
    j
}

fn rho0(q: usize) -> usize {
    7 * j0(q) + 6 * q + 25
}

fn check_constants(r_bound: usize) -> Value {
    assert_eq!((j0(1), rho0(1)), (5, 66));
    assert_eq!((j0(2), rho0(2)), (11, 114));
    let table: Vec<Value> = (1..=Q_TABLE).map(|q| json!([q, j0(q), rho0(q)])).collect();
    // rho_0 is nondecreasing
    let mut prev = 0;
    for q in 1..=2 * r_bound + 2 {
        let r = rho0(q);
        assert!(r >= prev, "rho_0 is nondecreasing");
        prev = r;
    }
    // Floating point: the inequalities between constants used in the proofs.
    let beta = 3f64.log2();
    let x = beta - 1.0;
    let mut worst = 0f64;
    for r in 0..=r_bound {
        let q = 2 * r + 2;
        let rf = r as f64;
        let j = j0(q) as f64;
        assert!(j <= 1.0 + q as f64 * (3.0 * (1.0 + q as f64)).ln() / 1.5f64.ln() + 1e-9, "j_0(q) <= 1 + q log(3(1+q)) / log(3/2)");
        let ratio = (1.0 + rho0(q) as f64) / ((rf + 1.0) * (6.0 * rf + 9.0).ln());
        assert!(ratio < 55.01, "1 + rho_0(2R+2) < 55.01 (R+1) log(6R+9)");
        worst = worst.max(ratio);
        // the tail of the class masses: beta * sum_{r' > R} (1 + 3r') x^r' < 31.5 (R+1) x^(R+1)
        let tail = beta * ((3.0 * rf + 4.0) / (1.0 - x) + 3.0 * x / ((1.0 - x) * (1.0 - x)));
        assert!(tail < 31.5 * (rf + 1.0));
        // c_1(R) <= 25521 (R+1)^3 25^(R+1)
        assert!(57.0 * (rf + 5.2) * (2.71 * rf + 12.3) * (2.0 * rf + 7.0) <= 25521.0 * (rf + 1.0).powi(3));
    }
    let yu = (16.0 * std::f64::consts::E).powi(6) * 2f64.powf(4.5);
    assert!(yu < 1.5316e11 && yu * 3f64.ln() * 2f64.ln() < 1.17e11, "the constant of Lemma 4");
    assert!(14.0 / 1.5f64.ln() + 45.0 / 9f64.ln() < 55.01);
    let gain = (1.0 - 0.5f64.sqrt()) / (2.0 * beta);
    assert!(gain * 32751.0 > 55.01 * 55.01, "1 - lambda_R >= 1 / (32751 (R+1)^2 log^2(6R+9))");
    assert!(1e4 / 32751.0 > 0.305 && 0.5 * (1.0 / x).ln() < 0.2682);
    assert!(1e4 * 9f64.ln().powi(2) > 48277.0 && 1e4 * 9f64.ln().powi(2) < 48278.0);
    let c1_0: f64 = 57.0 * 5.2 * 12.3 * 7.0 * 25.0;
    assert!(c1_0 < 6.4e5);
    let one_minus_lambda0 = gain / (115.0 * 115.0);
    assert!(one_minus_lambda0 > 6.98e-6 && one_minus_lambda0 < 6.99e-6);
    // the constants of Lemma 6
    for r in 0..=r_bound {
        let rf = r as f64;
        let n0 = 50.0 * (rf + 3.0);
        let eta_max = beta * (rf + 1.0);
        let q_max = 2.0 * rf + 2.0;
        assert!(eta_max <= q_max, "q <= 2R + 2");
        assert!(n0 >= 25.0 && (n0 - 5.0) / beta >= n0 / 2.0, "a > n/2");
        assert!(0.188 * n0 > eta_max + 5.0, "z > n/4 and s - k > s/4");
        assert!(4.0 * q_max / n0 < 0.16, "(n + q)/z < 4.16");
        assert!(eta_max / (2.0 * n0) < 0.016, "eta / t < 0.016");
        assert!(n0 / 4.0 >= eta_max + 2.0, "the deviation of the high states");
    }
    assert!(1.0 / beta > 0.5 && 4.16f64 < 5.0);
    assert!(2.0 + 5.0 / beta <= 5.2, "(eta + 5)/beta + 1 < R + 5.2");
    assert!(beta / x <= 2.71 && beta / x + 5.0 / x + 1.0 <= 12.3, "(eta + 5)/(beta - 1) + 1 < 2.71R + 12.3");
    // the proof of Theorem 2
    let tau0 = 2.4e6f64;
    assert!(C1.ln() > 25.4 && 2.0 * 25.4 * 48278.0 > tau0 && tau0.powf(1.0 / 3.0) >= 133.0);
    for tau in [tau0, 1e7, 1e9, 1e12, 1e20] {
        // 2 * 25521 log t * 25^((log t)^(1/3)) <= t^(1/8), the first term of Theorem 1 with n_0 = ceil(sqrt t)
        assert!((2.0 * 25521.0f64).ln() + tau.ln() + 25f64.ln() * tau.powf(1.0 / 3.0) <= tau / 8.0);
        // 21 t e^(-sqrt(t)/21) <= 1/t, in logarithms
        assert!((21f64.ln() + 2.0 * tau).ln() + 21f64.ln() <= tau / 2.0);
        // 2 t^(-1/8) <= exp(-0.27 (log t)^(1/3))
        assert!(2f64.ln() - tau / 8.0 <= -0.27 * tau.powf(1.0 / 3.0));
    }
    assert!(4.0 + 31.5 + 1.0 <= 40.0);
    assert!(0.5 * (9.0f64 / 2e4).cbrt() > 1.0 / 30.0 && (9.0f64 / 2e4).cbrt() > 0.0766);
    // the proof of Corollary 3
    assert!(4.0 + 2.0 / 6f64.sqrt() <= 5.0 && 300.0 * 2f64.ln() < 210.0);
    assert!(4.0 / (3.0 * std::f64::consts::PI.powi(4)) < 1.0 && 0.7 * (1.0 / x).log2() < 133.0);
    assert!(1013.0 / 5000.0 < 2.0 / (std::f64::consts::PI * std::f64::consts::PI));
    assert!(8.0 * beta * 2.21 < 28.03 && 2.0 * 28.03 < 57.0);
    assert!((8f64.sqrt() / (2.0 * std::f64::consts::PI)) * (beta * 0.2366 * 64.0).sqrt() < 2.21);
    assert!(1.016 * x / (beta * beta) < 0.2366 && (beta - 1.0 - beta / 4.0) > 0.188);
    assert!(8.0 * beta * beta < 20.1 && 1.0 / (1.0 - (-1.0f64 / 20.1).exp()) < 21.0);
    json!({
        "rho_0": {"columns": ["q", "j_0(q)", "rho_0(q)"], "rows": table},
        "rho_0_nondecreasing_for_q_up_to": 2 * r_bound + 2,
        "floating_point": {
            "inequalities_checked_for_R_up_to": r_bound,
            "largest_value_of_(1+rho_0(2R+2))/((R+1)log(6R+9))": format!("{worst:.4}"),
            "constant_of_Yu_for_two_rationals_at_the_prime_2": format!("{yu:.4e}"),
            "that_constant_times_log3_log2": format!("{:.4e}", yu * 3f64.ln() * 2f64.ln()),
            "c_1(0)": format!("{c1_0:.0}"),
            "1-lambda_0": format!("{one_minus_lambda0:.4e}")}})
}

// ---------------------------------------------------------------------------
// Lemma 5 at every state of a class
// ---------------------------------------------------------------------------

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

fn check_law(t: usize, r0: usize, len3: &[usize]) -> Value {
    let big_k = kmin_of(len3, t) + r0;
    let q = len3[big_k] - t; // ceil(eta)
    let n = completions(t, big_k, len3);
    assert!(!n[0][0].is_zero());
    let bound = BigUint::from(rho0(q));
    // 3 (3 (1 + q))^q
    let c = BigUint::from(3u32) * BigUint::from(3 * (1 + q)).pow(q as u32);
    let pow3: Vec<BigUint> = {
        let mut v = vec![BigUint::one()];
        for i in 1..=big_k + 1 {
            let next = &v[i - 1] * 3u32;
            v.push(next);
        }
        v
    };
    let (mut states, mut tails, mut worst) = (0u64, 0u64, 0u64);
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
            let z = len - a;
            states += 1;
            assert!(z >= 1 && 3 * z > len, "z > n / 3");
            assert!(3 * a < 2 * (len - 1), "a / n' < 2 / 3");
            assert!(is_state(len3, s + 1, k));
            let den = &n[s + 1][k];
            assert!(!den.is_zero(), "N(s+1, k) > 0");
            // (3.1): N(s+1, k+1) is the sum of N(s+1+j, k+j) over 1 <= j <= a.
            let mut sum = BigUint::zero();
            for j in 1..=a {
                let term = &n[s + 1 + j][k + j];
                sum += term;
                if j < a {
                    // (3.2): N(s+1+j, k+j) 3^j <= 3 (1 + j + q) (3(1+q))^q 2^j N(s+1, k)
                    let lhs = term * &pow3[j];
                    let rhs = (&c * BigUint::from(1 + j + q) * den) << j;
                    assert!(lhs <= rhs, "(3.2)");
                    tails += 1;
                }
            }
            assert_eq!(sum, n[s + 1][k + 1], "(3.1)");
            assert!(n[s + 1][k + 1] <= &bound * den, "Lemma 5: rho <= rho_0(q)");
            worst = worst.max(ppm(&n[s + 1][k + 1], den));
        }
    }
    json!([t, r0, q, j0(q), rho0(q), states, tails, worst])
}

// ---------------------------------------------------------------------------
// Lemma 6 on a range
// ---------------------------------------------------------------------------

fn check_bulk(t: usize, r0: usize, big_r: usize, n0: usize, len3: &[usize]) -> Value {
    assert!(n0 >= 50 * (big_r + 3) && t >= 2 * n0 && r0 <= big_r, "the hypotheses of Lemma 6");
    let big_k = kmin_of(len3, t) + r0;
    let lo = (t + 1) / 2;
    let hi = t - n0;
    // Survivor counts by class, forward; rows lo..=hi are kept.
    let mut kept: Vec<Vec<BigUint>> = Vec::with_capacity(hi - lo + 1);
    let mut row: Vec<BigUint> = vec![BigUint::zero(); big_k + 2];
    row[0] = BigUint::one();
    for s in 1..=t {
        let mut next = vec![BigUint::zero(); big_k + 2];
        for k in 1..=big_k.min(s) {
            if len3[k] > s {
                let mut x = row[k - 1].clone();
                x += &row[k];
                next[k] = x;
            }
        }
        row = next;
        if s >= lo && s <= hi {
            kept.push(row.clone());
        }
    }
    let total = row[big_k].clone();
    assert!(!total.is_zero());
    let binom_t = binom(t, big_k);
    assert!(&total * BigUint::from(t) >= binom_t, "#G_(t,K) >= C(t,K) / t");
    let binom_t_sq = &binom_t * &binom_t;
    let total_sq = &total * &total;
    // The per-state constant of (4.2), with the constants of the lemma: 28.03 (2.71R + 12.3)(2R + 7) 25^(R+1),
    // as a rational with denominator 10^4.
    let state_num = BigUint::from(2803u32) * BigUint::from(271 * big_r + 1230) * BigUint::from(2 * big_r + 7) * BigUint::from(25u32).pow(big_r as u32 + 1);
    let state_num_sq = &state_num * &state_num;
    let ten8 = BigUint::from(100_000_000u64);
    // Completions, backward, rolling; checks at rows lo..=hi.
    let mut next_row: Vec<BigUint> = vec![BigUint::zero(); big_k + 2];
    next_row[big_k] = BigUint::one();
    let (mut low_states, mut worst_binom, mut worst_mu) = (0u64, 0u64, BigUint::zero());
    let mut low_sum = BigUint::zero();
    let mut high_sum = BigUint::zero();
    for s in (lo..t).rev() {
        let mut cur = vec![BigUint::zero(); big_k + 2];
        for k in 0..=big_k {
            if !is_state(len3, s, k) {
                continue;
            }
            let mut x = next_row[k + 1].clone();
            if is_state(len3, s + 1, k) {
                x += &next_row[k];
            }
            cur[k] = x;
        }
        if s <= hi {
            let n = t - s;
            let g_row = &kept[s - lo];
            let mut high_here = BigUint::zero();
            for k in 1..=big_k.min(s) {
                if g_row[k].is_zero() || cur[k].is_zero() {
                    continue;
                }
                let a = big_k - k;
                if a > n {
                    continue;
                }
                let z = n - a;
                let weight = &g_row[k] * &cur[k];
                // low: theta < 5, that is a log2 3 > n - 5
                let low = a >= 1 && len3[a] > n - 5;
                // high: H > n/2 - 2, that is 2 k log2 3 > 2s + n - 4
                let high = len3[2 * k] > 2 * s + n - 4;
                if low {
                    low_states += 1;
                    assert!(2 * a > n && 4 * z > n && 4 * (s - k) > s && len3[2 * k] > t, "the size conditions for low states");
                    let cc = binom(s, k) * binom(n, a);
                    let cc_sq = &cc * &cc;
                    // (4.1), first inequality, squared: (C(s,k) C(n,a) / C(t,K))^2 <= (2 / pi^2) s n K (t-K) / (t k (s-k) a z),
                    // with the smaller constant 1013/5000 < 2 / pi^2 in place of 2 / pi^2.
                    let left = &cc_sq * BigUint::from(t) * BigUint::from(k) * BigUint::from(s - k) * BigUint::from(a) * BigUint::from(z) * BigUint::from(5000u32);
                    let right = &binom_t_sq * BigUint::from(s) * BigUint::from(n) * BigUint::from(big_k) * BigUint::from(t - big_k) * BigUint::from(1013u32);
                    assert!(left <= right, "(4.1), first inequality");
                    // (4.1), outer inequality, squared: n (C(s,k) C(n,a))^2 <= 2.21^2 C(t,K)^2
                    let lhs = &cc_sq * BigUint::from(n);
                    assert!(&lhs * BigUint::from(10_000u32) <= BigUint::from(221u32 * 221) * &binom_t_sq, "(4.1)");
                    worst_binom = worst_binom.max(ppm(&lhs, &binom_t_sq));
                    // (4.2) squared: mu^2 n^3 <= (state_num / 10^4)^2
                    let mu_sq_n3 = &weight * &weight * BigUint::from(n).pow(3);
                    assert!(&mu_sq_n3 * &ten8 <= &state_num_sq * &total_sq, "(4.2)");
                    let v = &mu_sq_n3 / &total_sq;
                    if v > worst_mu {
                        worst_mu = v;
                    }
                    low_sum += &weight;
                }
                if high {
                    high_here += &weight;
                }
            }
            // High states at this s: their probability is at most t 2^(-ceil(n/13)) <= t e^(-n/20.1).
            assert!((&high_here << n.div_ceil(13)) <= &total * BigUint::from(t), "high states");
            high_sum += high_here;
        }
        next_row = cur;
    }
    // The exact probability of leaving the bulk at some s in [lo, hi].
    let in_bulk = |s: usize, k: usize| {
        let n = t - s;
        let a = big_k - k;
        if a == 0 || a > n {
            return false;
        }
        let low = len3[a] > n - 5;
        let high = len3[2 * k] > 2 * s + n - 4;
        !low && !high
    };
    let mut g_next: Vec<BigUint> = vec![BigUint::zero(); big_k + 2];
    g_next[big_k] = BigUint::one();
    for s in (0..t).rev() {
        let mut cur = vec![BigUint::zero(); big_k + 2];
        for k in 0..=big_k {
            if !is_state(len3, s, k) || (s >= lo && s <= hi && !in_bulk(s, k)) {
                continue;
            }
            let mut x = g_next[k + 1].clone();
            if is_state(len3, s + 1, k) {
                x += &g_next[k];
            }
            cur[k] = x;
        }
        g_next = cur;
    }
    let leave = ppm(&(&total - &g_next[0]), &total);
    let high_bits: Value = if high_sum.is_zero() { Value::Null } else { json!(total.bits() - high_sum.bits() - 1) };
    json!([t, r0, big_r, n0, low_states, worst_binom, worst_mu.to_u64().unwrap(), ppm(&low_sum, &total), high_bits, leave])
}

// ---------------------------------------------------------------------------
// Lemma 8: the survivor counts against 2^(gamma s) / s^(3/2)
// ---------------------------------------------------------------------------

/// log2 of a positive integer, to double precision.
fn log2_big(x: &BigUint) -> f64 {
    let bits = x.bits();
    if bits <= 64 {
        return (x.to_u64().unwrap() as f64).log2();
    }
    let top = (x >> (bits - 64)).to_u64().unwrap();
    (bits - 64) as f64 + (top as f64).log2()
}

fn check_counts(s_max: usize, len3: &[usize]) -> Value {
    // #G_s for s <= s_max, by classes.
    let mut totals: Vec<BigUint> = Vec::with_capacity(s_max + 1);
    let mut row: Vec<BigUint> = vec![BigUint::one()];
    totals.push(BigUint::one());
    for s in 1..=s_max {
        let mut next = vec![BigUint::zero(); s + 1];
        for k in 1..=s {
            if len3[k] > s {
                let mut x = row[k - 1].clone();
                if k < row.len() {
                    x += &row[k];
                }
                next[k] = x;
            }
        }
        row = next;
        totals.push(row.iter().sum());
    }
    assert_eq!(totals[3], BigUint::from(2u32));
    // values confirmed by enumerating all words of these lengths
    assert_eq!(totals[16], BigUint::from(2114u32));
    assert_eq!(totals[18], BigUint::from(7495u32));
    assert_eq!(totals[20], BigUint::from(27328u32));
    let beta = 3f64.log2();
    let gamma = -(1.0 / beta) * (1.0 / beta).log2() - (1.0 - 1.0 / beta) * (1.0 - 1.0 / beta).log2();
    // Exact, in bit lengths: #G_(t+L) <= 190 * 2^(gamma L) * #G_t follows from
    // bits(#G_(t+L)) <= bits(#G_t) + 6 + floor(9499 L / 10000), since 2^6 < 190 / 2 and 0.9499 < gamma.
    assert!(gamma > 0.9499 && 190.0f64.log2() > 7.0);
    let (mut pairs, mut worst_bits) = (0u64, i64::MIN);
    for t in 500..=s_max {
        for l in 0..=s_max - t {
            let slack = totals[t].bits() as i64 + 6 + (9499 * l / 10_000) as i64 - totals[t + l].bits() as i64;
            assert!(slack >= 0, "Lemma 8, in bit lengths");
            worst_bits = worst_bits.max(-slack);
            pairs += 1;
        }
    }
    // Floating point: the constants of Lemma 8 and the observed range of #G_s s^(3/2) / 2^(gamma s).
    let x0 = 1.0 / beta;
    assert!((beta - 1.0).log2() > -0.7736 && (beta - 1.0).log2() < -0.7735);
    assert!(x0 * (1.0 - x0) <= 0.23286 && (x0 + 0.002) * (1.0 - x0 - 0.002) >= 0.2323);
    assert!(1.0 / (0.2323 * 2f64.ln()) <= 6.22 && 0.7736 + 3.11 / 500.0 <= 0.78);
    assert!(2f64.powf(-0.78) / (8.0f64 * 0.23286).sqrt() > 0.4266);
    assert!(1.0 / (2.0 * std::f64::consts::PI * 0.2323).sqrt() < 0.8278);
    assert!(97.0 * 0.8278 < 80.3 && 80.3 / 0.4266 < 190.0);
    assert!((1.0 - gamma) / 10.0 > 1.0 / 200.0 && 2f64.powf(1.0 - gamma) < 1.04 && 760.0 * 1.04 < 800.0);
    assert!((1.0 - gamma) / 10.0 < 1.0 / 199.0 && 0.4266 / 80.3 > 0.005 && 760f64.log2() / (1.0 - gamma) > 191.0 && 760f64.log2() / (1.0 - gamma) < 192.0);
    let (mut lo, mut hi) = (f64::INFINITY, 0f64);
    for (s, total) in totals.iter().enumerate().skip(500) {
        let c = (log2_big(total) + 1.5 * (s as f64).log2() - gamma * s as f64).exp2();
        assert!(c > 0.4266 && c < 80.3, "Lemma 8, in floating point");
        lo = lo.min(c);
        hi = hi.max(c);
    }
    json!({"lengths_up_to": s_max, "pairs_(t,L)_checked_in_bit_lengths": pairs,
        "least_slack_in_bits": -worst_bits,
        "floating_point": {"least_value_of_#G_s_s^(3/2)/2^(gamma_s)_for_s_from_500": format!("{lo:.4}"),
            "largest_value": format!("{hi:.4}")}})
}

// ---------------------------------------------------------------------------
// Runs of h 3^(-n): data for Lemma 4 (floating point)
// ---------------------------------------------------------------------------

fn check_runs(h: u64, n_max: usize, m: usize) -> Value {
    let modulus = BigUint::one() << m;
    let inv3 = BigUint::from(3u32).modpow(&((BigUint::one() << (m - 2)) - 1u32), &modulus);
    assert!((&inv3 * 3u32) % &modulus == BigUint::one());
    let log2h = (h as f64).log2();
    let mut y = BigUint::from(h);
    let (mut runs, mut best, mut arg) = (0u64, 0f64, (0usize, 0usize, 0usize));
    let (mut best_large, mut arg_large) = (0f64, (0usize, 0usize, 0usize));
    for n in 1..=n_max {
        y = (&y * &inv3) % &modulus;
        if n < 3 {
            continue;
        }
        let ln_n = (n as f64).ln();
        let mut i = 0usize;
        while i + 1 < m {
            let c = y.bit(i as u64);
            let mut j = i;
            while j + 1 < m && y.bit(j as u64 + 1) == c {
                j += 1;
            }
            if j + 2 <= m {
                // the run [i, j], whose top lies inside the window
                runs += 1;
                let ratio = (j + 1) as f64 / ((i as f64).max(log2h).max(1.0) * ln_n);
                if ratio > best {
                    best = ratio;
                    arg = (n, i, j);
                }
                if n >= 64 && ratio > best_large {
                    best_large = ratio;
                    arg_large = (n, i, j);
                }
            }
            i = j + 1;
        }
    }
    json!([h, runs, format!("{best:.4}"), arg.0, arg.1, arg.2, format!("{best_large:.4}"), arg_large.0, arg_large.1, arg_large.2])
}

// ---------------------------------------------------------------------------
// The sizes in Theorems 1 and 2 (floating point, in terms of tau = log t)
// ---------------------------------------------------------------------------

const C1: f64 = 1.17e11;

fn j_of_tau(tau: f64) -> f64 {
    ((tau / 2.0 - 7f64.ln()) / (C1.ln() + tau.ln())).floor()
}

fn r_of_j(j: f64) -> Option<u64> {
    let ok = |r: u64| 1e4 * ((r + 1) as f64).powi(3) * ((6 * r + 9) as f64).ln().powi(2) <= j;
    if !ok(0) {
        return None;
    }
    let mut r = 0;
    while ok(r + 1) {
        r += 1;
    }
    Some(r)
}

/// log10 of epsilon_t = 40 (R + 1) (log2(3) - 1)^(R + 1).
fn log10_epsilon(r: u64) -> f64 {
    (40.0 * (r + 1) as f64).log10() + (r + 1) as f64 * (3f64.log2() - 1.0).log10()
}

fn least_tau(pred: impl Fn(f64) -> bool) -> f64 {
    let (mut lo, mut hi) = (1e3f64, 1e30f64);
    assert!(!pred(lo) && pred(hi));
    for _ in 0..200 {
        let mid = (lo * hi).sqrt();
        if pred(mid) { hi = mid } else { lo = mid }
    }
    hi
}

/// Three significant digits, as text.
fn three_digits(x: f64) -> String {
    format!("{x:.2e}")
}

fn illustration() -> Value {
    let one_minus_lambda0 = (1.0 - 0.5f64.sqrt()) / (2.0 * 3f64.log2()) / (115.0 * 115.0);
    let rows: Vec<Value> = [1e7f64, 1e8, 1e9, 1e10, 1e11, 1e12, 1e15, 1e20]
        .iter()
        .map(|&tau| {
            let j = j_of_tau(tau);
            let r = r_of_j(j);
            let eps = r.map(|r| format!("{:.2}", log10_epsilon(r)));
            let last = format!("{:.2}", j * (-one_minus_lambda0).ln_1p() / 10f64.ln());
            json!([format!("{tau:e}"), format!("{j:.0}"), r, eps, last])
        })
        .collect();
    let t_defined = least_tau(|tau| j_of_tau(tau) >= 48278.0);
    let t_half = least_tau(|tau| (j_of_tau(tau) * (-one_minus_lambda0).ln_1p()).exp() <= 0.5);
    let t_below_one = least_tau(|tau| r_of_j(j_of_tau(tau)).is_some_and(|r| log10_epsilon(r) < 0.0));
    let t_corollary = least_tau(|tau| r_of_j(j_of_tau(tau)).is_some_and(|r| log10_epsilon(r) <= -10.0 * 2f64.log10()));
    // Corollary 4 is below the sieve count when 760 * 2^(-(1 - gamma) L_t) < 1, L_t = floor(log2(1/epsilon_t) / 10).
    let beta = 3f64.log2();
    let gamma = -(1.0 / beta) * (1.0 / beta).log2() - (1.0 - 1.0 / beta) * (1.0 - 1.0 / beta).log2();
    let t_sieve = least_tau(|tau| {
        r_of_j(j_of_tau(tau)).is_some_and(|r| {
            let l_t = (-log10_epsilon(r) * 10f64.log2() / 10.0).floor();
            l_t >= 1.0 && 760f64.log2() - (1.0 - gamma) * l_t < 0.0
        })
    });
    json!({
        "note": "floating point; tau = log t, and log(t + 2) is replaced by tau",
        "columns": ["tau", "J_t", "R_t", "log10 of epsilon_t of Theorem 2", "log10 of lambda_0^(J_t), an upper bound for the last term of Theorem 1 for R = 0 and n_0 = ceil(sqrt t), where J >= J_t"],
        "rows": rows,
        "least_tau_with_J_t_at_least_48278": three_digits(t_defined),
        "least_tau_with_lambda_0^(J_t)_at_most_one_half": three_digits(t_half),
        "least_tau_with_epsilon_t_below_one": three_digits(t_below_one),
        "least_tau_with_epsilon_t_at_most_2^(-10)": three_digits(t_corollary),
        "least_tau_with_the_bound_of_Corollary_4_below_the_sieve_count": three_digits(t_sieve)})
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
    assert_eq!(binom(10, 3), BigUint::from(120u32));
    assert_eq!(binom(7, 0), BigUint::one());
    let constants = check_constants(if quick { QUICK_R_BOUND } else { R_BOUND });
    let law_jobs: &[(usize, usize)] = if quick { &QUICK_LAW } else { &LAW };
    let law = parallel_indexed(law_jobs.len(), |i| check_law(law_jobs[i].0, law_jobs[i].1, &len3));
    let bulk_jobs: &[(usize, usize, usize, usize)] = if quick { &QUICK_BULK } else { &BULK };
    let bulk = parallel_indexed(bulk_jobs.len(), |i| check_bulk(bulk_jobs[i].0, bulk_jobs[i].1, bulk_jobs[i].2, bulk_jobs[i].3, &len3));
    let (grid_h, grid_n, grid_m): (&[u64], usize, usize) = if quick { (&QUICK_GRID_H, QUICK_GRID_N, QUICK_GRID_M) } else { (&GRID_H, GRID_N, GRID_M) };
    let runs = parallel_indexed(grid_h.len(), |i| check_runs(grid_h[i], grid_n, grid_m));
    let counts = check_counts(if quick { QUICK_COUNT_MAX } else { COUNT_MAX }, &len3);
    let checks = json!({
        "constants": constants,
        "lemma_8": counts,
        "lemma_5": {"columns": ["t", "r0", "q", "j_0(q)", "rho_0(q)", "states_with_height_at_least_eta_plus_2", "tail_inequalities_(3.2)_checked", "largest_rho_in_millionths"], "rows": law},
        "lemma_6": {"columns": ["t", "r0", "R", "n_0", "low_states", "largest_n_(C(s,k)C(n,a)/C(t,K))^2_in_millionths", "largest_n^3_mu^2_at_a_low_state_rounded_down", "union_bound_over_low_states_in_millionths", "union_bound_over_high_states_at_most_2^(-x)", "probability_of_leaving_the_bulk_in_millionths"], "rows": bulk},
        "runs_floating_point": {"columns": ["h", "runs", "largest_(b+1)/(max(a,log2 h,1) log n)", "at_n", "a", "b", "the_same_over_columns_n_at_least_64", "at_n", "a", "b"], "columns_n_from_3_up_to": grid_n, "digits": grid_m, "rows": runs},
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
    let summary = json!({"lemma_5": checks["lemma_5"]["rows"], "lemma_6": checks["lemma_6"]["rows"]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": summary,
        "certified_finite_claims": [
            "The values of j_0(q) and rho_0(q) in the table, and that rho_0 is nondecreasing on the listed range",
            "Lemma 5 at every state of height at least eta + 2 of the listed classes: z > n/3, a/n' < 2/3, the identity (3.1), inequality (3.2) for every 1 <= j <= a - 1, and rho <= rho_0(q)",
            "Lemma 8 in the form bits(#G_(t+L)) <= bits(#G_t) + 6 + floor(0.9499 L), which implies #G_(t+L) <= 190 * 2^(gamma L) * #G_t, for all 500 <= t <= t + L <= the listed length",
            "Lemma 6 on the listed ranges: #G_(t,K) >= C(t,K)/t; at every low state the size conditions, both inequalities of (4.1) (the first with 1013/5000 in place of 2/pi^2) and inequality (4.2) with the constants of the lemma; at every s the high states have probability at most t 2^(-ceil(n/13)); and the exact probability of leaving the bulk"],
        "floating_point_checks": [
            "The inequalities between constants used in the proofs of Lemma 4, Lemma 6, Theorem 2 and Corollary 3, for R up to the listed bound",
            "The numerical constants in the proofs of Lemma 8 and Corollary 4, and the range of #G_s s^(3/2) / 2^(gamma s) for 500 <= s <= the listed length",
            "The largest value of (b+1)/(max(a, log2 h, 1) log n) over the runs of the digit grid",
            "The illustration of sizes"],
        "written_claims": ["Theorems 1 and 2, Corollaries 3 and 4 and Lemmas 4 to 8 of the note in general"],
        "external_dependencies": ["K. Yu's theorem on linear forms in p-adic logarithms, as quoted in the note from Gherga and Siksek", "Robbins' bounds for binomial coefficients", "Hoeffding's inequality for sampling without replacement", "docs/SURVIVOR-DECAY-EVERY-LENGTH.md, docs/DIGIT-RUN-LINEAGES.md, docs/SURVIVOR-BALLOT-BOUNDS.md, docs/SURVIVOR-COUNT-MOST-LENGTHS.md, docs/SURVIVOR-BINARY-CONTINUATION.md"],
        "not_kernel_formalized": ["All of the above, with one exception that this program does not check: an integer form of Lemma 5 is the theorem zero_law of lean/SurvivorBallotBounds.lean, which is checked by the verifier of the ballot note"],
        "not_checked_by_this_computation": ["Lemma 4 (it is an application of Yu's theorem)", "Lemma 7 and Theorems 1 and 2 at any length: their first nontrivial lengths are far beyond computation"],
        "not_proved": ["Any power saving", "Any statement at a depth proportional to t", "Any statement about individual Collatz trajectories, cycles or divergence"],
        "commands": ["cargo run --release --locked --bin verify-survivor-decay-effective"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
