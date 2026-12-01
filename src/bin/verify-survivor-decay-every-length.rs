//! Exact finite support for docs/SURVIVOR-DECAY-EVERY-LENGTH.md.
//!
//! Rust only; there is no Python counterpart. Integer arithmetic only (the
//! one fixed-point computation rounds upwards), and the JSON output
//! contains integers and strings only.
//!
//! Checks:
//! - Theorem 5 for the survivor walk read backwards (up-step 1, down-step
//!   log2(3) - 1): both bounds for every class with A + B <= REV_MAX, and
//!   the statements about good rotations for every word of small length;
//! - Lemma 6 (completions) at every state of the listed classes, Lemma 7
//!   part 1 at every state and part 2 at every state of height at least
//!   eta + 2; the least probabilities of a zero and of a one;
//! - Lemma 8: the exact probability that the walk leaves the bulk somewhere
//!   in the middle range;
//! - Proposition 3 and Lemmas 4, 10, 11 along the scan of every survivor of
//!   small length: the number of words per profile, the congruence for X_w
//!   under swaps, the gain criterion, the transitions between deep, near
//!   and bottom positions;
//! - Lemma 9 on a grid of digits of h 3^(-n);
//! - an upper bound for |F_(t,k)(h;L)| / #G_(t,k) from Proposition 3 with
//!   the rule of Section 4, by fixed-point arithmetic rounded upwards.
//!
//! The full run also checks lean/SurvivorLocalLaw.lean, the kernel proof of
//! part 1 of Lemma 7 for all states, with the shared check of
//! src/lean_kernel.rs (which accepts only the version of the file whose
//! digest is recorded here, and is not a defence against an arbitrary
//! hostile Lean file; see the module), and has the Lean kernel evaluate
//! the completion counts of two small classes against the values computed
//! here. `--checks-only` and `--quick` do not run Lean.
//! No Collatz proof.

use collatz_search::lean_kernel::Root;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-decay-every-length.rs";
const DOC: &str = "docs/SURVIVOR-DECAY-EVERY-LENGTH.md";
const OUT: &str = "results/survivor-decay-every-length";
/// The Lean file with the kernel proof of part 1 of Lemma 7; the shared program that checks
/// it; the SHA-256 digest of the one version of the file that this program accepts; and its
/// root theorems with the statements that Lean must report for them and the digests of the
/// statements printed with `pp.all`. A changed Lean file must be read again before these
/// constants are updated.
const LEAN: &str = "lean/SurvivorLocalLaw.lean";
const LEAN_CHECK: &str = "src/lean_kernel.rs";
/// The challenge file of the Lean file and the digest of the one version of it that this
/// program accepts; the proof file is compared with it as kernel terms.
const CHALLENGE: &str = "lean/challenge/SurvivorLocalLaw.lean";
const CHALLENGE_SHA256: &str = "c09af1484ef5cb9c460f748d7666b42f1e3b64154d8b24a8f7c3d4e7d93b6def";
const LEAN_SHA256: &str = "4d358897c0aa03212afe27436b20bbaeb7bee9b3080e61956b68b1f6506ed485";
const LEAN_ROOTS: [Root; 7] = [
    Root {
        name: "comp_iff",
        statement: "∀ (c : List Bool) (s k : Nat), SurvivorLocalLaw.Comp s k c ↔ ∀ (i : Nat), i < c.length → 2 ^ (s + i + 1) < 3 ^ (k + SurvivorLocalLaw.lones (List.take (i + 1) c))",
        explicit_sha256: "41dea9b149c8ee9eacac44202b164752ced6840610604195b50efc6f531c1dfb",
    },
    Root {
        name: "N_base",
        statement: "∀ (s k : Nat), SurvivorLocalLaw.N s k 0 0 = 1",
        explicit_sha256: "18505d36fecfc4c24240824b8f5ba7e096f25c50d885c7bfdc87ef8db5ee29e6",
    },
    Root {
        name: "N_succ_zero",
        statement: "∀ (s k n : Nat), SurvivorLocalLaw.N s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then SurvivorLocalLaw.N (s + 1) k n 0 else 0",
        explicit_sha256: "0f4ee5f268a879720995fd7ac39264248fd3b0be28bc4d95112a82a42f0c3a69",
    },
    Root {
        name: "N_succ_succ",
        statement: "∀ (s k n a : Nat), SurvivorLocalLaw.N s k (n + 1) (a + 1) = (if 2 ^ (s + 1) < 3 ^ (k + 1) then SurvivorLocalLaw.N (s + 1) (k + 1) n a else 0) + if 2 ^ (s + 1) < 3 ^ k then SurvivorLocalLaw.N (s + 1) k n (a + 1) else 0",
        explicit_sha256: "5bcf393f870847b80676c5015635c968153060225e0522d399829c0a249276a5",
    },
    Root {
        name: "ratio_adjacent",
        statement: "∀ (n a' z s k : Nat), a' + 1 + z = n → (a' + 1) * SurvivorLocalLaw.N s k n (a' + 1) ≤ (z + 1) * SurvivorLocalLaw.N s (k + 1) n a'",
        explicit_sha256: "b6e827f490a689d286ccbaa7258272b2fc65f05a7598f2cf1ade011b0c4da8aa",
    },
    Root {
        name: "N_begin_one",
        statement: "∀ (s k n a : Nat), List.countP (fun c => decide (SurvivorLocalLaw.Comp s k c ∧ c.head? = some true)) (SurvivorLocalLaw.wordsK (n + 1) (a + 1)) = if 2 ^ (s + 1) < 3 ^ (k + 1) then SurvivorLocalLaw.N (s + 1) (k + 1) n a else 0",
        explicit_sha256: "1449490203041e23efac3d146af6877dcc4a8e8df601fc1e27bd9150a8e6661e",
    },
    Root {
        name: "one_probability",
        statement: "∀ (s k a' z : Nat), (a' + 1) * SurvivorLocalLaw.N s k (a' + 1 + z) (a' + 1) ≤ (a' + 1 + z) * if 2 ^ (s + 1) < 3 ^ (k + 1) then SurvivorLocalLaw.N (s + 1) (k + 1) (a' + z) a' else 0",
        explicit_sha256: "5d1a95453004485ff53a49d52928878c24b3111a6a8af83183da74405b7a7469",
    },
];
/// The completion counts of these classes (t, K) are evaluated by the Lean kernel at every
/// state and compared with the values computed here.
const LEAN_SPOT_CLASSES: [(usize, usize); 2] = [(8, 6), (9, 7)];

/// Classes (A ups, B downs) of the reversed walk are checked for A + B <= REV_MAX.
const REV_MAX: usize = 600;
const QUICK_REV_MAX: usize = 120;
/// Words of the reversed walk are checked exhaustively up to this length.
const REV_WORDS: usize = 20;
const QUICK_REV_WORDS: usize = 12;
/// Lengths t and class offsets r0 (K = kmin(t) + r0) for Lemmas 6, 7 and 8.
const WALK_T: [usize; 4] = [60, 120, 200, 300];
const QUICK_WALK_T: [usize; 1] = [60];
const WALK_R: usize = 3;
/// Scans of every survivor: lengths, frequencies h and depths L.
const SCAN_T: [usize; 3] = [14, 18, 22];
const QUICK_SCAN_T: [usize; 1] = [12];
const SCAN_H: [u64; 4] = [1, 3, 5, 7];
const SCAN_L: [usize; 2] = [1, 2];
/// Digit grid for Lemma 9.
const GRID_H: [u64; 16] = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31];
const GRID_N: usize = 512;
const GRID_M: usize = 1024;
const QUICK_GRID_H: [u64; 2] = [1, 5];
const QUICK_GRID_N: usize = 64;
const QUICK_GRID_M: usize = 160;
/// The certified pairing bound: lengths, frequencies; L = 1 and k = kmin(t).
const BOUND_T: [usize; 5] = [50, 100, 200, 400, 800];
const QUICK_BOUND_T: [usize; 2] = [50, 100];
const BOUND_H: [u64; 3] = [1, 3, 5];
/// Fixed-point precision in bits, and a rational above 2^(-1/2): 46341 / 65536.
const PREC: usize = 320;
const GAIN_NUM: u32 = 46341;
const GAIN_SHIFT: usize = 16;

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

/// Pascal's triangle up to row n_max.
fn binomials(n_max: usize) -> Vec<Vec<BigUint>> {
    let mut rows: Vec<Vec<BigUint>> = Vec::with_capacity(n_max + 1);
    rows.push(vec![BigUint::one()]);
    for n in 1..=n_max {
        let prev = &rows[n - 1];
        let mut cur = Vec::with_capacity(n + 1);
        for j in 0..=n {
            let mut x = if j < n { prev[j].clone() } else { BigUint::zero() };
            if j >= 1 {
                x += &prev[j - 1];
            }
            cur.push(x);
        }
        rows.push(cur);
    }
    rows
}

fn ppm(num: &BigUint, den: &BigUint) -> u64 {
    (num * BigUint::from(1_000_000u32) / den).iter_u64_digits().next().unwrap_or(0)
}

// ---------------------------------------------------------------------------
// Theorem 5 for the reversed walk: U raises the height by 1, D lowers it by log2(3) - 1
// ---------------------------------------------------------------------------

/// A prefix with a' letters U and b' letters D has positive height iff 2^(a'+b') > 3^(b').
fn rev_positive(len3: &[usize], a: usize, b: usize) -> bool {
    if b == 0 { a >= 1 } else { a + b >= len3[b] }
}

/// m = ceil(A - B (log2(3) - 1)) for B >= 1, which is A + B + 1 - len3[B].
fn rev_m(len3: &[usize], a: usize, b: usize) -> i64 {
    a as i64 + b as i64 + 1 - len3[b] as i64
}

fn check_reversed_classes(n_max: usize, len3: &[usize], binom: &[Vec<BigUint>]) -> Value {
    // w[a][b]: number of words with a letters U and b letters D, all nonempty prefixes positive.
    let mut w: Vec<Vec<BigUint>> = vec![vec![BigUint::zero(); n_max + 1]; n_max + 1];
    let mut classes = 0u64;
    let (mut eq_low, mut eq_up) = (0u64, 0u64);
    for n in 1..=n_max {
        for b in 0..=n {
            let a = n - b;
            if !rev_positive(len3, a, b) {
                continue;
            }
            let mut x = BigUint::zero();
            if n == 1 {
                x = BigUint::one(); // the single letter U
            } else {
                if a >= 1 && rev_positive(len3, a - 1, b) {
                    x += &w[a - 1][b];
                }
                if b >= 1 && rev_positive(len3, a, b - 1) {
                    x += &w[a][b - 1];
                }
            }
            if b >= 1 && a >= 1 {
                let m = rev_m(len3, a, b);
                assert!(m >= 1);
                let m = BigUint::from(m as u64);
                let c = &binom[n][a];
                assert!(&m * c <= BigUint::from(n) * &x, "Theorem 5, lower bound, reversed walk");
                assert!(BigUint::from(a + 1) * &x <= &m * c, "Theorem 5, upper bound, reversed walk");
                classes += 1;
                if &m * c == BigUint::from(n) * &x {
                    eq_low += 1;
                }
                if BigUint::from(a + 1) * &x == &m * c {
                    eq_up += 1;
                }
            }
            w[a][b] = x;
        }
    }
    json!({"classes_with_A_plus_B_up_to": n_max, "classes_checked": classes,
        "equalities_lower": eq_low, "equalities_upper": eq_up})
}

/// Good rotations of every word of length n of the reversed walk with positive total height.
fn check_reversed_words(n: usize, len3: &[usize]) -> Value {
    let mut words = 0u64;
    for bits in 0u32..(1u32 << n) {
        let b = bits.count_ones() as usize; // ones of `bits` are the letters D
        let a = n - b;
        if b == 0 || a == 0 || !rev_positive(len3, a, b) {
            continue;
        }
        words += 1;
        let letter_d = |i: usize| (bits >> (i % n)) & 1 == 1;
        let m = rev_m(len3, a, b) as usize;
        let (mut good, mut good_u) = (0usize, 0usize);
        for g in 0..n {
            let (mut ua, mut db) = (0usize, 0usize);
            let mut ok = true;
            for i in 0..n {
                if letter_d(g + i) { db += 1 } else { ua += 1 }
                if !rev_positive(len3, ua, db) {
                    ok = false;
                    break;
                }
            }
            if ok {
                good += 1;
                if !letter_d(g + n - 1) {
                    good_u += 1;
                }
            }
        }
        assert!(good >= m, "at least m good rotations (reversed walk)");
        assert!(good_u <= m - 1, "at most m - 1 good rotations ending in U (reversed walk)");
    }
    json!([n, words])
}

// ---------------------------------------------------------------------------
// Lemmas 6, 7 and 8 for one class (t, K)
// ---------------------------------------------------------------------------

/// Completion counts N(s, k) for the class (t, big_k); entry [s][k], zero where not a state.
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

fn check_class(t: usize, r0: usize, len3: &[usize], binom: &[Vec<BigUint>]) -> Value {
    let big_k = kmin_of(len3, t) + r0;
    let q = len3[big_k] - t; // ceil(eta), eta = K log2 3 - t
    let n = completions(t, big_k, len3);
    let total = n[0][0].clone();
    assert!(!total.is_zero());
    // C(eta) of Lemma 7 with eta replaced by its ceiling q: 14 (4+q) (1+q) (3(1+q))^q.
    let c_bound = BigUint::from(14u32 * (4 + q as u32) * (1 + q as u32)) * BigUint::from(3 * (1 + q as u32)).pow(q as u32);
    let (mut states, mut lower_used, mut bulk_states, mut part2_states) = (0u64, 0u64, 0u64, 0u64);
    let mut min_zero_ppm = 1_000_000u64;
    let mut min_one_ppm = 1_000_000u64;
    let mut min_zero_all_ppm = 1_000_000u64;
    for s in 0..t {
        for k in 0..=big_k {
            if !is_state(len3, s, k) {
                continue;
            }
            let (len, a) = (t - s, big_k - k);
            if a == 0 || a > len {
                continue;
            }
            // Every state with 1 <= a <= len has a completion (ones first, then zeros).
            assert!(!n[s][k].is_zero(), "a state with 1 <= a <= len has a completion");
            let z = len - a;
            states += 1;
            // ceil(theta), theta = z - a (log2 3 - 1) = len - a log2 3.
            let ceil_theta = len as i64 + 1 - len3[a] as i64;
            // Lemma 6, upper bound: (z + q + 1) N <= (ceil(theta) + q) C(len + q, a).
            assert!(ceil_theta + q as i64 >= 1);
            assert!(BigUint::from(z + q + 1) * &n[s][k] <= BigUint::from((ceil_theta + q as i64) as u64) * &binom[len + q][a], "Lemma 6, upper bound");
            // Lemma 6, lower bound, if theta > 0.
            if ceil_theta >= 1 {
                assert!(BigUint::from(ceil_theta as u64) * &binom[len][a] <= BigUint::from(len) * &n[s][k], "Lemma 6, lower bound");
                lower_used += 1;
            }
            // Lemma 7, part 1: N(s+1, k+1) / N(s, k) >= a / len.
            assert!(BigUint::from(len) * &n[s + 1][k + 1] >= BigUint::from(a) * &n[s][k], "Lemma 7, part 1");
            // Lemma 7, part 2, at every state with H >= eta + 2, i.e. theta >= 2 (theta is irrational).
            let theta_ge_2 = ceil_theta >= 3;
            // H <= len / 2, i.e. 3^(2k) <= 2^(2s + len): the range in which the minima are recorded.
            let h_le_half = k == 0 || len3[2 * k] <= 2 * s + len;
            if theta_ge_2 {
                part2_states += 1;
                let zero = if is_state(len3, s + 1, k) { n[s + 1][k].clone() } else { BigUint::zero() };
                assert!(&n[s][k] <= &((&c_bound + 1u32) * &zero), "Lemma 7, part 2");
                min_zero_all_ppm = min_zero_all_ppm.min(ppm(&zero, &n[s][k]));
                if h_le_half {
                    bulk_states += 1;
                    min_zero_ppm = min_zero_ppm.min(ppm(&zero, &n[s][k]));
                    min_one_ppm = min_one_ppm.min(ppm(&n[s + 1][k + 1], &n[s][k]));
                }
            }
        }
    }
    // Lemma 8: the probability that some middle position t/3 <= p <= 2t/3 - 3 is not in the bulk
    // eta + 5 <= H_p <= (t - p)/2 - 2. Count the words that are in the bulk at all of them.
    let in_bulk = |p: usize, k: usize| {
        let len = t - p;
        let a = big_k - k;
        if a == 0 || a > len {
            return false;
        }
        // H - eta = len - a log2 3 >= 5  <=>  ceil(theta) >= 6
        let low_ok = len as i64 + 1 - len3[a] as i64 >= 6;
        // H <= len/2 - 2  <=>  2 k log2 3 <= 2p + len - 4  <=>  len3[2k] <= 2p + len - 4
        let high_ok = 2 * p + len >= 4 && (k == 0 || len3[2 * k] <= 2 * p + len - 4);
        low_ok && high_ok
    };
    let middle = |p: usize| 3 * p >= t && 3 * (p + 3) <= 2 * t;
    let mut g: Vec<Vec<BigUint>> = (0..=t).map(|_| vec![BigUint::zero(); big_k + 2]).collect();
    g[t][big_k] = BigUint::one();
    for s in (0..t).rev() {
        for k in 0..=big_k {
            if !is_state(len3, s, k) || (middle(s) && !in_bulk(s, k)) {
                continue;
            }
            let mut x = g[s + 1][k + 1].clone();
            if is_state(len3, s + 1, k) {
                x += &g[s + 1][k];
            }
            g[s][k] = x;
        }
    }
    let out_ppm = ppm(&(&total - &g[0][0]), &total);
    json!({"t": t, "K": big_k, "r0": r0, "q": q, "class_size": total.to_string(),
        "states_with_a_at_least_1": states, "states_with_the_lower_bound": lower_used,
        "states_of_lemma_7_part_2": part2_states,
        "least_probability_of_a_zero_at_those_states_ppm": min_zero_all_ppm,
        "states_with_height_between_eta_plus_2_and_half_the_remaining_length": bulk_states,
        "least_probability_of_a_zero_there_ppm": min_zero_ppm,
        "least_probability_of_a_one_there_ppm": min_one_ppm,
        "probability_of_leaving_the_bulk_in_the_middle_ppm": out_ppm})
}

// ---------------------------------------------------------------------------
// Scans of every survivor of a small length (Proposition 3, Lemmas 4, 10, 11)
// ---------------------------------------------------------------------------

/// The scan of Section 4 for one word, on machine integers. `y[n]` holds h 3^(-n) modulo 2^64.
struct Scan<'a> {
    t: usize,
    t_star: usize,
    y: &'a [u64],
    len3: &'a [usize],
}

impl Scan<'_> {
    fn digit(&self, n: usize, i: usize) -> u64 {
        (self.y[n] >> i) & 1
    }
    /// Distance from D down to the bottom of the run of Y_n through D.
    fn r(&self, n: usize, d: usize) -> usize {
        let c = self.digit(n, d);
        let mut a = d;
        while a >= 1 && self.digit(n, a - 1) == c {
            a -= 1;
        }
        d - a
    }
    fn bottom(&self, n: usize, d: usize) -> bool {
        d >= 1 && self.digit(n, d) != self.digit(n, d - 1)
    }
    /// The run of Y_n through d: its bottom, its top if it ends below bit 62, and its number.
    fn run(&self, n: usize, d: usize) -> (usize, Option<usize>, i64) {
        let c = self.digit(n, d);
        let a = d - self.r(n, d);
        let mut b = d;
        while b < 62 && self.digit(n, b + 1) == c {
            b += 1;
        }
        let low = (self.y[n] & ((1u64 << a) - 1)) as i64;
        let q = if c == 1 { low - (1i64 << a) } else { low };
        (a, if b < 62 { Some(b) } else { None }, q)
    }
}

fn check_scans(t: usize, h: u64, l: usize, len3: &[usize]) -> Value {
    let t_star = t + l;
    assert!(t_star + 2 <= 62);
    const INV3: u64 = 0xAAAA_AAAA_AAAA_AAAB;
    let mut y = vec![h];
    for n in 1..=t + 1 {
        y.push(y[n - 1].wrapping_mul(INV3));
    }
    let scan = Scan { t, t_star, y: &y, len3 };
    let mask = (1u64 << t_star) - 1;
    // inv3pow[i] = 3^(-i) modulo 2^64
    let mut inv3pow = vec![1u64];
    for i in 1..=t + 1 {
        inv3pow.push(inv3pow[i - 1].wrapping_mul(INV3));
    }
    // X_w modulo 2^64 for a word given by its bits (bit p is letter w_p).
    let x_of = |bits: u32| -> u64 {
        let (mut acc, mut ones) = (0u64, 0usize);
        for p in 0..t {
            if bits >> p & 1 == 1 {
                ones += 1;
                acc = acc.wrapping_add((1u64 << p).wrapping_mul(inv3pow[ones]));
            }
        }
        acc.wrapping_neg()
    };
    // Enumerate the survivors of length t.
    let mut survivors: Vec<u32> = Vec::new();
    let mut stack: Vec<(usize, u32, usize)> = vec![(0, 0, 0)]; // (length, bits, ones)
    while let Some((len, bits, ones)) = stack.pop() {
        if len == t {
            survivors.push(bits);
            continue;
        }
        for x in 0..2usize {
            if is_state(len3, len + 1, ones + x) {
                stack.push((len + 1, bits | ((x as u32) << len), ones + x));
            }
        }
    }
    // profile key (the word with 10 at every swappable pair) -> (count, free pairs, h X of the key word)
    let mut profiles: HashMap<u32, (u64, u32)> = HashMap::new();
    let (mut gains, mut longest_deep, mut transitions) = (0u64, 0usize, 0u64);
    for &w in &survivors {
        let letter = |p: usize| (w >> p & 1) as usize;
        let (mut p, mut k) = (0usize, 0usize);
        let mut key = w;
        let mut free_pairs = 0u32;
        let mut delta = 0u64; // sum of the swap displacements of the pairs where w has 01
        let mut deep_run = 0usize;
        // the run (column, bottom, top, number) of the latest deep position
        let mut last_deep: Option<(usize, usize, Option<usize>, i64)> = None;
        // (r at the previous single position, letter revealed there)
        let mut prev: Option<(usize, usize)> = None;
        while p < t {
            let classified = p + 2 <= t;
            let (n, d) = (k + 1, t_star - p - 1);
            let r = if classified { scan.r(n, d) } else { 0 };
            if classified {
                if let Some((r_prev, x_prev)) = prev {
                    transitions += 1;
                    if r_prev == 1 && x_prev == 0 {
                        assert_eq!(r, 0, "Lemma 11: near, then a zero, then bottom");
                    }
                    if r_prev >= 2 && x_prev == 0 {
                        assert_eq!(r, r_prev - 1, "Lemma 10, part 1");
                    }
                    if r_prev >= 2 && x_prev == 1 {
                        assert!(r == 0 || r >= r_prev, "Lemma 10, parts 2 and 3");
                    }
                }
                if r >= 2 {
                    let (a, b, q) = scan.run(n, d);
                    if let (Some((r_prev, x_prev)), Some((n_prev, a_prev, _, q_prev))) = (prev, last_deep) {
                        if r_prev >= 2 && deep_run > 0 {
                            // Lemma 11, part 2: deep after deep stays in the same lineage.
                            if x_prev == 0 {
                                assert!(n == n_prev && a == a_prev, "deep after deep, letter 0: the same run");
                            } else {
                                assert!(n == n_prev + 1 && 3 * q == q_prev, "deep after deep, letter 1: the successor run");
                            }
                        }
                    }
                    deep_run += 1;
                    longest_deep = longest_deep.max(deep_run);
                    last_deep = Some((n, a, b, q));
                } else {
                    if deep_run > 0 {
                        if let Some((_, a, Some(b), _)) = last_deep {
                            assert!(deep_run <= b - a + 1, "Lemma 11, part 3: a deep stretch fits in its last run");
                        }
                    }
                    deep_run = 0;
                    last_deep = None;
                }
            }
            if classified && scan.bottom(n, d) {
                assert_eq!(r, 0);
                let content = letter(p) + letter(p + 1);
                if content == 1 {
                    let free = k >= 1 && len3[k] > p + 1;
                    if letter(p) == 0 {
                        // 01: must be free; the key word has 10 here.
                        assert!(free, "a survivor has 01 only at a free pair");
                        key = (key | (1 << p)) & !(1 << (p + 1));
                        // moving the one from p to p + 1 changes X by -2^p 3^(-(k+1))
                        delta = delta.wrapping_add((1u64 << p).wrapping_mul(inv3pow[k + 1]).wrapping_neg());
                    }
                    if free {
                        free_pairs += 1;
                        gains += 1;
                        // Lemma 4: |phi' - 2 phi| lies in [2^(d-1), 2^d], phi = Y mod 2^d, phi' = Y mod 2^(d+1).
                        let phi = (scan.y[n] & ((1u64 << d) - 1)) as i128;
                        let phi2 = (scan.y[n] & ((1u64 << (d + 1)) - 1)) as i128;
                        let diff = (phi2 - 2 * phi).abs();
                        assert!((1i128 << (d - 1)) <= diff && diff <= (1i128 << d), "Lemma 4");
                    }
                }
                k += content;
                p += 2;
                prev = None;
            } else {
                let x = letter(p);
                prev = if classified { Some((r, x)) } else { None };
                k += x;
                p += 1;
            }
        }
        if deep_run > 0 {
            if let Some((_, a, Some(b), _)) = last_deep {
                assert!(deep_run <= b - a + 1, "Lemma 11, part 3: a deep stretch fits in its last run");
            }
        }
        // Proposition 3, part 2: h X_w = h X_key + h * delta modulo 2^(t+L).
        let lhs = h.wrapping_mul(x_of(w)) & mask;
        let rhs = h.wrapping_mul(x_of(key)).wrapping_add(h.wrapping_mul(delta)) & mask;
        assert_eq!(lhs, rhs, "Proposition 3: the swaps shift X_w as stated");
        let entry = profiles.entry(key).or_insert((0, free_pairs));
        assert_eq!(entry.1, free_pairs, "the number of free pairs is a function of the profile");
        entry.0 += 1;
    }
    for (count, free_pairs) in profiles.values() {
        assert_eq!(*count, 1u64 << free_pairs, "Proposition 3, part 1: 2^f words per profile");
    }
    let _ = (scan.t, scan.t_star, scan.len3);
    json!([t, h, l, survivors.len(), profiles.len(), gains, longest_deep, transitions])
}

// ---------------------------------------------------------------------------
// Lemma 9 on a grid of digits
// ---------------------------------------------------------------------------

fn check_alternation(h: u64, n_max: usize, m: usize) -> Value {
    let modulus = BigUint::one() << m;
    let inv3 = BigUint::from(3u32).modpow(&((BigUint::one() << (m - 2)) - 1u32), &modulus);
    let mut cols = Vec::with_capacity(n_max + 2);
    let mut y = BigUint::from(h) % &modulus;
    for n in 0..=n_max + 1 {
        if n > 0 {
            y = (&y * &inv3) % &modulus;
        }
        cols.push(y.clone());
    }
    let mut runs = 0u64;
    for n in 1..=n_max {
        let y = &cols[n];
        let next = &cols[n + 1];
        let mut i = 0usize;
        while i + 1 < m {
            let c = y.bit(i as u64);
            let mut j = i;
            while j + 1 < m && y.bit(j as u64 + 1) == c {
                j += 1;
            }
            if j + 2 <= m {
                // run [i, j] with number q; 3 does not divide q iff the residue of q modulo 3 is nonzero
                let low = y % (BigUint::one() << i);
                let q = if c { BigInt::from(low) - (BigInt::one() << i) } else { BigInt::from(low) };
                if !(&q % BigInt::from(3)).is_zero() {
                    runs += 1;
                    for p in i..j {
                        assert_ne!(next.bit(p as u64), next.bit(p as u64 + 1), "Lemma 9: alternation on the whole range");
                    }
                }
            }
            i = j + 1;
        }
    }
    json!([h, runs])
}

// ---------------------------------------------------------------------------
// A certified upper bound from Proposition 3 with the rule of Section 4
// ---------------------------------------------------------------------------

/// Returns (largest x with |F_(t,K)(h;L)| / #G_(t,K) <= 2^(-x) certified, bits of #G_(t,K)), K = kmin(t).
fn pairing_bound(t: usize, h: u64, l: usize, len3: &[usize]) -> Value {
    let big_k = kmin_of(len3, t);
    let t_star = t + l;
    let bits = t_star + 2;
    let modulus = BigUint::one() << bits;
    let inv3 = BigUint::from(3u32).modpow(&((BigUint::one() << (bits - 2)) - 1u32), &modulus);
    let mut y = vec![BigUint::from(h) % &modulus];
    for n in 1..=big_k + 2 {
        let next = (&y[n - 1] * &inv3) % &modulus;
        y.push(next);
    }
    let bottom = |n: usize, d: usize| d >= 1 && y[n].bit(d as u64) != y[n].bit(d as u64 - 1);
    let width = big_k + 3;
    let zero_row = || vec![BigUint::zero(); width];
    // v[p][k]: the sum over completions of the product of the factors, times 2^PREC, rounded up.
    let mut v: Vec<Vec<BigUint>> = (0..=t).map(|_| zero_row()).collect();
    let mut n: Vec<Vec<BigUint>> = (0..=t).map(|_| zero_row()).collect();
    v[t][big_k] = BigUint::one() << PREC;
    n[t][big_k] = BigUint::one();
    let round = (BigUint::one() << GAIN_SHIFT) - 1u32;
    let mut gain_states = 0u64;
    for p in (0..t).rev() {
        for k in 0..=big_k {
            if !is_state(len3, p, k) {
                continue;
            }
            let zero_ok = is_state(len3, p + 1, k);
            let mut count = n[p + 1][k + 1].clone();
            if zero_ok {
                count += &n[p + 1][k];
            }
            if count.is_zero() {
                continue;
            }
            if p + 2 <= t && bottom(k + 1, t_star - p - 1) {
                let free = k >= 1 && len3[k] > p + 1;
                let mid_ok = is_state(len3, p + 2, k + 1);
                let mut total = v[p + 2][k + 2].clone(); // 11
                let mut check = n[p + 2][k + 2].clone();
                if zero_ok && is_state(len3, p + 2, k) {
                    total += &v[p + 2][k]; // 00
                    check += &n[p + 2][k];
                }
                if mid_ok {
                    if free {
                        // 10 and 01, each with a factor at most GAIN_NUM / 2^GAIN_SHIFT
                        total += (BigUint::from(2 * GAIN_NUM) * &v[p + 2][k + 1] + &round) >> GAIN_SHIFT;
                        check += BigUint::from(2u32) * &n[p + 2][k + 1];
                        if !n[p + 2][k + 1].is_zero() {
                            gain_states += 1;
                        }
                    } else {
                        total += &v[p + 2][k + 1]; // 10 only
                        check += &n[p + 2][k + 1];
                    }
                } else {
                    assert!(!free);
                }
                assert_eq!(check, count, "the pair step enumerates the completions");
                v[p][k] = total;
            } else {
                let mut total = v[p + 1][k + 1].clone();
                if zero_ok {
                    total += &v[p + 1][k];
                }
                v[p][k] = total;
            }
            n[p][k] = count;
        }
    }
    let size = n[0][0].clone();
    assert!(!size.is_zero());
    // largest x with v[0][0] * 2^x <= 2^PREC * size
    let target = &size << PREC;
    let mut x = 0usize;
    while (&v[0][0] << (x + 1)) <= target {
        x += 1;
    }
    assert!((&v[0][0] << x) <= target);
    json!([t, big_k, h, l, size.bits(), x, gain_states])
}

/// The kernel proof is checked by `collatz_search::lean_kernel::kernel_check`; see that module
/// for what the check does and does not establish. In addition the Lean kernel evaluates the
/// completion counts `N s k (t - s) (K - k)` at every state (s, k) with K - k <= t - s of the
/// classes LEAN_SPOT_CLASSES,
/// and the values must be the ones computed here.
fn kernel_check(root: &Path, out: &Path, len3: &[usize]) -> Value {
    let mut extra = String::new();
    let mut spots = 0u64;
    for (t, big_k) in LEAN_SPOT_CLASSES {
        let n = completions(t, big_k, len3);
        for s in 0..=t {
            for k in 0..=big_k {
                if is_state(len3, s, k) && big_k - k <= t - s {
                    extra.push_str(&format!("example : SurvivorLocalLaw.N {s} {k} {} {} = {} := by decide +kernel\n", t - s, big_k - k, n[s][k]));
                    spots += 1;
                }
            }
        }
    }
    let mut kernel = collatz_search::lean_kernel::kernel_check(root, LEAN, LEAN_SHA256, "SurvivorLocalLaw", &LEAN_ROOTS, &extra, &out.join("axioms.txt"));
    kernel["completion_counts_evaluated_by_the_kernel"] = json!(spots);
    let names: Vec<&str> = LEAN_ROOTS.iter().map(|r| r.name).collect();
    kernel["comparison_with_the_challenge"] = collatz_search::lean_kernel::compare(root, LEAN, CHALLENGE, CHALLENGE_SHA256, "SurvivorLocalLaw", &names);
    kernel["for_the_classes_(t,K)"] = json!(LEAN_SPOT_CLASSES.iter().map(|(t, k)| vec![*t, *k]).collect::<Vec<_>>());
    kernel
}

fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = t.as_secs() as i64;
    let micros = t.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--lean-constants" {
        // After a changed Lean file has been read again: print the constants to paste above.
        let names: Vec<&str> = LEAN_ROOTS.iter().map(|r| r.name).collect();
        print!("{}", collatz_search::lean_kernel::constants(&root(), LEAN, "SurvivorLocalLaw", &names));
        return;
    }
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    let quick = QUICK.load(Ordering::Relaxed);
    let len3 = len3_table(1400);
    // self-tests
    assert_eq!(GAIN_NUM as u64 * GAIN_NUM as u64 * 2 > 1u64 << (2 * GAIN_SHIFT), true, "GAIN_NUM / 2^16 exceeds 2^(-1/2)");
    assert_eq!(kmin_of(&len3, 16), 11);
    assert!(is_state(&len3, 3, 2) && !is_state(&len3, 2, 1) && is_state(&len3, 0, 0));
    assert_eq!(rev_m(&len3, 2, 1), 2); // theta = 2 - 0.585 = 1.415
    let rev_max = if quick { QUICK_REV_MAX } else { REV_MAX };
    let binom = binomials(rev_max.max(330));
    let rev_classes = check_reversed_classes(rev_max, &len3, &binom);
    let rev_words_max = if quick { QUICK_REV_WORDS } else { REV_WORDS };
    let rev_words = parallel_indexed(rev_words_max - 1, |i| check_reversed_words(i + 2, &len3));
    let walk_t: &[usize] = if quick { &QUICK_WALK_T } else { &WALK_T };
    let class_jobs: Vec<(usize, usize)> = walk_t.iter().flat_map(|&t| (0..=WALK_R).map(move |r| (t, r))).collect();
    let classes = parallel_indexed(class_jobs.len(), |i| check_class(class_jobs[i].0, class_jobs[i].1, &len3, &binom));
    let scan_t: &[usize] = if quick { &QUICK_SCAN_T } else { &SCAN_T };
    let scan_jobs: Vec<(usize, u64, usize)> = scan_t.iter().flat_map(|&t| SCAN_H.iter().flat_map(move |&h| SCAN_L.iter().map(move |&l| (t, h, l)))).collect();
    let scans = parallel_indexed(scan_jobs.len(), |i| check_scans(scan_jobs[i].0, scan_jobs[i].1, scan_jobs[i].2, &len3));
    let (grid_h, grid_n, grid_m): (&[u64], usize, usize) = if quick { (&QUICK_GRID_H, QUICK_GRID_N, QUICK_GRID_M) } else { (&GRID_H, GRID_N, GRID_M) };
    let grid = parallel_indexed(grid_h.len(), |i| check_alternation(grid_h[i], grid_n, grid_m));
    let bound_t: &[usize] = if quick { &QUICK_BOUND_T } else { &BOUND_T };
    let bound_jobs: Vec<(usize, u64)> = bound_t.iter().flat_map(|&t| BOUND_H.iter().map(move |&h| (t, h))).collect();
    let bounds = parallel_indexed(bound_jobs.len(), |i| pairing_bound(bound_jobs[i].0, bound_jobs[i].1, 1, &len3));
    let checks = json!({
        "reversed_walk": {"classes": rev_classes, "words": {"columns": ["length", "words_with_positive_total_height"], "rows": rev_words}},
        "classes": classes,
        "scans": {"columns": ["t", "h", "L", "survivors", "profiles", "free_swappable_pairs", "longest_deep_stretch", "transitions_checked"], "rows": scans},
        "alternation": {"columns": ["h", "runs_with_3_not_dividing_q"], "columns_n_up_to": grid_n, "digits": grid_m, "rows": grid},
        "pairing_bound": {"columns": ["t", "k", "h", "L", "bits_of_class_size", "certified_x_with_ratio_at_most_2^(-x)", "states_with_a_gain"], "rows": bounds}});
    if args.len() == 3 && (args[1] == "--checks-only" || args[1] == "--quick") {
        std::fs::write(&args[2], pretty(&checks)).unwrap();
        return;
    }
    let root = root();
    let out = root.join(OUT);
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join("finite-checks.json"), pretty(&checks)).unwrap();
    let kernel = kernel_check(&root, &out, &len3);
    let mut hashes = Map::new();
    for f in [DOC, SELF, LEAN, CHALLENGE, LEAN_CHECK, collatz_search::lean_kernel::COMPARE_PROGRAM, &format!("{OUT}/axioms.txt"), &format!("{OUT}/finite-checks.json")] {
        hashes.insert(f.to_string(), Value::from(sha(&root.join(f))));
    }
    let summary = json!({"pairing_bound": checks["pairing_bound"]["rows"]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": kernel,
        "finite_summary": summary,
        "comparison_claim": "The proof file passes the comparison program tools/lean-compare/Compare.lean against the challenge file lean/challenge/SurvivorLocalLaw.lean, with its two self-tests: the program built every term of both compiled files again from its parts; in this run the Lean kernel then accepted every declaration of the proof file that is not marked unsafe or partial; every root theorem has the same statement in the challenge and in the proof file, as terms; every other declaration of the challenge that is not marked unsafe or partial is the same in the proof file; and the axioms that the roots depend on are among propext, Classical.choice and Quot.sound. The record of the run is under kernel.comparison_with_the_challenge. This is not a defence against a proof file that runs code of its own while it is compiled: such a file can put another compiled file in the place of its own, the sandbox named in the record does not prevent that, and a referee obtained a pass for false statements in that way from an earlier version of the program",
        "kernel_checked_claims": [
            "Part 1 of Lemma 7, for all states (one_probability): from a state with n = a + z letters left, a >= 1 of them ones, the completions that begin with a one number at least a/n of all",
            "The recursion for the completion counts by the first letter (N_base, N_succ_zero, N_succ_succ), the count of the completions that begin with a one (N_begin_one), the description of completions by prefixes (comp_iff), and the comparison of two states at the same time (ratio_adjacent)",
            "The completion counts at every state of the listed small classes, evaluated by the Lean kernel and equal to the values computed natively"],
        "certified_finite_claims": [
            "Theorem 5 for the reversed walk: both bounds for every class with A + B <= REV_MAX, and the counts of good rotations for every word up to the listed length",
            "Lemma 6 at every state with at least one remaining one, and Lemma 7 (part 1 at every such state; part 2 at every state of height at least eta + 2, with eta replaced by its ceiling in the constant) for the listed classes; the recorded least probabilities, taken over the states of height between eta + 2 and half the remaining length; the exact probability of leaving the bulk in the middle range",
            "For every survivor of the listed lengths, frequencies and depths, scanned with the rule of Section 4: 2^f words per profile, the congruence for X_w under swaps, the inequality of Lemma 4 at every free swappable pair, the transitions of Lemmas 10 and 11 including that a deep position after a deep position lies in the same run or its successor, and that a deep stretch is at most as long as its last run",
            "Lemma 9 for every run with 3 not dividing q on the digit grid",
            "The listed upper bounds 2^(-x) for |F_(t,k)(h;1)| / #G_(t,k), k = kmin(t), obtained from Proposition 3 with the rule of Section 4 by fixed-point arithmetic rounded upwards"],
        "written_claims": ["Theorem 1 and Corollary 2 of the note, and Lemmas 6 to 12 in general"],
        "external_dependencies": ["Theorem 5 of docs/DIGIT-RUN-LINEAGES.md (p-adic subspace theorem)", "Robbins' bounds for binomial coefficients", "Hoeffding's inequality for sampling without replacement", "docs/SURVIVOR-BALLOT-BOUNDS.md, docs/SURVIVOR-BINARY-CONTINUATION.md, docs/SURVIVOR-COUNT-MOST-LENGTHS.md"],
        "not_kernel_formalized": ["Theorem 1, Corollary 2, Proposition 3, Lemma 4, part 2 of Lemma 7 with its constant C(eta), Lemmas 8 to 12 and Section 5", "Theorem 5 for arbitrary real steps: only the two walks that are used are formalised, in lean/SurvivorBallotBounds.lean, which is checked by the verifier of the ballot note and not by this program; the same file has Lemma 6 in integer form", "The translation of the integer statements of the Lean files into the statements of the note with logarithms and ceilings", "The correspondence between the Lean definitions and the note, which rests on reading the definitions", "The finite checks of this computation, which are native"],
        "not_proved": ["Any rate or explicit threshold for Theorem 1", "Any statement at a depth proportional to t", "Any statement about individual Collatz trajectories, cycles or divergence"],
        "commands": ["cargo run --release --locked --bin verify-survivor-decay-every-length", "lean lean/SurvivorLocalLaw.lean"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
