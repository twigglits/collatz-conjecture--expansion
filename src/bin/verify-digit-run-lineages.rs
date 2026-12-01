//! Exact finite support for docs/DIGIT-RUN-LINEAGES.md.
//!
//! Rust only; there is no Python counterpart. Integer arithmetic only, and
//! the JSON output contains integers and strings only.
//!
//! For each odd h in HS, each column 1 <= n <= N and the binary digits
//! 0..M-1 of Y_n = h 3^(-n) in the 2-adic integers, the verifier lists the
//! maximal runs of equal digits [a, b] with 0 <= a and b <= M - 2 (so that
//! the digit above is known; a run that starts at position 0 has digit 1
//! and number -1), and checks:
//! - Lemma 1: q = Y_n mod 2^a (digit 0) or (Y_n mod 2^a) - 2^a (digit 1)
//!   satisfies 2^(a-1) <= q < 2^a or -2^a <= q < -2^(a-1), and
//!   3^n q = h modulo 2^(b+1);
//! - Lemma 2: 3^n q != h and 2^(b+1) <= |3^n q - h| <= 3^n 2^a + h;
//! - Lemma 3: digits a+2..b of Y_(n-1) equal the run digit; if 3 | q,
//!   digits a..b of Y_(n+1) equal the run digit and Y_(n+1) has a run
//!   through position b with number q/3 and the same top b; if 3 does not
//!   divide q, digits a+1..b of Y_(n+1) alternate and no four consecutive
//!   positions in [a+1, b] of Y_(n+2) carry equal digits; chains of
//!   successors end only where 3 does not divide q; and every stretch of W
//!   consecutive columns of a lineage ending with the run [a, b] satisfies
//!   3^(W-1) 2^a <= 2^(b+1);
//! - Lemma 4: for runs in columns n1 <= n2 <= n1 + DMAX of different
//!   lineages (q1 != 3^(n2-n1) q2), with overlap = min(b1,b2) - max(a1,a2)
//!   >= 0: 2^(overlap+1) <= 3^(n2-n1) + 1.
//! - The survivor walk: exact laws under the uniform measure on a survivor
//!   class, as illustrations of the properties (P1) and (P2) of the note.
//! It also records, per dyadic block of columns, the longest run and the
//! largest ratio (b-a)/(n log2 3 + a). These ratios illustrate Theorem 5;
//! they do not prove it. No Collatz proof.

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-digit-run-lineages.rs";
const DOC: &str = "docs/DIGIT-RUN-LINEAGES.md";
const OUT: &str = "results/digit-run-lineages";

const HS: [u64; 16] = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31];
const N: usize = 512;
const M: usize = 1024;
const DMAX: usize = 24;
const QUICK_HS: [u64; 3] = [1, 3, 5];
const QUICK_N: usize = 64;
const QUICK_M: usize = 160;
const QUICK_DMAX: usize = 6;
/// Lengths t for the exact laws of the survivor walk.
const WALK_T: [usize; 4] = [60, 120, 200, 300];
const QUICK_WALK_T: [usize; 1] = [60];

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

#[derive(Clone)]
struct Run {
    a: usize,
    b: usize,
    c: u8,
    q: BigInt,
}

/// The maximal runs [a, b] of equal digits with 0 <= a and b <= m - 2 (for odd h a block that
/// starts at position 0 has digit 1 and number q = -1).
fn runs_of(y: &BigUint, m: usize) -> (Vec<u8>, Vec<Run>) {
    let bits: Vec<u8> = (0..m).map(|i| y.bit(i as u64) as u8).collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < m {
        let mut j = i;
        while j + 1 < m && bits[j + 1] == bits[i] {
            j += 1;
        }
        if j + 2 <= m {
            let low = y % (BigUint::one() << i);
            let q = if bits[i] == 0 { BigInt::from(low) } else { BigInt::from(low) - (BigInt::one() << i) };
            out.push(Run { a: i, b: j, c: bits[i], q });
        }
        i = j + 1;
    }
    (bits, out)
}

fn pow3(e: usize) -> BigInt {
    BigInt::from(3u32).pow(e as u32)
}

fn two(e: usize) -> BigInt {
    BigInt::one() << e
}

/// Largest x with 2^x <= v (v >= 1).
fn log2_floor(v: &BigInt) -> usize {
    assert!(v.sign() == Sign::Plus);
    (v.bits() - 1) as usize
}

/// All checks for one value of h. Returns a JSON summary.
fn check_h(h: u64, n_max: usize, m: usize, dmax: usize) -> Value {
    assert!(h % 2 == 1, "the note treats odd h");
    let modulus = BigUint::one() << m;
    let inv3 = BigUint::from(3u32).modpow(&((BigUint::one() << (m - 2)) - 1u32), &modulus);
    assert_eq!((&inv3 * 3u32) % &modulus, BigUint::one());
    let hb = BigInt::from(h);
    // Columns 0..=n_max (column 0 is h itself, used only for the left check at n = 1).
    let mut cols: Vec<(Vec<u8>, Vec<Run>)> = Vec::with_capacity(n_max + 2);
    let mut y = BigUint::from(h) % &modulus;
    for n in 0..=n_max + 1 {
        if n > 0 {
            y = (&y * &inv3) % &modulus;
        }
        cols.push(runs_of(&y, m));
    }
    // owner[n][pos]: the index of the listed run of column n containing pos, if any.
    let owner: Vec<Vec<Option<usize>>> = cols.iter().map(|(_, rs)| {
        let mut o = vec![None; m];
        for (i, r) in rs.iter().enumerate() {
            for p in r.a..=r.b {
                o[p] = Some(i);
            }
        }
        o
    }).collect();
    let mut runs_checked = 0u64;
    let mut continued = 0u64;
    let mut alternated = 0u64;
    // Lemmas 1 and 2, and Lemma 3 (right and left neighbours), run by run.
    for n in 1..=n_max {
        let p3 = pow3(n);
        let (bits_next, runs_next) = &cols[n + 1];
        let owner_next = &owner[n + 1];
        let bits_prev = &cols[n - 1].0;
        for r in &cols[n].1 {
            runs_checked += 1;
            if r.c == 0 {
                assert!(two(r.a) <= BigInt::from(2) * &r.q && r.q < two(r.a), "Lemma 1: 2^(a-1) <= q < 2^a");
            } else {
                assert!(-two(r.a) <= r.q && BigInt::from(2) * &r.q < -two(r.a), "Lemma 1: -2^a <= q < -2^(a-1)");
            }
            let e = &p3 * &r.q - &hb;
            assert!((&e % two(r.b + 1)).is_zero(), "Lemma 1: 3^n q = h mod 2^(b+1)");
            assert!(!(&e % two(r.b + 2)).is_zero(), "Lemma 1: v_2(3^n q - h) = b + 1 exactly");
            assert!(!e.is_zero(), "Lemma 2: 3^n q != h");
            assert!(two(r.b + 1) <= e.abs() && e.abs() <= &p3 * two(r.a) + &hb, "Lemma 2");
            if (&r.q % 3u32).is_zero() {
                continued += 1;
                for i in r.a..=r.b {
                    assert_eq!(bits_next[i], r.c, "Lemma 3: a run with 3 | q continues");
                }
                let j = owner_next[r.b].expect("Lemma 3: a run with 3 | q has a successor run");
                assert_eq!(runs_next[j].q, &r.q / 3u32, "Lemma 3: the successor has number q/3");
                assert_eq!(runs_next[j].b, r.b, "Lemma 3: the successor has the same top");
            } else {
                alternated += 1;
                for i in r.a + 1..r.b {
                    assert_ne!(bits_next[i], bits_next[i + 1], "Lemma 3: alternation after the right end");
                }
            }
            for i in (r.a + 2)..=r.b {
                assert_eq!(bits_prev[i], r.c, "Lemma 3: digits a+2..b of 3Y equal the run digit");
            }
        }
    }
    // Lineages: link (n, run) to the run of column n+1 through position b when 3 | q
    // (that run has q/3, checked above).
    let mut has_pred: Vec<Vec<bool>> = cols.iter().map(|(_, rs)| vec![false; rs.len()]).collect();
    let mut succ: Vec<Vec<Option<usize>>> = cols.iter().map(|(_, rs)| vec![None; rs.len()]).collect();
    for n in 1..n_max {
        for (i, r) in cols[n].1.iter().enumerate() {
            if (&r.q % 3u32).is_zero() {
                if let Some(j) = owner[n + 1][r.b] {
                    succ[n][i] = Some(j);
                    has_pred[n + 1][j] = true;
                }
            }
        }
    }
    // Lineages that begin in column 0 (the digits of h itself): runs of column 0 with 3 | q.
    // Their successors are the first listed runs of those lineages, so the recorded widths of
    // these lineages are one less than their true widths.
    let begin_in_column_0 = cols[0].1.iter().filter(|r| (&r.q % 3u32).is_zero()).count() as u64;
    for r in cols[0].1.iter().filter(|r| (&r.q % 3u32).is_zero()) {
        let j = owner[1][r.b].expect("a run of column 0 with 3 | q has a successor");
        assert_eq!(cols[1].1[j].q, &r.q / 3u32);
    }
    let mut lineages = 0u64;
    let mut part4 = 0u64;
    let mut widest = (0usize, 0usize, 0usize, 0usize); // width, right column, a_R, b_R
    let mut width_hist = vec![0u64; 12];
    for n in 1..=n_max {
        for i in 0..cols[n].1.len() {
            if has_pred[n][i] {
                continue;
            }
            // Follow the chain to its right end, checking (3.1) for every stretch that starts at
            // the left end: 3^(W-1) 2^(a_last) <= 2^(b + 1) (tops are constant along a lineage).
            let (mut col, mut idx, mut width) = (n, i, 1usize);
            let top = cols[n].1[i].b;
            loop {
                let cur = &cols[col].1[idx];
                assert_eq!(cur.b, top, "Lemma 3: tops are constant along a lineage");
                assert!(pow3(width - 1) * two(cur.a) <= two(top + 1), "(3.1) for a stretch");
                if col >= n_max {
                    break;
                }
                match succ[col][idx] {
                    Some(j) => {
                        col += 1;
                        idx = j;
                        width += 1;
                    }
                    None => break,
                }
            }
            let right = &cols[col].1[idx];
            if (&right.q % 3u32).is_zero() {
                assert_eq!(col, n_max, "a chain ends inside the grid only where 3 does not divide q");
                continue; // right end beyond the last computed column
            }
            lineages += 1;
            // Lemma 3, part 4: no four consecutive equal digits of Y_(n_R + 2) on [a_R + 1, b_R].
            if col + 2 <= n_max + 1 {
                let bits2 = &cols[col + 2].0;
                for p in (right.a + 1)..(right.b + 1).saturating_sub(3).max(right.a + 1) {
                    assert!(!(bits2[p] == bits2[p + 1] && bits2[p] == bits2[p + 2] && bits2[p] == bits2[p + 3]),
                        "Lemma 3, part 4: no four equal digits after the end of a lineage");
                }
                part4 += 1;
            }
            let slot = width.min(width_hist.len()) - 1;
            width_hist[slot] += 1;
            if width > widest.0 {
                widest = (width, col, right.a, right.b);
            }
        }
    }
    // Lemma 4: overlapping runs of different lineages in nearby columns.
    let p3s: Vec<BigInt> = (0..=dmax).map(pow3).collect();
    let mut pairs = 0u64;
    let mut same_lineage = 0u64;
    let mut tightest: Option<(usize, usize, usize, usize)> = None; // (overlap, delta, n1, n2) with largest overlap - delta*log2(3)
    for n1 in 1..=n_max {
        for n2 in n1..=(n1 + dmax).min(n_max) {
            let d = n2 - n1;
            let (r1s, r2s) = (&cols[n1].1, &cols[n2].1);
            // Both lists are sorted by depth; sweep the overlapping pairs.
            let mut j0 = 0usize;
            for r1 in r1s {
                while j0 < r2s.len() && r2s[j0].b < r1.a {
                    j0 += 1;
                }
                let mut j = j0;
                while j < r2s.len() && r2s[j].a <= r1.b {
                    let r2 = &r2s[j];
                    j += 1;
                    if d == 0 {
                        assert!(std::ptr::eq(r1, r2), "runs of one column are disjoint");
                        continue;
                    }
                    let lo = r1.a.max(r2.a);
                    let hi = r1.b.min(r2.b);
                    if hi < lo {
                        continue;
                    }
                    let ov = hi - lo;
                    if r1.q == &p3s[d] * &r2.q {
                        same_lineage += 1;
                        continue;
                    }
                    pairs += 1;
                    let diff = &r1.q - &p3s[d] * &r2.q;
                    assert!((&diff % two(hi + 1)).is_zero() && two(hi + 1) <= diff.abs(), "Lemma 4: divisibility");
                    assert!(diff.abs() <= two(r1.a) + &p3s[d] * two(r2.a), "Lemma 4: size");
                    assert!(two(ov) <= p3s[d], "Lemma 4: overlap <= (n2-n1) log2 3");
                    assert!(two(ov + 1) <= &p3s[d] + 1, "Lemma 4: 2^(overlap+1) <= 3^(n2-n1) + 1");
                    // Track the pair closest to the bound: largest 2^ov / 3^d.
                    let better = match tightest {
                        None => true,
                        Some((o, dd, _, _)) => two(ov) * &p3s[dd] > two(o) * &p3s[d],
                    };
                    if better {
                        tightest = Some((ov, d, n1, n2));
                    }
                }
            }
        }
    }
    // Ratio statistics per dyadic block of columns: the largest (b - a) / (n log2 3 + a),
    // reported in parts per thousand, rounded up, using log2 3 > 1.5849.
    let mut blocks = Vec::new();
    let mut lo = 1usize;
    while lo <= n_max {
        let hi = (2 * lo - 1).min(n_max);
        let mut longest = 0usize;
        let mut best_ppt = 0u64;
        for n in lo..=hi {
            for r in &cols[n].1 {
                longest = longest.max(r.b - r.a + 1);
                // ceil(1000 (b-a) * 10000 / (15849 n + 10000 a))
                let num = 1000u64 * 10000 * (r.b - r.a) as u64;
                let den = 15849u64 * n as u64 + 10000 * r.a as u64;
                best_ppt = best_ppt.max(num.div_ceil(den));
            }
        }
        blocks.push(json!([lo, hi, longest, best_ppt]));
        lo *= 2;
    }
    let hist_labels: Vec<String> = (1..=width_hist.len()).map(|w| if w < width_hist.len() { w.to_string() } else { format!(">={w}") }).collect();
    json!({"h": h, "runs_checked": runs_checked, "runs_with_3_dividing_q": continued, "runs_with_3_not_dividing_q": alternated,
        "lineages_with_both_ends_inside": lineages,
        "lineages_that_begin_in_column_0": begin_in_column_0,
        "lineage_ends_checked_for_part_4": part4,
        "lineage_width_histogram": {"widths": hist_labels, "counts": width_hist},
        "widest_lineage": {"width": widest.0, "right_column": widest.1, "a_R": widest.2, "b_R": widest.3},
        "lemma_4_pairs_of_different_lineages_with_positive_overlap": pairs,
        "overlapping_pairs_in_one_lineage": same_lineage,
        "pair_closest_to_lemma_4": tightest.map(|(o, d, n1, n2)| json!({"overlap": o, "delta": d, "n1": n1, "n2": n2})),
        "per_dyadic_block": {"columns": ["n_from", "n_to", "longest_run_length", "largest_(b-a)/(n*log2(3)+a)_parts_per_thousand_rounded_up"], "rows": blocks}})
}

// ---------------------------------------------------------------------------
// The survivor walk: exact laws under the uniform measure on G_(t,k), k = kmin(t)
// ---------------------------------------------------------------------------

/// Largest tau with 2^tau < 3^m (c_0 = 0).
fn c_of(m: usize) -> usize {
    if m == 0 {
        return 0;
    }
    // 3^m is not a power of two, so the largest tau with 2^tau < 3^m is bits(3^m) - 1.
    (BigUint::from(3u32).pow(m as u32).bits() - 1) as usize
}

/// Backward counts: n[m][y] = number of (tau_(m+1), ..., tau_(k-1)) completing tau_m = y,
/// with tau_i <= top[i]. Entries for y > top[m] are zero.
fn backward(top: &[usize]) -> Vec<Vec<BigUint>> {
    let k = top.len();
    let mut n: Vec<Vec<BigUint>> = top.iter().map(|&tp| vec![BigUint::zero(); tp + 1]).collect();
    for y in 0..=top[k - 1] {
        n[k - 1][y] = BigUint::one();
    }
    for m in (0..k - 1).rev() {
        let mut acc = BigUint::zero();
        for y in (0..top[m + 1]).rev() {
            acc += &n[m + 1][y + 1];
            if y <= top[m] {
                n[m][y] = acc.clone();
            }
        }
    }
    n
}

/// Floor of 10^6 num / den.
fn ppm(num: &BigUint, den: &BigUint) -> u64 {
    (num * BigUint::from(1_000_000u32) / den).iter_u64_digits().next().unwrap_or(0)
}

/// Floor of 10^9 num / den.
fn ppb(num: &BigUint, den: &BigUint) -> u64 {
    (num * BigUint::from(1_000_000_000u32) / den).iter_u64_digits().next().unwrap_or(0)
}

/// For one length t: the probability that the slack c_m - tau_m is at most s0 for some m in the
/// middle third, for s0 in S0; and the mu-mass of middle-third even-site states whose two-step
/// gap law has P(G = g | x) < P_free(g) / 2 for some 2 <= g <= 6, where P_free is the law of a sum
/// of two independent geometric gaps with mean log2 3, compared through the exact inequality
/// 2 P(G = g | x) < P_free(g) evaluated with P_free(g) bounded below by a rational.
fn walk_laws(t: usize, kmin: &[u32]) -> Value {
    let k = kmin[t] as usize;
    let c: Vec<usize> = (0..k).map(c_of).collect();
    let top: Vec<usize> = (0..k).map(|m| c[m].min(t - 1)).collect();
    let n = backward(&top);
    let total = n[0][0].clone();
    // Cross-check: the class size #G_(t,k) from the (length, ones) recursion.
    let mut row = vec![BigUint::one()];
    for s in 1..=t {
        let mut cur = vec![BigUint::zero(); s + 1];
        for kk in kmin[s] as usize..=s {
            let mut x = if kk < row.len() { row[kk].clone() } else { BigUint::zero() };
            if kk >= 1 {
                x += &row[kk - 1];
            }
            cur[kk] = x;
        }
        row = cur;
    }
    assert_eq!(row[k], total, "the walk counts the survivor class G_(t,k)");
    let (lo, hi) = (k / 3, 2 * k / 3);
    let mut barrier = Vec::new();
    for s0 in [2usize, 4, 8] {
        let tops: Vec<usize> = (0..k).map(|m| if lo <= m && m <= hi { top[m].saturating_sub(s0 + 1) } else { top[m] }).collect();
        let good = backward(&tops)[0][0].clone();
        barrier.push(json!([s0, ppm(&(&total - &good), &total)]));
    }
    // Forward counts f[m][y] = number of prefixes tau_1..tau_m = y (prefix sums).
    let mut f: Vec<Vec<BigUint>> = top.iter().map(|&tp| vec![BigUint::zero(); tp + 1]).collect();
    f[0][0] = BigUint::one();
    for m in 1..k {
        let mut acc = BigUint::zero();
        for y in 0..=top[m] {
            if y >= 1 && y - 1 <= top[m - 1] {
                acc += &f[m - 1][y - 1];
            }
            f[m][y] = acc.clone();
        }
    }
    // P_free(g) = (g-1) p^2 (1-p)^(g-2), p = 1/log2 3. Lower rational bounds, times 10^6:
    // p in (0.6309, 0.6310): use p^2 (1-p)^(g-2) >= 0.6309^2 * 0.3690^(g-2).
    let free_lower: Vec<(usize, BigUint, BigUint)> = (2..=6usize).map(|g| {
        let num = BigUint::from(g - 1) * BigUint::from(6309u32).pow(2) * BigUint::from(3690u32).pow((g - 2) as u32);
        let den = BigUint::from(10000u32).pow(g as u32);
        (g, num, den)
    }).collect();
    let mut worst_bad_ppm = 0u64;
    let mut sum_bad_ppm = 0u64;
    let mut sites = 0u64;
    // The off-law mass summed over the sites, split by the slack c_m - x of the state.
    let mut bad_near = BigUint::zero(); // slack <= 3
    let mut bad_far = BigUint::zero(); // slack >= 4
    for m in ((lo + lo % 2)..hi.saturating_sub(1)).step_by(2) {
        if m + 2 >= k {
            break;
        }
        let mut bad = BigUint::zero();
        for x in 0..=top[m] {
            if n[m][x].is_zero() || f[m][x].is_zero() {
                continue;
            }
            let w = &f[m][x] * &n[m][x];
            let mut is_bad = false;
            for (g, num, den) in &free_lower {
                let z = x + g;
                let weight = if z <= top[m + 2] {
                    let ny = top[m + 1].min(z - 1).saturating_sub(x);
                    BigUint::from(ny) * &n[m + 2][z]
                } else {
                    BigUint::zero()
                };
                // P(G = g | x) = weight / n[m][x]; bad if 2 * weight * den < num * n[m][x].
                if BigUint::from(2u32) * &weight * den < num * &n[m][x] {
                    is_bad = true;
                    break;
                }
            }
            if is_bad {
                if c[m] - x <= 3 {
                    bad_near += &w;
                } else {
                    bad_far += &w;
                }
                bad += w;
            }
        }
        let b = ppm(&bad, &total);
        worst_bad_ppm = worst_bad_ppm.max(b);
        sum_bad_ppm += b;
        sites += 1;
    }
    json!({"t": t, "k": k, "survivor_words_in_class": total.to_string(),
        "ppm_slack_at_most_s0_somewhere_in_middle_third": barrier,
        "middle_third_even_sites": sites,
        "ppm_mass_of_states_with_local_gap_law_off_by_factor_2_max_over_sites": worst_bad_ppm,
        "ppm_same_mean_over_sites_rounded_down": sum_bad_ppm / sites.max(1),
        "off_law_mass_mean_over_sites_at_slack_at_most_3_parts_per_billion": ppb(&bad_near, &(&total * BigUint::from(sites.max(1)))),
        "off_law_mass_mean_over_sites_at_slack_at_least_4_parts_per_billion": ppb(&bad_far, &(&total * BigUint::from(sites.max(1))))})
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

fn self_test() {
    // 1/3 = ...0101011 in the 2-adic integers: digits alternate from position 2 up.
    let m = 40;
    let modulus = BigUint::one() << m;
    let inv3 = BigUint::from(3u32).modpow(&((BigUint::one() << (m - 2)) - 1u32), &modulus);
    for i in 2..m - 1 {
        assert_ne!(inv3.bit(i as u64), inv3.bit(i as u64 + 1));
    }
    assert_eq!(log2_floor(&BigInt::from(8)), 3);
    assert_eq!(log2_floor(&BigInt::from(7)), 2);
    // A known run: 1/9 = ...000111000111001 has runs of length 3.
    let inv9 = (&inv3 * &inv3) % &modulus;
    assert_eq!(&inv9 % BigUint::from(1u32 << 15), BigUint::from(0b000111000111001u32));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    self_test();
    let quick = QUICK.load(Ordering::Relaxed);
    let (hs, n_max, m, dmax): (&[u64], usize, usize, usize) = if quick { (&QUICK_HS, QUICK_N, QUICK_M, QUICK_DMAX) } else { (&HS, N, M, DMAX) };
    let per_h = parallel_indexed(hs.len(), |i| check_h(hs[i], n_max, m, dmax));
    let kmin: Vec<u32> = (0..=400usize).map(|s| {
        let (mut k, mut p3, p2) = (0u32, BigUint::one(), BigUint::one() << s);
        while p3 <= p2 {
            p3 *= 3u32;
            k += 1;
        }
        k
    }).collect();
    let walk_t: &[usize] = if quick { &QUICK_WALK_T } else { &WALK_T };
    let walk = parallel_indexed(walk_t.len(), |i| walk_laws(walk_t[i], &kmin));
    let total = |key: &str| per_h.iter().map(|v| v[key].as_u64().unwrap()).sum::<u64>();
    let checks = json!({"grid": {"h": hs, "columns_n_up_to": n_max, "digits": m, "lemma_4_column_distance_up_to": dmax},
        "totals": {"runs_checked": total("runs_checked"), "lineages": total("lineages_with_both_ends_inside"),
            "lemma_4_pairs": total("lemma_4_pairs_of_different_lineages_with_positive_overlap"),
            "overlapping_pairs_in_one_lineage": total("overlapping_pairs_in_one_lineage")},
        "per_h": per_h, "walk": walk});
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
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": checks["totals"],
        "certified_finite_claims": [
            "Lemmas 1 and 2 for every maximal run [a,b] with 0 <= a and b <= M-2 of the binary digits of h 3^(-n), for the listed odd h and 1 <= n <= N",
            "Lemma 3: for every run, digits a+2..b of the previous column equal the run digit; every run with 3 | q has a successor run in the next column with number q/3 and the same top; every run with 3 not dividing q is followed by alternating digits on [a+1,b] and, where the second next column is computed, by a column without four equal consecutive digits on [a+1,b]; chains of successors end inside the grid only where 3 does not divide q; and the width inequality (3.1) holds for every stretch that starts at the left end of a chain",
            "Lemma 4 for every pair of runs that overlap in depth, in columns at distance at most DMAX, and belong to different lineages: divisibility, size, and 2^(overlap+1) <= 3^(n2-n1) + 1",
            "For the listed lengths t and k = kmin(t), under the uniform measure on G_(t,k): the exact probability that the slack falls to s0 or below somewhere in the middle third, and the exact mass of middle-third states whose two-step gap law is off by a factor two from the free law (illustrations of (P1) and (P2), not proofs)"],
        "written_claims": ["Lemmas 1 to 4 in general; Theorem 5 and Corollary 6, which use the p-adic subspace theorem"],
        "external_dependencies": ["Schlickewei's p-adic subspace theorem (Theorem 5); the binary-continuation note for the setting"],
        "not_kernel_formalized": ["All of the above"],
        "not_proved": [
            "Decay of the survivor coefficients at every length: the probabilistic properties (P1) to (P3) of the note and the argument combining them are open",
            "Any effective form of Theorem 5",
            "Any statement about individual Collatz trajectories, cycles or divergence"],
        "commands": ["cargo run --release --locked --bin verify-digit-run-lineages"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": checks["totals"], "conjecture_status": "unresolved"})));
}
