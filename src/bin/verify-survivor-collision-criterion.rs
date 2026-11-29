//! Exact finite support for docs/SURVIVOR-COLLISION-CRITERION.md.
//!
//! Rust only; there is no Python counterpart. Everything is integer
//! arithmetic: exhaustive enumeration of coefficient survivors with machine
//! integers and exact counts with big integers. The JSON output contains no
//! floating-point numbers.
//!
//! `--checks-only PATH` writes the finite checks to PATH without a manifest.
//! `--quick PATH` does the same on a reduced grid, as a smoke test.
//!
//! What is certified here is finite. The collision hypothesis of the note is
//! open, and nothing here proves it. No Collatz proof.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-collision-criterion.rs";
const DOC: &str = "docs/SURVIVOR-COLLISION-CRITERION.md";
const OUT: &str = "results/survivor-collision-criterion";

/// Lengths enumerated in full for the record.
const LENGTHS: [usize; 17] = [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36];
/// Lengths used by `--quick`.
const QUICK_LENGTHS: [usize; 2] = [14, 18];
/// Lengths at which every ordered pair of survivors in a class is compared.
const PAIR_LENGTHS: [usize; 4] = [10, 12, 14, 16];
const QUICK_PAIR_LENGTHS: [usize; 2] = [10, 12];
/// Pairs (t, k) with 3^k > 2^t for the periodic family of Proposition 7.
const PERIODIC: [(usize, usize); 16] = [(3, 2), (5, 4), (8, 6), (9, 6), (11, 7), (14, 9), (16, 11), (16, 12), (17, 11), (19, 12), (22, 14), (24, 16), (25, 16), (27, 18), (28, 18), (30, 19)];
const QUICK_PERIODIC: [(usize, usize); 4] = [(3, 2), (5, 4), (11, 7), (16, 11)];
/// Pairs (t, L) for the statistics over every odd additive constant modulo 2^(t+L).
const CONSTANTS: [(usize, usize); 4] = [(10, 8), (10, 12), (12, 12), (14, 10)];
const QUICK_CONSTANTS: [(usize, usize); 1] = [(8, 8)];
/// Pairs (t, k) with 2^(t-1) < 3^k < 2^t for the constants 2^t - 3^k of Proposition 13.
const BELOW: [(usize, usize); 5] = [(8, 5), (13, 8), (16, 10), (21, 13), (27, 17)];
const QUICK_BELOW: [(usize, usize); 2] = [(8, 5), (13, 8)];
/// Exponents k for the constants D = 3^k of Proposition 8.
const POWERS: [usize; 7] = [2, 4, 7, 11, 12, 16, 19];
const QUICK_POWERS: [usize; 3] = [2, 4, 7];
/// Cases (t, L) for the lattice counts of Theorems 9 and 11.
const LATTICE: [(usize, usize); 2] = [(8, 6), (10, 8)];
const QUICK_LATTICE: [(usize, usize); 1] = [(6, 5)];
/// Lengths for the comparison of collision counts across constants.
const INHERIT: [usize; 2] = [12, 16];
const QUICK_INHERIT: [usize; 1] = [10];
/// Lengths t for the least L at which Theorem 9 improves on the sieve bound.
const THRESHOLD_T: [usize; 5] = [14, 20, 36, 100, 1000];
/// Continuation lengths for the direct counts under a periodic constant.
const FOREVER: [usize; 5] = [16, 64, 256, 1024, 4000];
/// Longest continuation followed beyond the horizon. Exceeding it aborts.
const CAP: usize = 4096;
/// Images are bucketed by their low BUCKET_BITS bits.
const BUCKET_BITS: usize = 6;
const BUCKETS: usize = 1 << BUCKET_BITS;
/// Known survivor counts, as a guard on the enumeration.
const CENSUS: [(usize, u64); 4] = [(16, 2114), (20, 27328), (24, 286581), (26, 1037374)];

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

// ---------------------------------------------------------------------------
// Exact tables
// ---------------------------------------------------------------------------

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

/// Survivor counts by the (length, ones) recursion. Returns the totals for
/// every length up to `max_s` and the class rows for lengths up to `keep`.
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

/// Number of words u of each length L <= lmax such that a survivor of length
/// t with k ones followed by u is a survivor. Index L.
fn continuation_counts(t: usize, k: usize, lmax: usize, kmin: &[u32]) -> Vec<u128> {
    let mut out = vec![1u128];
    let mut row = vec![0u128; lmax + 2];
    row[0] = 1;
    for j in 1..=lmax {
        let mut next = vec![0u128; lmax + 2];
        for m in 0..=j {
            if k + m >= kmin[t + j] as usize {
                next[m] = row[m] + if m > 0 { row[m - 1] } else { 0 };
            }
        }
        out.push(next.iter().sum());
        row = next;
    }
    out
}

fn pow3_u64() -> Vec<u64> {
    let mut v = vec![1u64];
    while let Some(x) = v.last().unwrap().checked_mul(3) {
        v.push(x);
    }
    v
}

fn isqrt_ceil(x: &BigUint) -> BigUint {
    let r = x.sqrt();
    if &r * &r == *x { r } else { r + 1u32 }
}

// ---------------------------------------------------------------------------
// Small lengths: words, starts and images, and all pairs
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct Full {
    /// Letter i is bit i.
    word: u64,
    k: usize,
    start: u64,
    image: u128,
}

fn enumerate_full(t: usize, kmin: &[u32]) -> Vec<Full> {
    let p3: Vec<u128> = (0..=t as u32 + 1).map(|i| 3u128.pow(i)).collect();
    let mut out = Vec::new();
    let mut stack = vec![(0usize, Full { word: 0, k: 0, start: 0, image: 0 })];
    while let Some((s, f)) = stack.pop() {
        if s == t {
            out.push(f);
            continue;
        }
        for lift in 0..2u64 {
            let x = f.image + lift as u128 * p3[f.k];
            let start = f.start + (lift << s);
            let (k, image, bit) = if x & 1 == 1 { (f.k + 1, (3 * x + 1) / 2, 1u64) } else { (f.k, x / 2, 0) };
            if k >= kmin[s + 1] as usize {
                stack.push((s + 1, Full { word: f.word | (bit << s), k, start, image }));
            }
        }
    }
    out
}

/// c of the word made of letters lo..hi of `word`, read as a word of its own.
fn offset(word: u64, lo: usize, hi: usize) -> BigInt {
    let ones: Vec<usize> = (lo..hi).filter(|&i| word >> i & 1 == 1).map(|i| i - lo).collect();
    let k = ones.len();
    let mut c = BigInt::zero();
    for (i, tau) in ones.iter().enumerate() {
        c += BigInt::from(3u32).pow((k - 1 - i) as u32) << *tau;
    }
    c
}

fn ones_between(word: u64, lo: usize, hi: usize) -> usize {
    (lo..hi).filter(|&i| word >> i & 1 == 1).count()
}

fn check_structure(kmin: &[u32]) -> Value {
    let lengths: &[usize] = if QUICK.load(Ordering::Relaxed) { &QUICK_PAIR_LENGTHS } else { &PAIR_LENGTHS };
    let mut rows = Vec::new();
    for &t in lengths {
        let all = enumerate_full(t, kmin);
        // Lemma 1: the image formula, the size of the offset and the ceiling form.
        for f in &all {
            let c = offset(f.word, 0, t);
            let p3k = BigInt::from(3u32).pow(f.k as u32);
            assert_eq!(&p3k * BigInt::from(f.start) + &c, BigInt::from(f.image) << t, "image formula");
            assert!(c.is_positive() && &c * 3 < &p3k * f.k, "offset size");
            let prod: BigInt = &p3k * BigInt::from(f.start);
            let ceil: BigInt = (&prod + (BigInt::one() << t) - 1) >> t;
            let j = BigInt::from(f.image) - ceil;
            assert!(!j.is_negative() && (&j * 3) << t < &p3k * f.k, "ceiling form");
            assert!(BigInt::from(f.image) < p3k, "image range");
        }
        let mut classes: Vec<Vec<Full>> = vec![Vec::new(); t + 1];
        for f in &all {
            classes[f.k].push(f.clone());
        }
        let results = parallel_indexed(t + 1, |k| {
            let class = &classes[k];
            let n = class.len();
            if n < 2 {
                return (0u64, 0u64, 0u64, 0u64, 1u64);
            }
            // Lemma 2: fibres of the image map.
            let mut images: Vec<u128> = class.iter().map(|f| f.image).collect();
            images.sort_unstable();
            let mut fibre = 1u64;
            let mut run = 1u64;
            for i in 1..n {
                run = if images[i] == images[i - 1] { run + 1 } else { 1 };
                fibre = fibre.max(run);
            }
            assert!(fibre <= k.div_ceil(3) as u64, "fibre bound");
            let p3k = BigInt::from(3u32).pow(k as u32);
            // The largest L with 2^L < 4 * 3^k.
            let four_p3k: BigInt = &p3k * 4;
            let lmax = four_p3k.bits() as usize - 1;
            let (mut pairs, mut criterion, mut rigid, mut rigid_collisions) = (0u64, 0u64, 0u64, 0u64);
            for a in 0..n {
                for b in 0..n {
                    if a == b {
                        continue;
                    }
                    let (f, g) = (&class[a], &class[b]);
                    let diff = f.word ^ g.word;
                    let p = diff.trailing_zeros() as usize;
                    let z = (diff << (64 - t)).leading_zeros() as usize;
                    let common = if f.image == g.image { usize::MAX } else { (f.image ^ g.image).trailing_zeros() as usize };
                    let delta = (BigInt::from(g.start) - BigInt::from(f.start)) >> p;
                    let q = offset(f.word, p, t) - offset(g.word, p, t);
                    let lhs: BigInt = &p3k * &delta - &q;
                    let lhs_val = if lhs.is_zero() { usize::MAX } else { lhs.trailing_zeros().unwrap() as usize };
                    let n_out = ones_between(f.word, 0, t - z);
                    let m1 = ones_between(f.word, p, t - z);
                    let p3n = BigInt::from(3u32).pow(n_out as u32);
                    let q_mid = offset(f.word, p, t - z) - offset(g.word, p, t - z);
                    pairs += 1;
                    for l in 1..=lmax {
                        let collide = common >= l;
                        // Proposition 3: collision if and only if 2^(s+L) divides 3^k delta - q.
                        assert_eq!(collide, lhs_val >= t - p + l, "collision criterion");
                        criterion += 1;
                        // Proposition 4: pairs with a long common suffix.
                        if p3n <= BigInt::one() << (l - 1) {
                            rigid += 1;
                            if collide {
                                rigid_collisions += 1;
                                assert_eq!(&p3n * &delta, q_mid, "rigid equality");
                                let lhs: BigInt = delta.abs() * 3 << p;
                                assert!(!delta.is_zero() && lhs < BigInt::from(m1), "rigid range");
                            }
                            if m1 <= 3usize << p {
                                assert!(!collide, "rigid pair collides");
                            }
                        }
                    }
                }
            }
            (pairs, criterion, rigid, rigid_collisions, fibre)
        });
        let sum = |i: usize| -> u64 {
            results.iter().map(|r| [r.0, r.1, r.2, r.3][i]).sum()
        };
        rows.push(json!({"t": t, "survivors": all.len(), "ordered_pairs": sum(0), "criterion_checks": sum(1),
            "rigid_cases": sum(2), "rigid_collisions": sum(3),
            "largest_fibre": results.iter().map(|r| r.4).max().unwrap()}));
    }
    json!({"rows": rows,
        "checked": ["image formula, offset size, ceiling form and image range for every survivor",
            "fibres of the image map on a class have at most ceil(k/3) elements",
            "collision modulo 2^L is equivalent to 2^(t-p+L) dividing 3^k delta - q, for every ordered pair in a class and every L with 2^L < 4*3^k",
            "pairs with a common suffix and 3^n <= 2^(L-1) collide only under the stated equality, and never when m1 <= 3*2^p"]})
}

// ---------------------------------------------------------------------------
// Full enumeration of images, bucketed by class and low bits
// ---------------------------------------------------------------------------

/// Bit-reversed images of the survivors of length t, by class and by the low
/// BUCKET_BITS bits of the image. Each bucket is sorted, so that images
/// agreeing in their low bits are adjacent.
fn enumerate_images(t: usize, kmin: &[u32]) -> Vec<Vec<Vec<u64>>> {
    let p3 = pow3_u64();
    assert!(t + 1 < p3.len() && 2 * (p3[t] as u128) * 3 + 1 < u64::MAX as u128, "images fit a word");
    let split = t.min(14);
    // (s, k, image)
    let mut prefixes = Vec::new();
    let mut stack = vec![(0usize, 0usize, 0u64)];
    let children = |s: usize, k: usize, v: u64, out: &mut Vec<(usize, usize, u64)>| {
        let other = v + p3[k];
        let (even, odd) = if v & 1 == 0 { (v, other) } else { (other, v) };
        if k >= kmin[s + 1] as usize {
            out.push((s + 1, k, even / 2));
        }
        out.push((s + 1, k + 1, (3 * odd + 1) / 2));
    };
    while let Some((s, k, v)) = stack.pop() {
        if s == split {
            prefixes.push((s, k, v));
        } else {
            children(s, k, v, &mut stack);
        }
    }
    let global: Vec<Mutex<Vec<u64>>> = (0..(t + 1) * BUCKETS).map(|_| Mutex::new(Vec::new())).collect();
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads() {
            scope.spawn(|| {
                let mut local: Vec<Vec<u64>> = vec![Vec::new(); (t + 1) * BUCKETS];
                let mut stack = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= prefixes.len() {
                        break;
                    }
                    stack.push(prefixes[i]);
                    while let Some((s, k, v)) = stack.pop() {
                        if s == t {
                            let slot = k * BUCKETS + (v as usize & (BUCKETS - 1));
                            local[slot].push(v.reverse_bits());
                            if local[slot].len() >= 4096 {
                                global[slot].lock().unwrap().extend_from_slice(&local[slot]);
                                local[slot].clear();
                            }
                        } else {
                            children(s, k, v, &mut stack);
                        }
                    }
                }
                for (slot, buf) in local.iter().enumerate() {
                    if !buf.is_empty() {
                        global[slot].lock().unwrap().extend_from_slice(buf);
                    }
                }
            });
        }
    });
    let flat: Vec<Vec<u64>> = global.into_iter().map(|m| m.into_inner().unwrap()).collect();
    let sorted = {
        let cells: Vec<Mutex<Vec<u64>>> = flat.into_iter().map(Mutex::new).collect();
        parallel_indexed(cells.len(), |i| {
            let mut v = std::mem::take(&mut *cells[i].lock().unwrap());
            v.sort_unstable();
            v.shrink_to_fit();
            v
        })
    };
    let mut out: Vec<Vec<Vec<u64>>> = Vec::with_capacity(t + 1);
    let mut it = sorted.into_iter();
    for _ in 0..=t {
        out.push((0..BUCKETS).map(|_| it.next().unwrap()).collect());
    }
    out
}

/// For a sorted bucket of bit-reversed images, hist[m] is the number of
/// unordered pairs whose images agree in exactly their m lowest bits
/// (index 64: equal images).
fn pair_histogram(bucket: &[u64]) -> [u128; 65] {
    let mut hist = [0u128; 65];
    let n = bucket.len();
    if n < 2 {
        return hist;
    }
    let c: Vec<u8> = (0..n - 1).map(|i| (bucket[i] ^ bucket[i + 1]).leading_zeros() as u8).collect();
    // For each gap i, the number of index ranges in which c[i] is the leftmost minimum.
    let m = c.len();
    let mut left = vec![0usize; m];
    let mut stack: Vec<usize> = Vec::new();
    for i in 0..m {
        while let Some(&j) = stack.last() {
            if c[j] >= c[i] { stack.pop(); } else { break; }
        }
        left[i] = stack.last().map_or(i + 1, |&j| i - j);
        stack.push(i);
    }
    stack.clear();
    for i in (0..m).rev() {
        while let Some(&j) = stack.last() {
            if c[j] > c[i] { stack.pop(); } else { break; }
        }
        let right = stack.last().map_or(m - i, |&j| j - i);
        hist[c[i] as usize] += left[i] as u128 * right as u128;
        stack.push(i);
    }
    hist
}

/// Exit times beyond the horizon: hist[j] is the number of images in the
/// bucket whose continuation leaves the survivor set at step t+j exactly.
fn exit_histogram(bucket: &[u64], t: usize, k: usize, kmin: &[u32]) -> Vec<u64> {
    let mut hist = vec![0u64; 64];
    for &rev in bucket {
        let mut x = rev.reverse_bits() as u128;
        let mut ones = k as u32;
        let mut j = 0usize;
        loop {
            j += 1;
            assert!(j <= CAP && x < 1u128 << 120, "continuation exceeds the cap");
            if x & 1 == 1 {
                ones += 1;
                x = (3 * x + 1) / 2;
            } else {
                x /= 2;
            }
            if ones < kmin[t + j] {
                break;
            }
        }
        if j >= hist.len() {
            hist.resize(j + 1, 0);
        }
        hist[j] += 1;
    }
    hist
}

fn ppm(num: &BigUint, den: &BigUint) -> u64 {
    (num * 1_000_000u32 / den).to_u64().unwrap()
}

fn ppm_ceil(num: &BigUint, den: &BigUint) -> u64 {
    ((num * 1_000_000u32 + den - 1u32) / den).to_u64().unwrap()
}

/// The survivors of length t whose (class, image) is listed, with their
/// words and least starts. A second pass over the survivor tree.
fn collect_words(t: usize, kmin: &[u32], targets: &HashSet<(usize, u64)>) -> Vec<Full> {
    let p3 = pow3_u64();
    let split = t.min(14);
    // (s, k, image, start, word)
    type State = (usize, usize, u64, u64, u64);
    let children = |st: State, out: &mut Vec<State>| {
        let (s, k, v, start, word) = st;
        let other = v + p3[k];
        let lifted = start + (1u64 << s);
        let (even, even_start, odd, odd_start) = if v & 1 == 0 { (v, start, other, lifted) } else { (other, lifted, v, start) };
        if k >= kmin[s + 1] as usize {
            out.push((s + 1, k, even / 2, even_start, word));
        }
        out.push((s + 1, k + 1, (3 * odd + 1) / 2, odd_start, word | 1u64 << s));
    };
    let mut prefixes: Vec<State> = Vec::new();
    let mut stack: Vec<State> = vec![(0, 0, 0, 0, 0)];
    while let Some(st) = stack.pop() {
        if st.0 == split {
            prefixes.push(st);
        } else {
            children(st, &mut stack);
        }
    }
    let found: Mutex<Vec<Full>> = Mutex::new(Vec::new());
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads() {
            scope.spawn(|| {
                let mut local = Vec::new();
                let mut stack: Vec<State> = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= prefixes.len() {
                        break;
                    }
                    stack.push(prefixes[i]);
                    while let Some(st) = stack.pop() {
                        if st.0 == t {
                            if targets.contains(&(st.1, st.2)) {
                                local.push(Full { word: st.4, k: st.1, start: st.3, image: st.2 as u128 });
                            }
                        } else {
                            children(st, &mut stack);
                        }
                    }
                }
                found.lock().unwrap().extend(local);
            });
        }
    });
    let mut out = found.into_inner().unwrap();
    out.sort_unstable_by_key(|f| (f.k, f.image, f.start));
    out
}

/// Word-level check of every ordered pair of distinct survivors with equal
/// images: the identity behind Lemma 2 and the conclusion of Proposition 4
/// for every common suffix.
fn check_equal_images(t: usize, found: &[Full]) -> Value {
    let (mut pairs, mut suffix_checks, mut fibre) = (0u64, 0u64, 1usize);
    let mut gaps: Vec<u64> = Vec::new();
    let mut prefixes: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < found.len() {
        let mut j = i + 1;
        while j < found.len() && found[j].k == found[i].k && found[j].image == found[i].image {
            j += 1;
        }
        let group = &found[i..j];
        let k = group[0].k;
        assert!(group.len() >= 2 && group.len() <= k.div_ceil(3), "fibre size");
        fibre = fibre.max(group.len());
        let p3k = BigInt::from(3u32).pow(k as u32);
        for f in group {
            for g in group {
                if f.start == g.start {
                    assert_eq!(f.word, g.word, "distinct words have distinct starts");
                    continue;
                }
                pairs += 1;
                let gap = BigInt::from(g.start) - BigInt::from(f.start);
                // Equal images: 3^k (N' - N) = c_w - c_w'.
                assert_eq!(&p3k * &gap, offset(f.word, 0, t) - offset(g.word, 0, t), "fibre identity");
                assert!(gap.abs() * 3 < BigInt::from(k), "starts in one fibre are close");
                let diff = f.word ^ g.word;
                let p = diff.trailing_zeros() as usize;
                let z_max = (diff << (64 - t)).leading_zeros() as usize;
                assert!(p >= 1, "common prefix");
                assert!((&gap % (BigInt::one() << p)).is_zero(), "starts agree modulo 2^p");
                let delta: BigInt = &gap >> p;
                assert!(!(&delta % BigInt::from(2)).is_zero(), "delta is odd");
                for z in 0..=z_max {
                    let n_out = ones_between(f.word, 0, t - z);
                    let m1 = ones_between(f.word, p, t - z);
                    let q_mid = offset(f.word, p, t - z) - offset(g.word, p, t - z);
                    assert_eq!(BigInt::from(3u32).pow(n_out as u32) * &delta, q_mid, "rigid equality");
                    let lhs: BigInt = delta.abs() * 3 << p;
                    assert!(lhs < BigInt::from(m1), "rigid range");
                    suffix_checks += 1;
                }
                let g_abs = gap.abs().to_u64().unwrap();
                if !gaps.contains(&g_abs) { gaps.push(g_abs); }
                if !prefixes.contains(&p) { prefixes.push(p); }
            }
        }
        i = j;
    }
    gaps.sort_unstable();
    prefixes.sort_unstable();
    json!({"ordered_pairs": pairs, "suffix_checks": suffix_checks, "largest_fibre": fibre,
        "differences_of_starts": gaps, "common_prefix_lengths": prefixes})
}

fn check_length(t: usize, kmin: &[u32], totals: &[BigUint], rows: &[Vec<BigUint>]) -> Value {
    let images = enumerate_images(t, kmin);
    let class_size: Vec<u64> = images.iter().map(|b| b.iter().map(|x| x.len() as u64).sum()).collect();
    let total: u64 = class_size.iter().sum();
    assert_eq!(BigUint::from(total), totals[t], "survivor count at length {t}");
    for k in 0..=t {
        assert_eq!(BigUint::from(class_size[k]), rows[t][k], "class count");
    }
    for (len, count) in CENSUS {
        if len == t {
            assert_eq!(total, count, "census");
        }
    }
    // Pair histograms and exit histograms, bucket by bucket.
    let jobs: Vec<(usize, usize)> = (0..=t).flat_map(|k| (0..BUCKETS).map(move |b| (k, b))).filter(|&(k, b)| !images[k][b].is_empty()).collect();
    let done = parallel_indexed(jobs.len(), |i| {
        let (k, b) = jobs[i];
        (pair_histogram(&images[k][b]), exit_histogram(&images[k][b], t, k, kmin))
    });
    let mut pair_hist = vec![[0u128; 65]; t + 1];
    let mut exit_hist: Vec<Vec<u64>> = vec![Vec::new(); t + 1];
    for (i, (ph, eh)) in done.into_iter().enumerate() {
        let k = jobs[i].0;
        for m in 0..65 {
            pair_hist[k][m] += ph[m];
        }
        if exit_hist[k].len() < eh.len() {
            exit_hist[k].resize(eh.len(), 0);
        }
        for (j, x) in eh.iter().enumerate() {
            exit_hist[k][j] += x;
        }
    }
    let max_exit = exit_hist.iter().filter_map(|h| h.iter().rposition(|&x| x > 0)).max().unwrap();
    // survive[k][L]: members of the class that survive L further steps.
    let survive: Vec<Vec<u64>> = exit_hist.iter().map(|h| {
        let mut out = vec![0u64; max_exit + 1];
        let mut acc = 0u64;
        for l in (0..=max_exit).rev() {
            out[l] = acc;
            if l < h.len() {
                acc += h[l];
            }
        }
        out
    }).collect();
    let m_total = |l: usize| -> u64 { if l > max_exit { 0 } else { survive.iter().map(|s| s[l]).sum() } };
    assert_eq!(m_total(0), total);

    let p3 = pow3_u64();
    let mut class_rows = Vec::new();
    let mut worst_ppm = 0u64;
    let mut least_ppm = u64::MAX;
    // The same over the classes that carry at least a tenth of the survivors.
    let mut worst_large = 0u64;
    let mut least_large = u64::MAX;
    // The largest ratio over every class, with the class and the modulus.
    let mut worst_any = (0u64, 0usize, 0u64, 0usize);
    // An upper bound, rounded up, for the ratio over every class and every L >= 1.
    let mut bound_every = 0u64;
    let mut equal_total = 0u128;
    let mut equal_rows = Vec::new();
    let mut targets: HashSet<(usize, u64)> = HashSet::new();
    let mut cs_checks = 0u64;
    // bound[L] and random[L]: the Cauchy-Schwarz bound with the exact collision
    // counts, and the same with the collision count of the hypothesis at P = 1.
    let l_table = (p3[t] as u128 * 4).ilog2() as usize + 2;
    let mut bound = vec![BigUint::zero(); l_table + 1];
    let mut random = vec![BigUint::zero(); l_table + 1];
    for k in 0..=t {
        let n = class_size[k];
        if n == 0 {
            continue;
        }
        let nb = BigUint::from(n);
        // Collisions C(L) = n + 2 * (unordered pairs agreeing in at least L low bits).
        let collisions = |l: usize| -> BigUint {
            let pairs: u128 = if l <= BUCKET_BITS {
                let mut by_residue = vec![0u128; 1 << l];
                for b in 0..BUCKETS {
                    by_residue[b & ((1 << l) - 1)] += images[k][b].len() as u128;
                }
                by_residue.iter().map(|&s| s * s.saturating_sub(1) / 2).sum()
            } else {
                (l.min(64)..=64).map(|m| pair_hist[k][m]).sum()
            };
            BigUint::from(n) + BigUint::from(pairs) * 2u32
        };
        let lmax = (p3[k] as u128 * 4).ilog2() as usize;
        let cont = continuation_counts(t, k, l_table, kmin);
        // Ordered pairs of distinct words with equal images. By Lemma 2 a
        // fibre has at most ceil(k/3) words.
        let equal = pair_hist[k][64] * 2;
        assert!(BigUint::from(equal) <= BigUint::from((k.div_ceil(3) as u64).saturating_sub(1)) * &nb, "fibre total");
        if equal > 0 {
            equal_total += equal;
            equal_rows.push(json!([k, equal.to_string()]));
            for b in 0..BUCKETS {
                for w in images[k][b].windows(2) {
                    if w[0] == w[1] {
                        targets.insert((k, w[0].reverse_bits()));
                    }
                }
            }
        }
        let (mut max_ratio, mut max_at, mut min_ratio, mut min_at) = (0u64, 0usize, u64::MAX, 0usize);
        let mut bound_all = 0u64;
        let mut samples = Vec::new();
        // Every modulus 2^L with 1 <= L <= 64.
        for l in 1..=64usize {
            let c = collisions(l);
            // Lemma 2: C(L) <= ceil(k/3) * ceil(3^k / 2^L) * n.
            let cells = (p3[k] as u128).div_ceil(1u128 << l);
            assert!(c <= BigUint::from(k.div_ceil(3) as u64) * BigUint::from(cells) * &nb, "unconditional collision bound");
            if l > lmax {
                // Images lie below 3^k < 2^L, so only equal images collide.
                assert_eq!(c, &nb + BigUint::from(equal), "collisions beyond 3^k");
            }
            let den = &nb * &nb + (&nb << l);
            let r = ppm(&(&c << l), &den);
            bound_all = bound_all.max(ppm_ceil(&(&c << l), &den));
            if r > max_ratio { max_ratio = r; max_at = l; }
            if r < min_ratio { min_ratio = r; min_at = l; }
            if l <= lmax && (l % 4 == 0 || l == lmax) {
                samples.push(json!([l, c.to_string(), r]));
            }
        }
        // For L > 64 the count is n + equal and the random value exceeds n.
        bound_all = bound_all.max(ppm_ceil(&(&nb + BigUint::from(equal)), &nb));
        bound_every = bound_every.max(bound_all);
        for l in 1..=l_table {
            let c = collisions(l);
            // Cauchy-Schwarz: (class members surviving L steps)^2 <= |A| * C(L).
            let mk = if l <= max_exit { survive[k][l] } else { 0 };
            let a = BigUint::from(cont[l]);
            assert!(BigUint::from(mk) * BigUint::from(mk) <= &a * &c, "Cauchy-Schwarz");
            cs_checks += 1;
            bound[l] += isqrt_ceil(&(&a * &c));
            // ceil(sqrt(|A| (n^2/2^L + n))) = ceil(sqrt(ceil(|A| n (n + 2^L) / 2^L))).
            let x: BigUint = (&a * &nb * (&nb + (BigUint::one() << l)) + (BigUint::one() << l) - 1u32) >> l;
            random[l] += isqrt_ceil(&x);
        }
        if max_ratio > worst_any.0 {
            worst_any = (max_ratio, k, n, max_at);
        }
        if n * 10 >= total {
            worst_large = worst_large.max(max_ratio);
            least_large = least_large.min(min_ratio);
        }
        if n * 200 >= total {
            worst_ppm = worst_ppm.max(max_ratio);
            least_ppm = least_ppm.min(min_ratio);
            class_rows.push(json!({"k": k, "size": n, "share_ppm": ppm(&nb, &BigUint::from(total)),
                "largest_L": lmax, "max_ratio_ppm": max_ratio, "max_at_L": max_at,
                "min_ratio_ppm": min_ratio, "min_at_L": min_at,
                "ratio_bound_every_L_ppm": bound_all,
                "equal_image_pairs": equal.to_string(),
                "samples_L_collisions_ratio_ppm": samples}));
        }
    }
    // Word-level check of the pairs with equal images.
    let equal_check = if targets.is_empty() {
        json!({"ordered_pairs": 0})
    } else {
        let found = collect_words(t, kmin, &targets);
        let res = check_equal_images(t, &found);
        assert_eq!(res["ordered_pairs"].as_u64().unwrap() as u128, equal_total, "equal images, two enumerations");
        res
    };
    // Identity sum_k #G_(t,k) |A_(t,k)(L)| = #G_(t+L).
    for l in [1usize, 2, 5, 13, 34] {
        let mut s = BigUint::zero();
        for k in 0..=t {
            if class_size[k] > 0 {
                s += BigUint::from(class_size[k]) * BigUint::from(continuation_counts(t, k, l, kmin)[l]);
            }
        }
        assert_eq!(s, totals[t + l], "continuation identity");
    }
    // Starts below 2^t that survive L further steps, against #G_(t+L) / 2^L.
    let mut horizon = Vec::new();
    let mut l = 1usize;
    while l <= max_exit && m_total(l) > 0 {
        let m = m_total(l);
        let predicted = ppm(&(BigUint::from(m) << l), &totals[t + l]);
        let mut row = json!({"L": l, "starts": m, "times_2^L_over_G_(t+L)_ppm": predicted,
            "share_of_survivors_ppm": ppm(&BigUint::from(m), &BigUint::from(total))});
        if l <= l_table {
            row["cauchy_schwarz_bound"] = Value::from(bound[l].to_string());
            row["bound_under_hypothesis_P1"] = Value::from(random[l].to_string());
        }
        horizon.push(row);
        l = if l < 16 { l * 2 } else if l < 96 { l + 16 } else { l + 64 };
    }
    // The length L nearest to gamma t, gamma = 0.95, where the two terms balance.
    let lg = (19 * t + 10) / 20;
    let at_balance = json!({"L": lg, "starts": m_total(lg), "survivors": total,
        "cauchy_schwarz_bound": bound[lg].to_string(), "bound_under_hypothesis_P1": random[lg].to_string(),
        "predicted_G_(t+L)_over_2^L_floor": (&totals[t + lg] >> lg).to_string()});
    // The bound (4.1) with the exact collision counts, for every L in the table.
    let best = (1..=l_table).min_by(|&a, &b| bound[a].cmp(&bound[b])).unwrap();
    let below: Vec<usize> = (1..=l_table).filter(|&l| bound[l] < BigUint::from(total)).collect();
    let cs_rows: Vec<Value> = (1..=l_table).map(|l| json!([l, bound[l].to_string(), random[l].to_string(), m_total(l)])).collect();
    json!({"t": t, "survivors": total, "classes": class_rows, "worst_ratio_ppm": worst_ppm, "least_ratio_ppm": least_ppm,
        "worst_ratio_large_classes_ppm": worst_large, "least_ratio_large_classes_ppm": least_large,
        "worst_ratio_any_class": {"ratio_ppm": worst_any.0, "k": worst_any.1, "size": worst_any.2, "L": worst_any.3},
        "ratio_bound_every_class_every_L_ppm": bound_every,
        "equal_image_ordered_pairs": equal_total.to_string(), "equal_image_pairs_by_class": equal_rows,
        "equal_image_check": equal_check,
        "cauchy_schwarz_checks": cs_checks, "longest_survival_beyond_horizon": max_exit - 1,
        "cauchy_schwarz_every_L": {"columns": ["L", "bound", "bound_under_hypothesis_P1", "starts"], "rows": cs_rows,
            "smallest_at_L": best, "smallest": bound[best].to_string(), "below_survivor_count_for_L": below},
        "beyond_horizon": horizon, "at_L_near_0.95t": at_balance})
}

/// |A_(t,k)(L)| for every k at once, by the backward recursion. Index k.
fn continuation_counts_all(t: usize, l: usize, kmin: &[u32]) -> Vec<BigUint> {
    let top = t + l;
    let mut row: Vec<BigUint> = (0..=top + 1).map(|k| if k <= top && k >= kmin[top] as usize { BigUint::one() } else { BigUint::zero() }).collect();
    for j in (0..l).rev() {
        let lo = kmin[t + j] as usize;
        for k in 0..=t + j {
            row[k] = if k >= lo { &row[k] + &row[k + 1] } else { BigUint::zero() };
        }
        row[t + j + 1] = BigUint::zero();
    }
    row.truncate(t + 1);
    row
}

/// What the collision hypothesis with constant one would give at large
/// lengths: sum over classes of ceil(sqrt(|A| (n^2 / 2^L + n))), against the
/// number of survivors. Exact integers; no enumeration is involved.
fn check_conditional_sizes(kmin_small: &[u32]) -> Value {
    let quick = QUICK.load(Ordering::Relaxed);
    let lengths: &[usize] = if quick { &[64, 256] } else { &[64, 128, 256, 512, 1024, 2048, 4096] };
    let t_max = *lengths.iter().max().unwrap();
    let kmin_big;
    let kmin: &[u32] = if kmin_small.len() > 2 * t_max + 8 { kmin_small } else { kmin_big = kmin_table(2 * t_max + 8); &kmin_big };
    let (totals, rows) = survivor_counts(2 * t_max, t_max, kmin);
    // Twentieths of t: L = floor(c t / 20).
    let fractions = [10usize, 14, 16, 18, 19, 20];
    let jobs: Vec<(usize, usize)> = lengths.iter().flat_map(|&t| fractions.iter().map(move |&c| (t, c * t / 20))).collect();
    let done = parallel_indexed(jobs.len(), |i| {
        let (t, l) = jobs[i];
        let cont = continuation_counts_all(t, l, kmin);
        let mut identity = BigUint::zero();
        let mut bound = BigUint::zero();
        for k in 0..=t {
            let n = &rows[t][k];
            if n.is_zero() {
                continue;
            }
            identity += n * &cont[k];
            let x: BigUint = (&cont[k] * n * (n + (BigUint::one() << l)) + (BigUint::one() << l) - 1u32) >> l;
            bound += isqrt_ceil(&x);
        }
        assert_eq!(identity, totals[t + l], "continuation identity at ({t}, {l})");
        bound
    });
    let sixteenths = |x: &BigUint| -> i64 { x.pow(16).bits() as i64 };
    let mut out = Vec::new();
    for (i, &(t, l)) in jobs.iter().enumerate() {
        let g = &totals[t];
        let predicted: BigUint = &totals[t + l] >> l;
        out.push(json!({"t": t, "L": l,
            "survivors_bits_x16": sixteenths(g),
            "bound_bits_x16": sixteenths(&done[i]),
            "saving_bits_x16": sixteenths(g) - sixteenths(&done[i]),
            "density_prediction_bits_x16": if predicted.is_zero() { 0 } else { sixteenths(&predicted) }}));
    }
    json!({"rows": out,
        "meaning": "bound = sum over classes of ceil(sqrt(|A_(t,k)(L)| (n^2/2^L + n))), n = #G_(t,k); bits_x16 is the bit length of the sixteenth power, so it is sixteen times the base-two logarithm up to one unit"})
}

/// For the map n -> n/2 (n even), (3n - d)/2 (n odd), d odd of either sign:
/// out[j] is the number of 0 <= n < 2^s whose parity word of length s + j is
/// a coefficient survivor, for j in 0..=cap. d = -1 is the map T itself.
fn survivors_under_constant(d: i128, s: usize, cap: usize, kmin: &[u32]) -> Vec<u64> {
    let chunks = 1usize << s.min(8);
    let per = (1u64 << s) / chunks as u64;
    let parts = parallel_indexed(chunks, |c| {
        // exits[j]: starts whose word of length s + j survives and whose word
        // of length s + j + 1 does not; index cap + 1: still alive at s + cap.
        let mut exits = vec![0u64; cap + 2];
        for n in c as u64 * per..(c as u64 + 1) * per {
            let mut x = n as i128;
            let mut ones = 0u32;
            let mut alive = 0usize;
            for len in 1..=s + cap {
                if x & 1 == 1 {
                    ones += 1;
                    x = (3 * x - d) / 2;
                } else {
                    x /= 2;
                }
                assert!(x.unsigned_abs() < 1u128 << 120, "orbit within range");
                if ones < kmin[len] {
                    break;
                }
                alive = len;
            }
            if alive >= s {
                exits[if alive == s + cap { cap + 1 } else { alive - s }] += 1;
            }
        }
        exits
    });
    let mut exits = vec![0u64; cap + 2];
    for part in parts {
        for (j, x) in part.iter().enumerate() {
            exits[j] += x;
        }
    }
    let mut out = vec![0u64; cap + 1];
    let mut acc = exits[cap + 1];
    out[cap] = acc;
    for j in (0..cap).rev() {
        acc += exits[j];
        out[j] = acc;
    }
    out
}

/// Statistics of M_D(t, L) over every odd constant D modulo 2^(t+L), where
/// M_D counts the starts below 2^t whose parity word of length t + L under
/// n -> n/2, (3n - D)/2 is a coefficient survivor. A start a has the word u
/// exactly when D = -a / N_u modulo 2^(t+L).
fn check_constants(kmin: &[u32], totals: &[BigUint], class_rows: &[Vec<BigUint>]) -> Value {
    let list: &[(usize, usize)] = if QUICK.load(Ordering::Relaxed) { &QUICK_CONSTANTS } else { &CONSTANTS };
    let mut rows = Vec::new();
    for &(t, l) in list {
        let top = t + l;
        assert!(top <= 26);
        let mask = (1u64 << top) - 1;
        let starts: Vec<u64> = enumerate_full(top, kmin).into_iter().map(|f| f.start).collect();
        assert_eq!(BigUint::from(starts.len()), totals[top], "survivor count");
        let slots = 1usize << (top - 1);
        let counts: Vec<std::sync::atomic::AtomicU32> = (0..slots).map(|_| std::sync::atomic::AtomicU32::new(0)).collect();
        parallel_indexed(starts.len(), |i| {
            let n = starts[i];
            assert_eq!(n & 1, 1, "survivor starts are odd");
            // Inverse of n modulo 2^64 by Newton's iteration.
            let mut inv = n;
            for _ in 0..6 {
                inv = inv.wrapping_mul(2u64.wrapping_sub(n.wrapping_mul(inv)));
            }
            assert_eq!(n.wrapping_mul(inv), 1);
            let neg = inv.wrapping_neg();
            let mut a = 1u64;
            while a < 1u64 << t {
                let d = a.wrapping_mul(neg) & mask;
                counts[(d >> 1) as usize].fetch_add(1, Ordering::Relaxed);
                a += 2;
            }
        });
        let counts: Vec<u32> = counts.into_iter().map(|c| c.into_inner()).collect();
        let (mut sum, mut squares, mut largest) = (0u128, 0u128, 0u32);
        for &c in &counts {
            sum += c as u128;
            squares += c as u128 * c as u128;
            largest = largest.max(c);
        }
        // The mean over the odd constants is #G_(t+L) / 2^L exactly.
        assert_eq!(sum, starts.len() as u128 * (1u128 << (t - 1)), "mean over the constants");
        // Direct counts for the two smallest constants, D = -1 (the map T) and D = 1.
        let at = |d: u64| counts[((d & mask) >> 1) as usize];
        let direct_t = survivors_under_constant(-1, t, l, kmin)[l];
        let direct_minus = survivors_under_constant(1, t, l, kmin)[l];
        assert_eq!(at(mask) as u64, direct_t, "D = -1 against direct iteration");
        assert_eq!(at(1) as u64, direct_minus, "D = 1 against direct iteration");
        // Variance times the number of constants, as an exact integer: slots * squares - sum^2 over slots^2.
        let slots_u = slots as u128;
        let var_num = slots_u * squares - sum * sum;
        // The variance of a sum of independent indicators with the same
        // probabilities p = |A_(t,k)(L)| / 2^L, one for each word of length t.
        let mut indep = BigUint::zero();
        let mut check_mean = BigUint::zero();
        for k in 0..=t {
            let n = &class_rows[t][k];
            if n.is_zero() {
                continue;
            }
            let a = BigUint::from(continuation_counts(t, k, l, kmin)[l]);
            check_mean += n * &a;
            indep += n * &a * ((BigUint::one() << l) - &a);
        }
        assert_eq!(check_mean, totals[top], "continuation identity");
        // Partial sums over the odd constants 0 < D < 2^j and -2^j < D < 0.
        let mut partial = Vec::new();
        let (mut plus, mut minus) = (0u128, 0u128);
        let mut done = 0usize;
        for j in 1..top {
            // Odd D below 2^j are the indices below 2^(j-1); -D is index slots - 1 - i.
            while done < 1usize << (j - 1) {
                plus += counts[done] as u128;
                minus += counts[slots - 1 - done] as u128;
                done += 1;
            }
            // Mean over the 2^(j-1) constants against #G_(t+L) / 2^L, in parts per million.
            let den = BigUint::from(starts.len() as u128) << (j - 1);
            partial.push(json!([j, ppm(&(BigUint::from(plus) << l), &den), ppm(&(BigUint::from(minus) << l), &den)]));
        }
        let mut top_rows: Vec<(u32, i64)> = counts.iter().enumerate().map(|(i, &c)| {
            let d = 2 * i as i64 + 1;
            (c, if d > 1i64 << (top - 1) { d - (1i64 << top) } else { d })
        }).collect();
        top_rows.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.abs().cmp(&b.1.abs())));
        top_rows.truncate(6);
        rows.push(json!({"t": t, "L": l, "survivor_words_of_length_t+L": starts.len(), "odd_constants": slots,
            "sum_of_counts": sum.to_string(), "sum_of_squares": squares.to_string(),
            "mean_ppm": ppm(&BigUint::from(sum), &BigUint::from(slots_u)),
            "variance_ppm": ppm(&BigUint::from(var_num), &BigUint::from(slots_u * slots_u)),
            "variance_over_mean_ppm": ppm(&BigUint::from(var_num), &BigUint::from(slots_u * sum)),
            "variance_of_independent_indicators_ppm": ppm(&indep, &(BigUint::one() << (2 * l))),
            "largest_count": largest, "count_for_3x+1": at(mask), "count_for_3x-1": at(1),
            "mean_over_constants_below_2^j_ppm_of_prediction": {"columns": ["j", "0<D<2^j", "-2^j<D<0"], "rows": partial},
            "largest_counts_with_signed_constant": top_rows.iter().map(|&(c, d)| json!([d, c])).collect::<Vec<_>>()}));
    }
    json!({"rows": rows,
        "meaning": "M_D(t,L) for the map n -> n/2, (3n-D)/2 and every odd D modulo 2^(t+L); D = -1 is 3x+1; the mean is #G_(t+L)/2^L exactly; ppm entries are parts per million, rounded down"})
}

/// Proposition 7. For D = 3^k - 2^t > 0 and the map n -> n/2 (n even),
/// (3n - D)/2 (n odd): every survivor word w of length t with k ones gives the
/// periodic point c_w, whose parity word is w repeated. Its coefficient stays
/// above one for ever, and the images after t steps are the points themselves.
fn check_periodic_family(kmin: &[u32], totals: &[BigUint]) -> Value {
    let list: &[(usize, usize)] = if QUICK.load(Ordering::Relaxed) { &QUICK_PERIODIC } else { &PERIODIC };
    let mut rows = Vec::new();
    for &(t, k) in list {
        let p3k = 3u128.pow(k as u32);
        assert!(p3k > 1u128 << t, "3^k > 2^t");
        let d = p3k - (1u128 << t);
        let limit = k as u128 * 3u128.pow(k as u32 - 1);
        let class_words: Vec<Full> = enumerate_full(t, kmin).into_iter().filter(|f| f.k == k).collect();
        let words: Vec<u64> = class_words.iter().map(|f| f.word).collect();
        // Images under T of the least starts of the same words, for Proposition 12.
        let images_t: Vec<u128> = class_words.iter().map(|f| f.image).collect();
        drop(class_words);
        let n = words.len();
        assert_eq!(BigUint::from(n), survivor_counts(t, t, kmin).1[t][k], "class count");
        let points: Vec<u128> = parallel_indexed(n, |i| {
            let word = words[i];
            let c = offset(word, 0, t).to_u128().unwrap();
            assert!(c > 0 && c < limit, "size of the periodic point");
            let mut x = c;
            for _ in 0..2 {
                for j in 0..t {
                    let bit = word >> j & 1;
                    assert_eq!((x & 1) as u64, bit, "parity word of the periodic point");
                    x = if bit == 1 {
                        assert!(3 * x > d, "orbit stays positive");
                        (3 * x - d) / 2
                    } else {
                        x / 2
                    };
                    assert!(x > 0);
                }
                assert_eq!(x, c, "period");
            }
            c
        });
        let mut sorted = points.clone();
        sorted.sort_unstable();
        assert!(sorted.windows(2).all(|w| w[0] < w[1]), "distinct periodic points");
        // The cycle lemma: n t >= binom(t, k).
        let mut binom = BigUint::one();
        for i in 0..k {
            binom = binom * BigUint::from(t - i) / BigUint::from(i + 1);
        }
        assert!(BigUint::from(n) * BigUint::from(t) >= binom, "cycle lemma");
        // Collisions of the points modulo 2^L, which are also their images.
        let squares = |mut v: Vec<u128>| -> BigUint {
            v.sort_unstable();
            let mut total = BigUint::zero();
            let mut run = 0u64;
            for i in 0..v.len() {
                run = if i > 0 && v[i] == v[i - 1] { run + 1 } else { 1 };
                total += BigUint::from(2 * run - 1);
            }
            total
        };
        // Part 3 for every 1 <= L <= t: the residue of a point modulo 2^L and
        // the prefix of length L of its word determine each other.
        let part3 = parallel_indexed(t, |i| {
            let l = i + 1;
            let mask = (1u128 << l) - 1;
            let mut pairs: Vec<(u128, u64)> = points.iter().zip(&words).map(|(c, w)| (c & mask, *w & mask as u64)).collect();
            pairs.sort_unstable();
            pairs.dedup();
            let residues_distinct = pairs.windows(2).all(|q| q[0].0 < q[1].0);
            let mut prefixes: Vec<u64> = pairs.iter().map(|q| q.1).collect();
            prefixes.sort_unstable();
            residues_distinct && prefixes.windows(2).all(|q| q[0] < q[1])
        });
        assert!(part3.iter().all(|&ok| ok), "part 3 of Proposition 7 for every L <= t");
        // The least start of the class of w is c_w - 2^t j with j = floor(c_w / 2^t).
        // It has the parity word w, and its image after t steps is c_w - 3^k j.
        let least: Vec<(i128, u64)> = parallel_indexed(n, |i| {
            let word = words[i];
            let c = points[i];
            let j = c >> t;
            let mut x = (c - (j << t)) as i128;
            for b in 0..t {
                let bit = word >> b & 1;
                assert_eq!(x.rem_euclid(2) as u64, bit, "parity word of the least start");
                x = if bit == 1 { (3 * x - d as i128) / 2 } else { x / 2 };
            }
            assert_eq!(x, c as i128 - p3k as i128 * j as i128, "image of the least start");
            (x, j as u64)
        });
        let mut shift_values: Vec<u64> = least.iter().map(|q| q.1).collect();
        shift_values.sort_unstable();
        shift_values.dedup();
        let shifts = shift_values.len() as u64;
        let largest_shift = *shift_values.last().unwrap();
        if k as u32 == kmin[t] {
            assert!(largest_shift < k as u64, "floor(c_w / 2^t) < k for k = kmin(t)");
        }
        let nb = BigUint::from(n);
        let mut samples = Vec::new();
        let mut class_samples = Vec::new();
        for l in [4usize, 8, 12, 16, 20, 24] {
            if l > t {
                break;
            }
            let mask = (1u128 << l) - 1;
            let c = squares(points.iter().map(|x| x & mask).collect());
            let by_prefix = squares(words.iter().map(|w| *w as u128 & mask).collect());
            assert_eq!(c, by_prefix, "points agree modulo 2^L exactly when the words share L letters");
            let random = &nb * &nb + (&nb << l);
            samples.push(json!([l, c.to_string(), ppm(&(&c << l), &random)]));
            // The collision count of the class: images of the least starts modulo 2^L.
            let class = squares(least.iter().map(|q| q.0.rem_euclid(1i128 << l) as u128).collect());
            assert!(&class * BigUint::from(shifts) >= c, "class collisions against the collisions of the points");
            let under_t = squares(images_t.iter().map(|x| x & mask).collect());
            assert!(class <= BigUint::from(d) * &under_t && under_t <= BigUint::from(d) * &class, "Proposition 12 for this constant");
            class_samples.push(json!([l, class.to_string(), ppm(&(&class << l), &random)]));
        }
        // The inequality used in Corollary 14, at L0 = floor(log2 n), for the lowest class:
        // k #G_L0 C^D(L0) >= n^2.
        let mut at_l0 = Value::Null;
        if k as u32 == kmin[t] && n >= 2 {
            let l0 = n.ilog2() as usize;
            assert!(l0 <= t);
            let class = squares(least.iter().map(|q| q.0.rem_euclid(1i128 << l0) as u128).collect());
            assert!(BigUint::from(k) * &totals[l0] * &class >= &nb * &nb, "collision lower bound at L0");
            let under_t = squares(images_t.iter().map(|x| x & ((1u128 << l0) - 1)).collect());
            assert!(class <= BigUint::from(d) * &under_t, "Proposition 12 at L0");
            at_l0 = json!([l0, class.to_string(), ppm(&(&class << l0), &(&nb * &nb + (&nb << l0))), under_t.to_string()]);
        }
        // The least s with k 3^(k-1) <= 2^s: all the points are starts below 2^s.
        let s = (limit - 1).ilog2() as usize + 1;
        // Direct counts of the starts below 2^s that survive L further steps,
        // under the periodic constant and under the map T, for small s.
        let mut forever = Vec::new();
        if s <= 22 {
            let cap = *FOREVER.iter().max().unwrap();
            let with_d = survivors_under_constant(d as i128, s, cap, kmin);
            let with_t = survivors_under_constant(-1, s, cap, kmin);
            assert_eq!(BigUint::from(with_d[0]), totals[s], "all survivor words of length s occur");
            assert_eq!(BigUint::from(with_t[0]), totals[s]);
            for l in FOREVER {
                assert!(with_d[l] >= n as u64, "the periodic points survive");
                forever.push(json!([l, with_d[l], with_t[l], (&totals[s + l] >> l).to_string()]));
            }
        }
        rows.push(json!({"t": t, "k": k, "D": d.to_string(), "periodic_points": n,
            "starts_below_2^s_surviving_L_more_steps": {"columns": ["L", "constant_D", "map_T", "floor_G_(s+L)_over_2^L"], "rows": forever},
            "all_below": limit.to_string(), "s": s, "survivor_words_of_length_s": totals[s].to_string(),
            "share_of_those_ppm": ppm(&nb, &totals[s]),
            "k_is_kmin": k as u32 == kmin[t], "values_of_floor_c_over_2^t": shifts, "largest_floor_c_over_2^t": largest_shift,
            "collisions_of_points_L_count_ratio_ppm": samples,
            "collisions_of_class_L_count_ratio_ppm": class_samples,
            "collisions_of_class_at_L0_count_ratio_ppm": at_l0}));
    }
    json!({"rows": rows,
        "checked": ["for every survivor word w of length t with k ones, c_w is a positive periodic point of n -> n/2, (3n - D)/2 with D = 3^k - 2^t, of period dividing t, with parity word w repeated",
            "the points are distinct, lie below k 3^(k-1), and number at least binom(t,k)/t",
            "for every 1 <= L <= t, two points agree modulo 2^L exactly when their words share the first L letters",
            "the least start of the class of w has parity word w and image c_w - 3^k floor(c_w / 2^t) after t steps",
            "at the listed L, the collision count of these images times the number of values of floor(c_w / 2^t) is at least the collision count of the points",
            "at the listed L the collision counts under the constant and under T are within the factor D of each other; at L0 = floor(log2 n), for the lowest class, k #G_L0 times the collision count of the class is at least n^2"]})
}

/// Proposition 13. For 2^(t-1) < 3^k < 2^t, D' = 2^t - 3^k and the map
/// n -> n/2 (n even), (3n + D')/2 (n odd): every survivor word w' of length
/// t - 1 with k ones gives the periodic point c_w', whose parity word is w'0
/// repeated. The least start of the class of w' is c_w' - 2^(t-1) j with
/// j = floor(c_w' / 2^(t-1)) < k, and its image after t - 1 steps is
/// 2 c_w' - 3^k j.
fn check_periodic_below(kmin: &[u32], totals: &[BigUint]) -> Value {
    let list: &[(usize, usize)] = if QUICK.load(Ordering::Relaxed) { &QUICK_BELOW } else { &BELOW };
    let mut rows = Vec::new();
    for &(t, k) in list {
        let p3k = 3i128.pow(k as u32);
        assert!(1i128 << (t - 1) < p3k && p3k < 1i128 << t, "2^(t-1) < 3^k < 2^t");
        assert_eq!(kmin[t - 1] as usize, k, "k is the lowest class of length t - 1");
        let d = (1i128 << t) - p3k;
        let len = t - 1;
        let class_words: Vec<Full> = enumerate_full(len, kmin).into_iter().filter(|f| f.k == k).collect();
        let words: Vec<u64> = class_words.iter().map(|f| f.word).collect();
        let images_t: Vec<u128> = class_words.iter().map(|f| f.image).collect();
        drop(class_words);
        let n = words.len();
        assert_eq!(BigUint::from(n), survivor_counts(len, len, kmin).1[len][k], "class count");
        // (c_w', image of the least start, shift j) for every word.
        let found: Vec<(u128, i128, u64)> = parallel_indexed(n, |i| {
            let word = words[i];
            let c = offset(word, 0, len).to_u128().unwrap();
            let mut x = c as i128;
            for _ in 0..2 {
                for b in 0..t {
                    let bit = if b < len { word >> b & 1 } else { 0 };
                    assert_eq!((x & 1) as u64, bit, "parity word of the periodic point");
                    x = if bit == 1 { (3 * x + d) / 2 } else { x / 2 };
                    assert!(x > 0);
                }
                assert_eq!(x, c as i128, "period");
            }
            let j = c >> len;
            let mut y = (c - (j << len)) as i128;
            for b in 0..len {
                let bit = word >> b & 1;
                assert_eq!(y.rem_euclid(2) as u64, bit, "parity word of the least start");
                y = if bit == 1 { (3 * y + d) / 2 } else { y / 2 };
            }
            assert_eq!(y, 2 * c as i128 - p3k * j as i128, "image of the least start");
            (c, y, j as u64)
        });
        let mut shift_values: Vec<u64> = found.iter().map(|q| q.2).collect();
        shift_values.sort_unstable();
        shift_values.dedup();
        assert!(*shift_values.last().unwrap() < k as u64, "floor(c / 2^(t-1)) < k");
        let shifts = shift_values.len() as u64;
        let squares = |mut v: Vec<u128>| -> BigUint {
            v.sort_unstable();
            let mut total = BigUint::zero();
            let mut run = 0u64;
            for i in 0..v.len() {
                run = if i > 0 && v[i] == v[i - 1] { run + 1 } else { 1 };
                total += BigUint::from(2 * run - 1);
            }
            total
        };
        let nb = BigUint::from(n);
        let class_at = |l: usize| squares(found.iter().map(|q| q.1.rem_euclid(1i128 << l) as u128).collect());
        let under_t_at = |l: usize| squares(images_t.iter().map(|x| x & ((1u128 << l) - 1)).collect());
        let db = BigUint::from(d as u128);
        let mut samples = Vec::new();
        for l in [4usize, 8, 12, 16, 20, 24] {
            if l > len {
                break;
            }
            // Points agree modulo 2^(L-1) exactly when the words share L - 1 letters.
            let mask = (1u128 << (l - 1)) - 1;
            let points = squares(found.iter().map(|q| q.0 & mask).collect());
            let by_prefix = squares(words.iter().map(|w| *w as u128 & mask).collect());
            assert_eq!(points, by_prefix, "points agree modulo 2^(L-1) exactly when the words share L-1 letters");
            let class = class_at(l);
            assert!(&class * BigUint::from(shifts) >= points, "class collisions against the collisions of the points");
            let under_t = under_t_at(l);
            assert!(class <= &db * &under_t && under_t <= &db * &class, "Proposition 12 for this constant");
            samples.push(json!([l, class.to_string(), ppm(&(&class << l), &(&nb * &nb + (&nb << l)))]));
        }
        // The inequality used in Corollary 14, at L0 = floor(log2 n): k #G_L0 C^D(L0) >= n^2.
        let l0 = n.ilog2() as usize;
        assert!(1 <= l0 && l0 <= len);
        let class = class_at(l0);
        assert!(BigUint::from(k) * &totals[l0] * &class >= &nb * &nb, "collision lower bound at L0");
        let under_t = under_t_at(l0);
        assert!(class <= &db * &under_t, "Proposition 12 at L0");
        rows.push(json!({"t": t, "k": k, "D_prime": d.to_string(), "periodic_points": n,
            "collisions_under_T_at_L0": under_t.to_string(),
            "values_of_floor_c_over_2^(t-1)": shifts,
            "collisions_of_class_L_count_ratio_ppm": samples,
            "collisions_of_class_at_L0_count_ratio_ppm": [l0, class.to_string(), ppm(&(&class << l0), &(&nb * &nb + (&nb << l0)))]}));
    }
    json!({"rows": rows,
        "checked": ["for every survivor word w' of length t-1 with k ones, c_w' is a positive periodic point of n -> n/2, (3n + D')/2 with D' = 2^t - 3^k, with parity word w'0 repeated",
            "the least start of the class of w' is c_w' - 2^(t-1) floor(c_w' / 2^(t-1)), it has the parity word w', and its image after t-1 steps is 2 c_w' - 3^k floor(c_w' / 2^(t-1)), with floor(c_w' / 2^(t-1)) < k",
            "at the listed L, two points agree modulo 2^(L-1) exactly when their words share L-1 letters, and the collision count of the class times the number of shifts is at least the collision count of the points",
            "at L0 = floor(log2 n): k #G_L0 times the collision count of the class is at least n^2, and it is at most D' times the collision count under T",
            "at the listed L: the collision counts under the constant and under T are within the factor D' of each other"]})
}

/// Proposition 8. For D = 3^k and the map n -> n/2, (3n - D)/2: for every
/// survivor word w of length s with k ones, the start 2^s + c_w has parity
/// word w and reaches the fixed point D after s steps.
fn check_power_constants(kmin: &[u32], totals: &[BigUint]) -> Value {
    let list: &[usize] = if QUICK.load(Ordering::Relaxed) { &QUICK_POWERS } else { &POWERS };
    let mut rows = Vec::new();
    for &k in list {
        let d = 3u128.pow(k as u32);
        assert_eq!((3 * d - d) / 2, d, "D is a fixed point");
        // The lengths s with 2^s < 3^k that carry words with k ones.
        let s_top = (d - 1).ilog2() as usize;
        assert!(1u128 << s_top < d && d < 1u128 << (s_top + 1));
        let limit = d + k as u128 * 3u128.pow(k as u32 - 1);
        let mut points: Vec<u128> = Vec::new();
        let mut at_top = 0usize;
        for s in k..=s_top {
            let words: Vec<u64> = enumerate_full(s, kmin).into_iter().filter(|f| f.k == k).map(|f| f.word).collect();
            let found = parallel_indexed(words.len(), |i| {
                let word = words[i];
                let n = (1u128 << s) + offset(word, 0, s).to_u128().unwrap();
                assert!(n < limit, "size of the start");
                let mut x = n;
                for j in 0..s {
                    let bit = word >> j & 1;
                    assert_eq!((x & 1) as u64, bit, "parity word of the start");
                    x = if bit == 1 {
                        assert!(3 * x > d, "orbit stays positive");
                        (3 * x - d) / 2
                    } else {
                        x / 2
                    };
                }
                assert_eq!(x, d, "the start reaches the fixed point");
                n
            });
            if s == s_top {
                at_top = found.len();
                // The cycle lemma at the longest length.
                let mut binom = BigUint::one();
                for i in 0..k {
                    binom = binom * BigUint::from(s - i) / BigUint::from(i + 1);
                }
                assert!(BigUint::from(at_top) * BigUint::from(s) >= binom, "cycle lemma");
            }
            points.extend(found);
        }
        points.sort_unstable();
        assert!(points.windows(2).all(|w| w[0] < w[1]), "distinct starts");
        let bits = (limit - 1).ilog2() as usize + 1;
        // Direct count of the starts below 2^bits that survive for long, for small sizes.
        let mut forever = Vec::new();
        if bits <= 22 {
            let cap = *FOREVER.iter().max().unwrap();
            let with_d = survivors_under_constant(d as i128, bits, cap, kmin);
            for l in FOREVER {
                assert!(with_d[l] >= points.len() as u64, "the starts survive");
                forever.push(json!([l, with_d[l], (&totals[bits + l] >> l).to_string()]));
            }
        }
        rows.push(json!({"k": k, "D": d.to_string(), "lengths": [k, s_top], "starts": points.len(),
            "starts_from_the_longest_length": at_top, "all_below": limit.to_string(), "s": bits,
            "survivor_words_of_length_s": totals[bits].to_string(),
            "share_of_those_ppm": ppm(&BigUint::from(points.len()), &totals[bits]),
            "starts_below_2^s_surviving_L_more_steps": {"columns": ["L", "constant_D", "floor_G_(s+L)_over_2^L"], "rows": forever}}));
    }
    json!({"rows": rows,
        "checked": ["for every survivor word w of length s with k ones, 2^s < 3^k, the start 2^s + c_w of n -> n/2, (3n - 3^k)/2 has parity word w and reaches the fixed point 3^k after s steps",
            "the starts are distinct and below 3^k + k 3^(k-1), and the longest length contributes at least binom(s,k)/s of them"]})
}

/// Theorems 9 and 11, residue by residue. For a survivor residue x = +-N_u
/// modulo 2^(t+L), X = 2^t and Y = A = 2^(L+e), let r be the number of
/// (n, D) with 0 <= n < X, 0 < D < A, D odd and n + x D = 0 modulo 2^(t+L),
/// and let lambda be the least value of max(|n|/X, |D|/Y) over the nonzero
/// (n, D) of that lattice. Checked exactly, for every residue, both signs
/// and every 0 <= e <= t:
///   lambda^2 <= 2^(-e);
///   r <= 2^(e+2) + 1 + 1/lambda if lambda < 1, and r <= 1 otherwise;
///   |r - 2^(e-1)| <= 4/lambda + c + 2, with a rational c below
///     2 * 2^(e/2) + 2^((e+1)/2);
///   #{u : lambda_u < 2^(-i)} <= 10.4 A 2^floor(0.949955 (t-i)) / 2^i.
/// For A <= 2^14 the sum of r over the residues is compared with the sum of
/// M_D(t, L) over the odd constants, counted directly from the definition.
fn check_lattice_counts(kmin: &[u32], totals: &[BigUint]) -> Value {
    let list: &[(usize, usize)] = if QUICK.load(Ordering::Relaxed) { &QUICK_LATTICE } else { &LATTICE };
    let mut cases = Vec::new();
    for &(t, l) in list {
        let top = t + l;
        let modulus = 1u64 << top;
        let mask = modulus - 1;
        let x_len = 1u64 << t;
        let starts: Vec<u64> = enumerate_full(top, kmin).into_iter().map(|f| f.start).collect();
        assert_eq!(BigUint::from(starts.len()), totals[top], "survivor count");
        // M_D(t, L) from the definition, for the odd |D| < 2^14.
        let direct_top = 1u64 << 14;
        let direct = |d: i64| -> u64 {
            let mut count = 0u64;
            for n in 0..x_len {
                let (mut x, mut ones, mut ok) = (n as i128, 0u32, true);
                for len in 1..=top {
                    if x & 1 == 1 {
                        ones += 1;
                        x = (3 * x - d as i128) / 2;
                    } else {
                        x /= 2;
                    }
                    if ones < kmin[len] {
                        ok = false;
                        break;
                    }
                }
                count += ok as u64;
            }
            count
        };
        let slots = (direct_top.min(modulus) / 2) as usize;
        let direct_counts: Vec<(u64, u64)> = parallel_indexed(slots, |i| (direct(2 * i as i64 + 1), direct(-(2 * i as i64 + 1))));
        let mut rows = Vec::new();
        for e in 0..=t {
            let a_len = 1u64 << (l + e);
            // (r, numerator and denominator of lambda) for each residue and sign.
            let found: Vec<(u64, u64, u64)> = parallel_indexed(2 * starts.len(), |idx| {
                let n_u = starts[idx / 2];
                let x = if idx % 2 == 0 { n_u } else { (modulus - n_u) & mask };
                // The vector (2^(t+L), 0) has the value 2^L.
                let (mut num, mut den) = (modulus, x_len);
                let (mut r, mut n) = (0u64, 0u64);
                for d in 1..=a_len {
                    n = (n + modulus - x) & mask;
                    if d & 1 == 1 && d < a_len && n < x_len {
                        r += 1;
                    }
                    let a = n.min(modulus - n);
                    let (cn, cd) = if a as u128 * a_len as u128 >= d as u128 * x_len as u128 { (a, x_len) } else { (d, a_len) };
                    if (cn as u128) * (den as u128) < (num as u128) * (cd as u128) {
                        num = cn;
                        den = cd;
                    }
                }
                (r, num, den)
            });
            // A rational lower bound for 2 (2 * 2^(e/2) + 2^((e+1)/2)), times 10^5.
            let c2 = if e % 2 == 0 { (1u128 << (e / 2 + 1)) * 341_421 } else { (1u128 << (e / 2 + 2)) * 241_421 };
            let mut sums = [0u64; 2];
            let mut largest = 0u64;
            let mut bad = vec![[0u64; 2]; t + 1];
            for (idx, &(r, num, den)) in found.iter().enumerate() {
                let (num, den) = (num as u128, den as u128);
                assert!(num > 0);
                assert!(num * num << e <= den * den, "Minkowski bound for lambda");
                let cap = (1u128 << (e + 2)) + 1;
                if num < den {
                    assert!((r as u128).saturating_sub(cap) * num <= den, "count of Theorem 9");
                } else {
                    assert!(r <= 1, "at most one point");
                }
                let dev = (2 * r as u128).abs_diff(1u128 << e);
                assert!(dev * 100_000 * num <= 800_000 * den + (c2 + 400_000) * num, "count of Theorem 11");
                sums[idx % 2] += r;
                largest = largest.max(r);
                for (i, slot) in bad.iter_mut().enumerate() {
                    if num << i < den {
                        slot[idx % 2] += 1;
                    }
                }
            }
            for (i, slot) in bad.iter().enumerate() {
                let bound = 104u128 * (a_len as u128) << (949_955 * (t - i) / 1_000_000);
                for &count in slot {
                    assert!(10 * (count as u128) << i <= bound, "residues with a short lattice vector");
                }
            }
            if a_len <= direct_top {
                let half = (a_len / 2) as usize;
                assert_eq!(sums[0], direct_counts[..half].iter().map(|c| c.0).sum::<u64>(), "sum over the constants 0 < D < A");
                assert_eq!(sums[1], direct_counts[..half].iter().map(|c| c.1).sum::<u64>(), "sum over the constants -A < D < 0");
            }
            rows.push(json!([e, sums[0], sums[1], largest, bad[0][0].max(bad[0][1])]));
        }
        cases.push(json!({"t": t, "L": l, "survivor_residues": starts.len(),
            "columns": ["e", "sum_over_0<D<2^(L+e)", "sum_over_-2^(L+e)<D<0", "largest_count_for_one_residue", "residues_with_lambda_below_1"],
            "rows": rows}));
    }
    json!({"cases": cases,
        "checked": ["for every survivor residue, both signs and every 0 <= e <= t: lambda^2 <= 2^(-e)",
            "the count of lattice points with odd D is at most 2^(e+2) + 1 + 1/lambda when lambda < 1, and at most 1 otherwise",
            "the count differs from 2^(e-1) by at most 4/lambda + c + 2, with a rational c below 2 * 2^(e/2) + 2^((e+1)/2)",
            "for every i, the number of residues with lambda < 2^(-i) is at most 10.4 A 2^floor(0.949955 (t - i)) / 2^i",
            "for A <= 2^14 the sums of the counts equal the sums of M_D(t,L) over the odd constants, counted from the definition"]})
}

/// Proposition 12. For an odd constant D >= 1 and a survivor word w with
/// least start N_w and image v_w under T: the least start under T_D is
/// 2^t m - D N_w with m = ceil(D N_w / 2^t) in [1, D], its image is
/// 3^k m - D v_w, and the least start under T_(-D) has the image 3^k minus
/// that. Checked by direct iteration for every word, and the collision
/// counts are compared for every class and every 1 <= L <= t + 8.
fn check_inheritance(kmin: &[u32]) -> Value {
    let list: &[usize] = if QUICK.load(Ordering::Relaxed) { &QUICK_INHERIT } else { &INHERIT };
    let mut rows = Vec::new();
    for &t in list {
        let all = enumerate_full(t, kmin);
        let k_low = kmin[t] as usize;
        let periodic = (3i128.pow(k_low as u32) - (1i128 << t)) as i64;
        let mut constants: Vec<i64> = vec![1, 3, 5, 7, 9, 11, 13, 27, 81, 243, 255, 1001, 2187, 4095];
        constants.push(periodic);
        let collisions = |values: &[i128], l: usize| -> u64 {
            let mut v: Vec<u128> = values.iter().map(|x| x.rem_euclid(1i128 << l) as u128).collect();
            v.sort_unstable();
            let (mut total, mut run) = (0u64, 0u64);
            for i in 0..v.len() {
                run = if i > 0 && v[i] == v[i - 1] { run + 1 } else { 1 };
                total += 2 * run - 1;
            }
            total
        };
        for &d in &constants {
            // Largest ratio C^D / C over the classes and moduli, as a fraction.
            let (mut top_num, mut top_den) = (0u64, 1u64);
            for k in k_low..=t {
                let class: Vec<&Full> = all.iter().filter(|f| f.k == k).collect();
                if class.is_empty() {
                    continue;
                }
                let p3k = 3i128.pow(k as u32);
                let base: Vec<i128> = class.iter().map(|f| f.image as i128).collect();
                let mut plus = Vec::with_capacity(class.len());
                let mut minus = Vec::with_capacity(class.len());
                for f in &class {
                    // The least start under T_D, by its congruence, and its image by iteration.
                    let m = (d as i128 * f.start as i128 + (1i128 << t) - 1) >> t;
                    assert!(1 <= m && m <= d as i128, "the shift m lies in [1, D]");
                    let start = (m << t) - d as i128 * f.start as i128;
                    assert!(0 < start && start < 1i128 << t);
                    for (sign, begin) in [(1i128, start), (-1i128, (1i128 << t) - start)] {
                        let mut x = begin;
                        for b in 0..t {
                            let bit = f.word >> b & 1;
                            assert_eq!(x.rem_euclid(2) as u64, bit, "parity word under the constant");
                            x = if bit == 1 { (3 * x - sign * d as i128) / 2 } else { x / 2 };
                        }
                        if sign == 1 {
                            assert_eq!(x, p3k * m - d as i128 * f.image as i128, "image under T_D");
                            plus.push(x);
                        } else {
                            assert_eq!(x, p3k - plus[plus.len() - 1], "image under T_(-D)");
                            minus.push(x);
                        }
                    }
                }
                for l in 1..=t + 8 {
                    let c0 = collisions(&base, l);
                    let c1 = collisions(&plus, l);
                    assert_eq!(c1, collisions(&minus, l), "equal collision counts for D and -D");
                    assert!(c1 as u128 <= d as u128 * c0 as u128, "C^D <= D C");
                    assert!(c0 as u128 <= d as u128 * c1 as u128, "C <= D C^D");
                    if c1 as u128 * top_den as u128 > top_num as u128 * c0 as u128 {
                        top_num = c1;
                        top_den = c0;
                    }
                }
            }
            rows.push(json!([t, d, ppm(&BigUint::from(top_num), &BigUint::from(top_den))]));
        }
    }
    json!({"columns": ["t", "D", "largest_ratio_of_collision_counts_ppm"], "rows": rows,
        "checked": ["for every survivor word of the listed lengths and every listed D: the least start under T_D is 2^t m - D N_w with 1 <= m <= D, it has the same parity word, and its image is 3^k m - D v_w",
            "the least start under T_(-D) is 2^t minus that start, and its image is 3^k minus that image",
            "for every class and every 1 <= L <= t + 8: the collision counts for D and -D are equal, and C / D <= C^D <= D C"]})
}

/// Theorem 9 improves on the sieve bound #G_t only if 24 #G_(t+L) < 2^L #G_t.
/// For each listed t: the least such L. At that L the hypothesis (7.3) holds
/// with e = t, because #G_(t+L) >= 11 * 2^L.
fn check_theorem9_threshold(totals: &[BigUint]) -> Value {
    let mut rows = Vec::new();
    for t in THRESHOLD_T {
        let l = (1..totals.len() - t)
            .find(|&l| BigUint::from(24u32) * &totals[t + l] < (&totals[t] << l))
            .expect("threshold within the range of the recursion");
        assert!(totals[t + l] >= BigUint::from(11u32) << l, "hypothesis (7.3) with e = t");
        rows.push(json!([t, l]));
    }
    json!({"columns": ["t", "least_L_with_24_G_(t+L)_below_2^L_G_t"], "rows": rows,
        "checked": "at each listed L also #G_(t+L) >= 11 * 2^L, which is (7.3) with e = t"})
}

/// For 8 <= T <= max: 4 T^2 #G_T >= 2^ceil(949957 T / 10^6). Since
/// gamma < 0.949957 this implies #G_T >= 2^(gamma T) / (4 T^2) on that range.
fn check_survivor_lower_bound(totals: &[BigUint]) -> Value {
    let top = totals.len() - 1;
    for t in 8..=top {
        let e = (949_957 * t).div_ceil(1_000_000);
        assert!(BigUint::from(4 * t * t) * &totals[t] >= BigUint::one() << e, "lower bound for the survivor count");
    }
    json!({"range": [8, top], "checked": "4 T^2 #G_T >= 2^ceil(949957 T / 1000000)"})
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

fn self_test(kmin: &[u32]) {
    // 3^k > 2^s exactly from kmin[s] on.
    for s in 0..200usize {
        let k = kmin[s];
        assert!(BigUint::from(3u32).pow(k) > BigUint::one() << s);
        assert!(k == 0 || BigUint::from(3u32).pow(k - 1) <= BigUint::one() << s);
    }
    // The pair histogram against a direct count.
    let mut v: Vec<u64> = (0..300u64).map(|i| (i * 0x9E37_79B9_7F4A_7C15).rotate_left(17) >> 20 << 3).collect();
    v.push(v[5]);
    let mut rev: Vec<u64> = v.iter().map(|x| x.reverse_bits()).collect();
    rev.sort_unstable();
    let hist = pair_histogram(&rev);
    let mut direct = [0u128; 65];
    for i in 0..v.len() {
        for j in 0..i {
            let m = if v[i] == v[j] { 64 } else { (v[i] ^ v[j]).trailing_zeros() as usize };
            direct[m] += 1;
        }
    }
    assert_eq!(hist, direct, "pair histogram");
    // 27 has coefficient stopping time 59 under the shortcut map.
    let t = 5;
    let word_ok = |n: u128, len: usize| -> bool {
        let (mut x, mut ones) = (n, 0u32);
        for s in 1..=len {
            if x & 1 == 1 { ones += 1; x = (3 * x + 1) / 2; } else { x /= 2; }
            if ones < kmin[s] { return false; }
        }
        true
    };
    assert!(word_ok(27, 58) && !word_ok(27, 59));
    let mut x = 27u128;
    let mut ones = 0;
    for _ in 0..t {
        if x & 1 == 1 { ones += 1; x = (3 * x + 1) / 2; } else { x /= 2; }
    }
    let h = exit_histogram(&[(x as u64).reverse_bits()], t, ones, kmin);
    assert_eq!(h.iter().rposition(|&x| x > 0), Some(59 - t));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    let lengths: &[usize] = if QUICK.load(Ordering::Relaxed) { &QUICK_LENGTHS } else { &LENGTHS };
    let t_max = *lengths.iter().max().unwrap();
    let kmin = kmin_table(t_max + CAP + 8);
    let (totals, rows) = survivor_counts(t_max + CAP + 4, t_max, &kmin);
    self_test(&kmin);
    let structure = check_structure(&kmin);
    let by_length: Vec<Value> = lengths.iter().map(|&t| check_length(t, &kmin, &totals, &rows)).collect();
    let conditional = check_conditional_sizes(&kmin);
    let periodic = check_periodic_family(&kmin, &totals);
    let below = check_periodic_below(&kmin, &totals);
    let constants = check_constants(&kmin, &totals, &rows);
    let powers = check_power_constants(&kmin, &totals);
    let lower = check_survivor_lower_bound(&totals);
    let threshold = check_theorem9_threshold(&totals);
    let lattice = check_lattice_counts(&kmin, &totals);
    let inheritance = check_inheritance(&kmin);
    let checks = json!({"structure": structure, "lengths": by_length, "conditional_sizes": conditional, "periodic_family": periodic, "periodic_below": below, "power_constants": powers, "constants": constants, "survivor_count_lower_bound": lower, "theorem9_threshold": threshold, "lattice_counts": lattice, "inheritance": inheritance});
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
        "enumerated_lengths": lengths,
        "survivors": by_length.iter().map(|r| r["survivors"].clone()).collect::<Vec<_>>(),
        "worst_collision_ratio_ppm": by_length.iter().map(|r| r["worst_ratio_ppm"].clone()).collect::<Vec<_>>(),
        "worst_collision_ratio_any_class_ppm": by_length.iter().map(|r| r["worst_ratio_any_class"]["ratio_ppm"].clone()).collect::<Vec<_>>(),
        "worst_collision_ratio_large_classes_ppm": by_length.iter().map(|r| r["worst_ratio_large_classes_ppm"].clone()).collect::<Vec<_>>(),
        "ratio_bound_every_class_every_L_ppm": by_length.iter().map(|r| r["ratio_bound_every_class_every_L_ppm"].clone()).collect::<Vec<_>>(),
        "equal_image_ordered_pairs": by_length.iter().map(|r| r["equal_image_ordered_pairs"].clone()).collect::<Vec<_>>(),
        "periodic_family": checks["periodic_family"]["rows"].as_array().unwrap().iter().map(|r| json!([r["t"], r["k"], r["periodic_points"]])).collect::<Vec<_>>(),
        "longest_survival_beyond_horizon": by_length.iter().map(|r| r["longest_survival_beyond_horizon"].clone()).collect::<Vec<_>>(),
        "pair_lengths": checks["structure"]["rows"].as_array().unwrap().iter().map(|r| r["t"].clone()).collect::<Vec<_>>(),
        "criterion_checks": checks["structure"]["rows"].as_array().unwrap().iter().map(|r| r["criterion_checks"].clone()).collect::<Vec<_>>()});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": summary,
        "certified_finite_claims": [
            "Exhaustive enumeration of the coefficient survivors of the listed lengths, with class counts equal to the exact recursion",
            "Exact collision counts of survivor images modulo 2^L for every class of the listed lengths and every 1 <= L <= 64, and an upper bound for the ratio to n^2/2^L + n valid for every L",
            "The unconditional collision bound of Lemma 2 for every class and every modulus on that range",
            "Every ordered pair of distinct survivors with equal images at the listed lengths, at word level: the fibre identity and the conclusion of Proposition 4 for every common suffix",
            "The exact number of starts below 2^t that survive L further steps, for the listed lengths and every L, by following every survivor to its exit",
            "The Cauchy-Schwarz inequality of Theorem 5 for every class and every L up to log2(4*3^t)+2, and the resulting bound (4.1) for each such L",
            "Proposition 7 for the listed pairs (t,k): every survivor word gives a periodic point of n -> n/2, (3n-D)/2, D = 3^k - 2^t; part 3 for every L up to t; and the exact collision counts of these points and of the images of the least starts of their classes",
            "The inequality 4 T^2 #G_T >= 2^ceil(0.949957 T) for 8 <= T up to the largest length of the exact recursion",
            "For the listed t: the least L with 24 #G_(t+L) < 2^L #G_t",
            "For the listed (t,L), every survivor residue, both signs and every 0 <= e <= t: the lattice-point counts used in Theorems 9 and 11, the bound for the number of residues with a short lattice vector, and agreement with direct counts of M_D",
            "Proposition 12 for the listed lengths and constants: the images under T_D by direct iteration, equal collision counts for D and -D, and C/D <= C^D <= D C for every class and modulus",
            "Proposition 13 for the listed pairs (t,k) with 2^(t-1) < 3^k < 2^t: every survivor word of length t-1 gives a periodic point of n -> n/2, (3n+D')/2, D' = 2^t - 3^k, the images of the least starts, and the collision lower bound used in Corollary 14",
            "Proposition 8 for the listed exponents k: every survivor word with k ones gives a start 2^s + c_w of n -> n/2, (3n-3^k)/2 that reaches the fixed point 3^k along that word",
            "For the periodic constants with s <= 22: the exact number of starts below 2^s that survive L further steps, L up to 4000, under the constant D and under the map T",
            "For the listed (t,L): the exact count M_D(t,L) for every odd constant D modulo 2^(t+L), its mean, variance and largest values, and its partial means over the constants below each power of two",
            "The image formula, the fibre bound, the collision criterion and the rigid-pair statement for every ordered pair of survivors in a class at the listed pair lengths",
            "Exact evaluation, at lengths up to 4096, of the bound that the collision hypothesis with constant one would give"],
        "written_claims": ["Lemmas 1 and 2 and the two lattice lemmas, Propositions 3, 4, 7, 8, 12 and 13, Theorems 5, 9 and 11 and Corollaries 6, 10 and 14 of the note"],
        "external_dependencies": [],
        "not_kernel_formalized": ["All of the above"],
        "not_proved": [
            "The collision hypothesis for any range of moduli below 3^k; it is only observed at the enumerated lengths",
            "Any bound valid for all lengths that improves the survivor count for starts below a power of two",
            "Any statement separating 3x+1 from 3x-1",
            "Exclusion of nontrivial cycles or divergent trajectories"],
        "commands": ["cargo run --release --locked --bin verify-survivor-collision-criterion"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
