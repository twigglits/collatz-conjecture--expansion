//! Exact finite support for docs/SURVIVOR-BALLOT-BOUNDS.md.
//!
//! Rust only; there is no Python counterpart. Integer arithmetic only, and
//! the JSON output contains integers and strings only.
//!
//! Checks, with G_(s,j) the coefficient survivors of length s with j ones
//! and m(s,j) the largest m with 3^(j+1-m) > 2^(s+1-m):
//! - Theorem 1 for every class with 1 <= j < s <= S_MAX and 3^j > 2^s:
//!   m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j);
//! - the statements about single words behind its proof, for every word of
//!   length 2 <= s <= W_MAX with 3^j > 2^s: the number of good rotations is
//!   at least m (s for the all-ones word), the number of good rotations that
//!   end in a one is at most m - 1 (s for the all-ones word), the heights of
//!   consecutive good indices differ by at most log2(3) - 1 with equality
//!   exactly when they are adjacent, a good index entered by a one has a good
//!   predecessor, and the two double-counting identities;
//! and it records the largest ratios of consecutive class sizes and the
//! extremes of s #G_s / C(s, kmin(s)) over all s <= S_MAX (illustrations of
//! the corollaries, which are written mathematics).
//! No Collatz proof.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-ballot-bounds.rs";
const DOC: &str = "docs/SURVIVOR-BALLOT-BOUNDS.md";
const OUT: &str = "results/survivor-ballot-bounds";

const S_MAX: usize = 2000;
const W_MAX: usize = 22;
const QUICK_S_MAX: usize = 200;
const QUICK_W_MAX: usize = 14;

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

/// len3[a] = bit length of 3^a, so that for a >= 1 and b >= 0: 3^a > 2^b iff len3[a] > b.
fn len3_table(max_a: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(max_a + 1);
    let mut p = BigUint::one();
    for _ in 0..=max_a {
        out.push(p.bits() as usize);
        p *= 3u32;
    }
    out
}

/// 3^a > 2^b for integers a, b >= 0.
fn pow3_gt_pow2(len3: &[usize], a: usize, b: usize) -> bool {
    if a == 0 { false } else { len3[a] > b }
}

/// 3^a >= 2^b for integers a, b >= 0 (equality only at a = b = 0).
fn pow3_ge_pow2(len3: &[usize], a: usize, b: usize) -> bool {
    if a == 0 { b == 0 } else { len3[a] > b }
}

/// kmin[s]: least k with 3^k > 2^s.
fn kmin_table(len3: &[usize], max_s: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(max_s + 1);
    let mut k = 0usize;
    for s in 0..=max_s {
        while !pow3_gt_pow2(len3, k, s) {
            k += 1;
        }
        out.push(k);
    }
    out
}

/// The largest m >= 1 with 3^(j+1-m) > 2^(s+1-m), for 1 <= j < s with 3^j > 2^s.
/// The condition is monotone in m: it is (m-1)(log2(3)-1) < j log2(3) - s.
fn m_of(len3: &[usize], s: usize, j: usize) -> usize {
    assert!(j < s && pow3_gt_pow2(len3, j, s));
    let holds = |m: usize| m <= j && pow3_gt_pow2(len3, j + 1 - m, s + 1 - m);
    assert!(holds(1));
    let (mut lo, mut hi) = (1usize, j + 1); // holds(lo), !holds(hi)
    assert!(!holds(hi));
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if holds(mid) { lo = mid } else { hi = mid }
    }
    lo
}

/// Theorem 1 for every class of every length up to s_max, and the total-count ratios.
fn check_classes(s_max: usize, len3: &[usize], kmin: &[usize]) -> Value {
    let mut prev_g: Vec<BigUint> = vec![BigUint::one()]; // #G_(0,0) = 1
    let mut prev_c: Vec<BigUint> = vec![BigUint::one()]; // C(0,0)
    let mut classes = 0u64;
    let mut eq_lower = 0u64;
    let mut eq_upper = 0u64;
    // Equalities in classes with j < s - 1 (for j = s - 1 the two bounds coincide).
    let mut eq_lower_inner = 0u64;
    let mut eq_upper_inner = 0u64;
    // Extremes of s #G_(s,j) / (m C(s,j)) in parts per million (it lies in [1, s/(j+1)]).
    let mut max_low_ppm = 0u64;
    // Extremes of s #G_s / C(s, kmin(s)) in parts per thousand, over all s >= 8.
    let (mut min_total_ppt, mut max_total_ppt) = (u64::MAX, 0u64);
    let mut total_rows = Vec::new();
    // Largest #G_(s,j+1) / #G_(s,j) for consecutive classes, by r = j - kmin(s), in ppm (r < 12, s >= 64).
    let mut max_ratio_ppm = vec![0u64; 12];
    let samples = [50usize, 100, 200, 500, 1000, 2000];
    for s in 1..=s_max {
        let mut g = vec![BigUint::zero(); s + 1];
        let mut c = vec![BigUint::zero(); s + 1];
        for j in 0..=s {
            c[j] = (if j < s { prev_c[j].clone() } else { BigUint::zero() }) + (if j >= 1 { prev_c[j - 1].clone() } else { BigUint::zero() });
            if j >= kmin[s] {
                let mut x = if j < s { prev_g[j].clone() } else { BigUint::zero() };
                if j >= 1 {
                    x += &prev_g[j - 1];
                }
                g[j] = x;
            }
        }
        assert!(g[s].is_one(), "the all-ones word is the only survivor with s ones");
        let sb = BigUint::from(s);
        for j in kmin[s]..s {
            let m = BigUint::from(m_of(len3, s, j));
            let lower = &m * &c[j]; // m C(s,j) <= s #G
            let mid_low = &sb * &g[j];
            assert!(lower <= mid_low, "Theorem 1, lower bound");
            let upper = &m * &c[j]; // (j+1) #G <= m C(s,j)
            let mid_up = BigUint::from(j + 1) * &g[j];
            assert!(mid_up <= upper, "Theorem 1, upper bound");
            classes += 1;
            if lower == mid_low {
                eq_lower += 1;
                if j + 1 < s {
                    eq_lower_inner += 1;
                }
            }
            if mid_up == upper {
                eq_upper += 1;
                if j + 1 < s {
                    eq_upper_inner += 1;
                }
            }
            let ppm = (&mid_low * BigUint::from(1_000_000u32) / &lower).iter_u64_digits().next().unwrap_or(0);
            max_low_ppm = max_low_ppm.max(ppm);
            if s >= 64 && j + 1 <= s && j - kmin[s] < 12 && !g[j].is_zero() {
                let r = j - kmin[s];
                let ratio = (&g[j + 1] * BigUint::from(1_000_000u32) / &g[j]).iter_u64_digits().next().unwrap_or(0);
                max_ratio_ppm[r] = max_ratio_ppm[r].max(ratio);
            }
        }
        let total: BigUint = g.iter().sum();
        if s >= 2 {
            // Corollary 4: C(s,kmin) <= s #G_s < 97 C(s,kmin).
            assert!(c[kmin[s]] <= &sb * &total && &sb * &total < BigUint::from(97u32) * &c[kmin[s]], "Corollary 4");
        }
        if s >= 8 {
            let ppt = (&sb * &total * BigUint::from(1000u32) / &c[kmin[s]]).iter_u64_digits().next().unwrap_or(0);
            min_total_ppt = min_total_ppt.min(ppt);
            max_total_ppt = max_total_ppt.max(ppt);
            if samples.contains(&s) {
                total_rows.push(json!([s, kmin[s], total.bits(), ppt]));
            }
        }
        prev_g = g;
        prev_c = c;
    }
    json!({"lengths_up_to": s_max, "classes_checked": classes,
        "equalities_in_the_lower_bound": eq_lower, "equalities_in_the_upper_bound": eq_upper,
        "equalities_in_the_lower_bound_with_j_below_s_minus_1": eq_lower_inner,
        "equalities_in_the_upper_bound_with_j_below_s_minus_1": eq_upper_inner,
        "corollary_4_checked_for_s_from_2_to": s_max,
        "largest_s_G_over_m_C_ppm_rounded_down": max_low_ppm,
        "s_times_G_s_over_C(s,kmin)_parts_per_thousand": {"min_over_s_from_8": min_total_ppt, "max_over_s_from_8": max_total_ppt,
            "columns": ["s", "kmin", "bits_of_G_s", "ratio_ppt_rounded_down"], "rows": total_rows},
        "largest_ratio_of_consecutive_classes_ppm_by_r_for_s_from_64": max_ratio_ppm})
}

/// The statements about single words, for every word of one length s.
fn check_words(s: usize, len3: &[usize], kmin: &[usize]) -> Value {
    // survivors by class, and survivors ending in a one, from the recursion on prefixes
    let mut by_class = vec![0u64; s + 1]; // number of survivor words of length s with j ones
    let mut by_class_end1 = vec![0u64; s + 1];
    let mut sum_good = vec![0u64; s + 1];
    let mut sum_good1 = vec![0u64; s + 1];
    let mut words = vec![0u64; s + 1];
    for bits in 0u32..(1u32 << s) {
        let j = bits.count_ones() as usize;
        if !pow3_gt_pow2(len3, j, s) {
            continue;
        }
        words[j] += 1;
        let letter = |i: usize| (bits >> (i % s)) & 1; // v_(i+1) in the notation of the note is letter(i)
        // good[g]: the rotation letter(g), letter(g+1), ..., letter(g+s-1) is a survivor.
        // In the note's indexing this is the index g, and the step into g is letter(g-1).
        let mut good = vec![false; s];
        for g in 0..s {
            let mut k = 0usize;
            let mut ok = true;
            for i in 1..=s {
                k += letter(g + i - 1) as usize;
                if k < kmin[i] {
                    ok = false;
                    break;
                }
            }
            good[g] = ok;
        }
        let n_good = good.iter().filter(|&&x| x).count();
        let n_good1 = (0..s).filter(|&g| good[g] && letter(g + s - 1) == 1).count();
        let (m, m_minus) = if j == s { (s, s) } else { let m = m_of(len3, s, j); (m, m - 1) };
        assert!(n_good >= m, "every word has at least m good rotations");
        assert!(n_good1 <= m_minus, "at most m - 1 good rotations end in a one");
        // gaps between consecutive good indices: a ones in b letters, (a-1) log2 3 <= b - 1, equality iff b = 1
        let first = (0..s).find(|&g| good[g]).unwrap();
        let mut g = first;
        loop {
            let mut h = g + 1;
            let mut a = letter(g) as usize; // ones among letters g .. h-1
            while !good[h % s] {
                a += letter(h) as usize;
                h += 1;
            }
            let b = h - g;
            assert!(pow3_gt_pow2(len3, a, b), "heights increase along good indices");
            assert!(letter(g) == 1, "the step after a good index is a one");
            // (a - 1) log2(3) <= b - 1, i.e. not 3^(a-1) > 2^(b-1), with equality (a = b = 1) iff adjacent
            assert!(!pow3_gt_pow2(len3, a - 1, b - 1), "a gap is at most log2(3) - 1");
            if b > 1 {
                assert!(!pow3_ge_pow2(len3, a - 1, b - 1), "a gap between non-adjacent good indices is below log2(3) - 1");
            } else {
                assert_eq!(a, 1, "adjacent good indices are joined by a one");
            }
            // a good index entered by a one has a good predecessor
            if letter(h - 1) == 1 {
                assert!(b == 1, "a good index entered by a one has a good predecessor");
            }
            g = h % s;
            if g == first {
                break;
            }
        }
        sum_good[j] += n_good as u64;
        sum_good1[j] += n_good1 as u64;
        if good[0] {
            by_class[j] += 1;
            if letter(s - 1) == 1 {
                by_class_end1[j] += 1;
            }
        }
    }
    let mut total_words = 0u64;
    for j in 0..=s {
        // double counting: the sum of good rotations over all words is s times the number of survivors
        assert_eq!(sum_good[j], s as u64 * by_class[j], "sum of good rotations");
        assert_eq!(sum_good1[j], s as u64 * by_class_end1[j], "sum of good rotations ending in a one");
        total_words += words[j];
    }
    json!([s, total_words, by_class.iter().sum::<u64>()])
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

fn self_test(len3: &[usize], kmin: &[usize]) {
    assert!(pow3_gt_pow2(len3, 2, 3) && !pow3_gt_pow2(len3, 1, 2) && !pow3_gt_pow2(len3, 0, 0));
    assert_eq!(&kmin[..9], &[1, 1, 2, 2, 3, 4, 4, 5, 6][..]);
    // Hand cases: (s,j) = (3,2): m = 1; (4,3): m = 2; (5,4): m = 3; (6,4): m = 1.
    assert_eq!(m_of(len3, 3, 2), 1);
    assert_eq!(m_of(len3, 4, 3), 2);
    assert_eq!(m_of(len3, 5, 4), 3);
    assert_eq!(m_of(len3, 6, 4), 1);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    let quick = QUICK.load(Ordering::Relaxed);
    let (s_max, w_max) = if quick { (QUICK_S_MAX, QUICK_W_MAX) } else { (S_MAX, W_MAX) };
    let len3 = len3_table(s_max + 4);
    let kmin = kmin_table(&len3, s_max + 2);
    self_test(&len3, &kmin);
    let classes = check_classes(s_max, &len3, &kmin);
    let word_rows = parallel_indexed(w_max - 1, |i| check_words(i + 2, &len3, &kmin));
    let checks = json!({"classes": classes,
        "words": {"lengths": [2, w_max], "columns": ["s", "words_with_3^j_above_2^s", "survivors"], "rows": word_rows}});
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
    let summary = json!({"lengths_up_to": s_max, "classes_checked": checks["classes"]["classes_checked"],
        "word_lengths": [2, w_max]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null,
        "finite_summary": summary,
        "certified_finite_claims": [
            "Theorem 1, m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j), for every class with 1 <= j < s <= S_MAX and 3^j > 2^s, in exact integers",
            "For every word of length 2 <= s <= W_MAX with 3^j > 2^s: at least m good rotations, at most m - 1 good rotations ending in a one, the step after a good index is a one, the gap between consecutive good indices is at most log2(3) - 1 with equality exactly for adjacent indices, a good index entered by a one has a good predecessor, and the two double-counting identities class by class",
            "The recorded extremes of s #G_s / C(s,kmin(s)) and of ratios of consecutive class sizes"],
        "written_claims": ["Theorem 1 and its corollaries for all lengths"],
        "external_dependencies": [],
        "not_kernel_formalized": ["All of the above"],
        "not_proved": ["Any statement about individual Collatz trajectories, cycles or divergence", "Decay of the survivor coefficients at every length"],
        "commands": ["cargo run --release --locked --bin verify-survivor-ballot-bounds"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
