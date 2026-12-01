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
//!
//! The full run also checks lean/SurvivorBallotBounds.lean, the kernel
//! proof of Theorem 1 for all lengths and of the same bounds for the walk
//! read backwards, with the shared check of src/lean_kernel.rs. That check
//! accepts only the version of the file whose digest is recorded here,
//! applies static checks to its source, compiles a temporary copy followed
//! by its own commands, and requires the recorded statements, the axioms
//! propext, Classical.choice and Quot.sound at most, and no other output.
//! It is not a defence against an arbitrary hostile Lean file; see the
//! module. The Lean kernel also evaluates `G`, `choose` and `GR` at small
//! arguments against the values computed here. `--checks-only` and
//! `--quick` do not run Lean.
//! No Collatz proof.

use collatz_search::lean_kernel::Root;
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
/// The Lean file with the kernel proof of Theorem 1; the SHA-256 digest of the one version of
/// it that this program accepts; and its root theorems with the statements that Lean must
/// report for them (`#check`, white space normalised) and the digests of the statements printed
/// with `pp.all`. A changed Lean file must be read again before these constants are updated.
const LEAN: &str = "lean/SurvivorBallotBounds.lean";
/// The shared program that checks the Lean file.
const LEAN_CHECK: &str = "src/lean_kernel.rs";
const LEAN_SHA256: &str = "ec325a08a3bf1af08baec760a628071acb741f97c07ffa107027e22740a5157e";
const LEAN_ROOTS: [Root; 20] = [
    Root {
        name: "Walk.good_count_lower",
        statement: "∀ {W : Nat → Nat} {up : Nat → Bool} {N s p q P Q : Nat}, SurvivorBallot.Walk W up N s p q P Q → 0 < s → 3 * s ≤ N → Q * q ^ SurvivorBallot.cnt (SurvivorBallot.Good W s) 0 s ≤ p ^ SurvivorBallot.cnt (SurvivorBallot.Good W s) 0 s * P",
        explicit_sha256: "0f147f7f763f3ce0d915a41243397d4ecc7ded2d8baf665a31dab6615fff8d5c",
    },
    Root {
        name: "Walk.good1_count_upper",
        statement: "∀ {W : Nat → Nat} {up : Nat → Bool} {N s p q P Q : Nat}, SurvivorBallot.Walk W up N s p q P Q → 0 < s → 3 * s ≤ N → p ^ SurvivorBallot.cnt (SurvivorBallot.Good1 W up s) 0 s * P ≤ Q * q ^ SurvivorBallot.cnt (SurvivorBallot.Good1 W up s) 0 s",
        explicit_sha256: "3ccebc96aef4fa7dbe9de587d2d5bd22139c0d8693796179539a748b4e8f1c1d",
    },
    Root {
        name: "goodRot_lower",
        statement: "∀ (w : List Bool), 0 < w.length → 2 ^ w.length < 3 ^ SurvivorBallot.lones w → 3 ^ SurvivorBallot.lones w * 2 ^ SurvivorBallot.goodRot w ≤ 3 ^ SurvivorBallot.goodRot w * 2 ^ w.length",
        explicit_sha256: "05a0535ad2eee3d242771d2bbba69619ff2b8c19f35d1900b2db7581135208d1",
    },
    Root {
        name: "goodRot1_upper",
        statement: "∀ (w : List Bool), 0 < w.length → 2 ^ w.length < 3 ^ SurvivorBallot.lones w → 3 ^ SurvivorBallot.goodRot1 w * 2 ^ w.length ≤ 3 ^ SurvivorBallot.lones w * 2 ^ SurvivorBallot.goodRot1 w",
        explicit_sha256: "0ebd7327bb8cf68ac8ae766e5ab2885ed4c2cd6d9a6feeb3819c267ed85aa217",
    },
    Root {
        name: "goodRot_ge",
        statement: "∀ (w : List Bool) (m : Nat), 0 < w.length → 2 ^ w.length < 3 ^ SurvivorBallot.lones w → 1 ≤ m → 3 ^ (m - 1) * 2 ^ w.length < 3 ^ SurvivorBallot.lones w * 2 ^ (m - 1) → m ≤ SurvivorBallot.goodRot w",
        explicit_sha256: "f6f20e7a8064fa28f9b0c6b74cacf64729e43572ef5298a87eb9e5460f496a00",
    },
    Root {
        name: "goodRot1_le",
        statement: "∀ (w : List Bool) (m s j : Nat), w.length = s + 1 → SurvivorBallot.lones w = j + 1 → 2 ^ s < 3 ^ j → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → SurvivorBallot.goodRot1 w ≤ m",
        explicit_sha256: "91b8c4b5c67aed05f3ecd72cec321b93cb044767066f3bfec0f8172903301945",
    },
    Root {
        name: "ballot_lower",
        statement: "∀ (s j m : Nat), 0 < s → 2 ^ s < 3 ^ j → 1 ≤ m → 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) → m * SurvivorBallot.choose s j ≤ s * SurvivorBallot.G s j",
        explicit_sha256: "855b20f82d5cf16799f24fc37dd2d2d9952ff909bb89d7fb247400f901658d1c",
    },
    Root {
        name: "ballot_upper",
        statement: "∀ (s j m : Nat), 2 ^ s < 3 ^ j → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → (s + 1) * SurvivorBallot.G s j ≤ m * SurvivorBallot.choose (s + 1) (j + 1)",
        explicit_sha256: "622942e61130834cf6efe270b9c72f2b8e6465d9ec79494a2e012de8910f9a24",
    },
    Root {
        name: "ballot_upper'",
        statement: "∀ (s j m : Nat), 2 ^ s < 3 ^ j → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → (j + 1) * SurvivorBallot.G s j ≤ m * SurvivorBallot.choose s j",
        explicit_sha256: "9d6365efefcb81840aeefadf2614b0b77cdb7c0994a41e11da2a22cf39999adb",
    },
    Root {
        name: "ballot_bounds",
        statement: "∀ (s j : Nat), j < s → 2 ^ s < 3 ^ j → ∃ m, 1 ≤ m ∧ 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) ∧ 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s ∧ m * SurvivorBallot.choose s j ≤ s * SurvivorBallot.G s j ∧ (j + 1) * SurvivorBallot.G s j ≤ m * SurvivorBallot.choose s j",
        explicit_sha256: "2f28476539b39517b16ac9bbdc76eb84988cdbeb50e1bc0c5fcb7716770f5dc1",
    },
    Root {
        name: "m_unique",
        statement: "∀ (s j m m' : Nat), 1 ≤ m → 1 ≤ m' → 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → 3 ^ (m' - 1) * 2 ^ s < 3 ^ j * 2 ^ (m' - 1) → 3 ^ j * 2 ^ m' < 3 ^ m' * 2 ^ s → m = m'",
        explicit_sha256: "f5c419e25999e66acc210a1fd94a54c77a577332e7af13655aba4362da565266",
    },
    Root {
        name: "m_is_largest",
        statement: "∀ (s j m n : Nat), 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → 1 ≤ n → 3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1) → n ≤ m",
        explicit_sha256: "fa34b725a37f9f694007d1839978c717f0e849a6dac3c33aecdf3f4e4644264a",
    },
    Root {
        name: "m_note_form",
        statement: "∀ (s j n : Nat), 1 ≤ n → n ≤ j + 1 → n ≤ s + 1 → (3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1) ↔ 2 ^ (s + 1 - n) < 3 ^ (j + 1 - n))",
        explicit_sha256: "60bd194c828b5a0aa1be27da57690a34c2094f12b56684771cd82db6eb8c1fd5",
    },
    Root {
        name: "goodRotR_lower",
        statement: "∀ (w : List Bool), 0 < w.length → 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → 2 ^ w.length ≤ 2 ^ SurvivorBallot.goodRotR w * 3 ^ SurvivorBallot.lzeros w",
        explicit_sha256: "fb8c234307451fb76b334837a2c3ff28afebc9040510b812816e4a4ed973a7ab",
    },
    Root {
        name: "goodRotR1_upper",
        statement: "∀ (w : List Bool), 0 < w.length → 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → 2 ^ SurvivorBallot.goodRotR1 w * 3 ^ SurvivorBallot.lzeros w ≤ 2 ^ w.length",
        explicit_sha256: "a689cef6a919dbe266fc18530ba1d82cfbe59b2c85a863a886821fcd3c2e2e3a",
    },
    Root {
        name: "goodRotR_ge",
        statement: "∀ (w : List Bool) (m : Nat), 0 < w.length → 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → 1 ≤ m → 2 ^ (m - 1) * 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → m ≤ SurvivorBallot.goodRotR w",
        explicit_sha256: "96c3b2bf75d1f988c3d666f9cbf49f80502eba9e73fcfcef998f65f43b235072",
    },
    Root {
        name: "goodRotR1_le",
        statement: "∀ (w : List Bool) (m n B : Nat), w.length = n + 1 → SurvivorBallot.lzeros w = B → 3 ^ B < 2 ^ n → 2 ^ n < 2 ^ m * 3 ^ B → SurvivorBallot.goodRotR1 w ≤ m",
        explicit_sha256: "dea3c9277b0e2005c9c5805125e08de219a1e701f8a778764c6e5936a5c9ade3",
    },
    Root {
        name: "rballot_lower",
        statement: "∀ (A B m : Nat), 0 < A + B → 3 ^ B < 2 ^ (A + B) → 1 ≤ m → 2 ^ (m - 1) * 3 ^ B < 2 ^ (A + B) → m * SurvivorBallot.choose (A + B) A ≤ (A + B) * SurvivorBallot.GR A B",
        explicit_sha256: "39dab540ffabd250e5509c6af80b16a40bf4de795ab7bf067e1da2446b30681e",
    },
    Root {
        name: "rballot_upper",
        statement: "∀ (A B m : Nat), 3 ^ B < 2 ^ (A + B) → 2 ^ (A + B) < 2 ^ m * 3 ^ B → (A + B + 1) * SurvivorBallot.GR A B ≤ m * SurvivorBallot.choose (A + B + 1) (A + 1)",
        explicit_sha256: "cab2b5560ddb7def5a201904459d49aca78b931dca32a0d80995c29cc9037307",
    },
    Root {
        name: "rballot_upper'",
        statement: "∀ (A B m : Nat), 3 ^ B < 2 ^ (A + B) → 2 ^ (A + B) < 2 ^ m * 3 ^ B → (A + 1) * SurvivorBallot.GR A B ≤ m * SurvivorBallot.choose (A + B) A",
        explicit_sha256: "3d2f8fe23216f57dbbe94431ebeb6fa11f8fddf6f77a40f0b89568ca95a96b20",
    },
];
/// `G s j`, `choose s j` and `GR A B` are evaluated by the Lean kernel for all j <= s <=
/// LEAN_SPOT_MAX and all A + B <= LEAN_SPOT_MAX, and compared with the values computed here.
const LEAN_SPOT_MAX: usize = 9;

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

/// #G_(s,j) for j <= s <= max_s, by the recursion on prefixes with machine integers.
fn small_survivor_counts(max_s: usize) -> Vec<Vec<u64>> {
    let mut rows: Vec<Vec<u64>> = vec![vec![1]];
    for s in 1..=max_s {
        let prev = &rows[s - 1];
        let mut cur = vec![0u64; s + 1];
        for (k, slot) in cur.iter_mut().enumerate() {
            if 3u128.pow(k as u32) > 2u128.pow(s as u32) {
                *slot = (if k < prev.len() { prev[k] } else { 0 }) + (if k >= 1 { prev[k - 1] } else { 0 });
            }
        }
        rows.push(cur);
    }
    rows
}

/// The number of words with A ones and B zeros all of whose nonempty prefixes, of length i with
/// b zeros, have 3^b < 2^i: entry [A + B][B], for A + B <= max_n.
fn small_reverse_counts(max_n: usize) -> Vec<Vec<u64>> {
    let mut rows: Vec<Vec<u64>> = vec![vec![1]];
    for n in 1..=max_n {
        let prev = &rows[n - 1];
        let mut cur = vec![0u64; n + 1];
        for (b, slot) in cur.iter_mut().enumerate() {
            if 3u128.pow(b as u32) < 2u128.pow(n as u32) {
                *slot = (if b < prev.len() { prev[b] } else { 0 }) + (if b >= 1 { prev[b - 1] } else { 0 });
            }
        }
        rows.push(cur);
    }
    rows
}

fn small_binomial(n: usize, k: usize) -> u64 {
    let mut x = 1u64;
    for i in 0..k {
        x = x * (n - i) as u64 / (i + 1) as u64;
    }
    x
}

/// The kernel proof is checked by `collatz_search::lean_kernel::kernel_check`; see that module
/// for what the check does and does not establish. In addition the Lean kernel evaluates
/// `G s j`, `choose s j` and `GR A B` at small arguments, and the values must be the ones
/// computed here.
fn kernel_check(root: &Path, out: &Path) -> Value {
    let counts = small_survivor_counts(LEAN_SPOT_MAX);
    let mut extra = String::new();
    let mut spots = 0u64;
    for (s, row) in counts.iter().enumerate().skip(1) {
        for (j, value) in row.iter().enumerate() {
            extra.push_str(&format!("example : SurvivorBallot.G {s} {j} = {value} := by decide +kernel\n"));
            extra.push_str(&format!("example : SurvivorBallot.choose {s} {j} = {} := by decide +kernel\n", small_binomial(s, j)));
            spots += 2;
        }
    }
    let reverse = small_reverse_counts(LEAN_SPOT_MAX);
    for (n, row) in reverse.iter().enumerate().skip(1) {
        for (b, value) in row.iter().enumerate() {
            extra.push_str(&format!("example : SurvivorBallot.GR {} {b} = {value} := by decide +kernel\n", n - b));
            spots += 1;
        }
    }
    let mut kernel = collatz_search::lean_kernel::kernel_check(root, LEAN, LEAN_SHA256, "SurvivorBallot", &LEAN_ROOTS, &extra, &out.join("axioms.txt"));
    kernel["values_of_G_choose_and_GR_evaluated_by_the_kernel"] = json!(spots);
    kernel["for_lengths_up_to"] = json!(LEAN_SPOT_MAX);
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
    if args.len() == 2 && args[1] == "--lean-constants" {
        // After a changed Lean file has been read again: print the constants to paste above.
        let names: Vec<&str> = LEAN_ROOTS.iter().map(|r| r.name).collect();
        print!("{}", collatz_search::lean_kernel::constants(&root(), LEAN, "SurvivorBallot", &names));
        return;
    }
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
    let kernel = kernel_check(&root, &out);
    let mut hashes = Map::new();
    for f in [DOC, SELF, LEAN, LEAN_CHECK, &format!("{OUT}/axioms.txt"), &format!("{OUT}/finite-checks.json")] {
        hashes.insert(f.to_string(), Value::from(sha(&root.join(f))));
    }
    let summary = json!({"lengths_up_to": s_max, "classes_checked": checks["classes"]["classes_checked"],
        "word_lengths": [2, w_max]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": kernel,
        "finite_summary": summary,
        "kernel_checked_claims": [
            "The bounds of Theorem 1 in integers, for all 1 <= j < s (ballot_bounds, m_unique, m_is_largest, m_note_form): for j < s with 2^s < 3^j there is exactly one m >= 1 with (3/2)^(m-1) < 3^j / 2^s < (3/2)^m; it is the largest n >= 1 with 2^(s+1-n) < 3^(j+1-n); and m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j)",
            "The cycle lemma for a periodic walk in natural-number weights with one up-step ratio p/q and period ratio Q/P (Walk.good_count_lower, Walk.good1_count_upper)",
            "The same bounds for the walk read backwards, steps 1 and log2(3) - 1 (rballot_lower, rballot_upper, rballot_upper', and for single words goodRotR_lower, goodRotR1_upper, goodRotR_ge, goodRotR1_le): with W the number of words with A ones and B zeros all of whose nonempty prefixes have 3^(zeros) < 2^(length), and 2^(m-1) 3^B < 2^(A+B) < 2^m 3^B, m C(A+B,A) <= (A+B) W and (A+1) W <= m C(A+B,A)",
            "The cycle lemma for every word of every length (goodRot_lower, goodRot1_upper, goodRot_ge, goodRot1_le): with 2^s < 3^j, among the s rotation positions at least m give a survivor, and the number n of those whose rotation ends in a one satisfies (3/2)^n <= 3^j / 2^s",
            "The values of G s j, choose s j and GR A B for all j <= s <= LEAN_SPOT_MAX and A + B <= LEAN_SPOT_MAX, evaluated by the Lean kernel and equal to the values computed natively"],
        "certified_finite_claims": [
            "Theorem 1, m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j), for every class with 1 <= j < s <= S_MAX and 3^j > 2^s, in exact integers",
            "For every word of length 2 <= s <= W_MAX with 3^j > 2^s: at least m good rotations, at most m - 1 good rotations ending in a one, the step after a good index is a one, the gap between consecutive good indices is at most log2(3) - 1 with equality exactly for adjacent indices, a good index entered by a one has a good predecessor, and the two double-counting identities class by class",
            "The recorded extremes of s #G_s / C(s,kmin(s)) and of ratios of consecutive class sizes"],
        "written_claims": ["Theorem 1 and its corollaries for all lengths"],
        "external_dependencies": [],
        "not_kernel_formalized": ["Corollaries 2 to 4 of the note", "The sentence of Theorem 1 about the all-ones class j = s", "The description of m as floor(eta / (log2(3) - 1)) + 1 with real numbers", "The version for arbitrary real steps u, d (Theorem 5 of docs/SURVIVOR-DECAY-EVERY-LENGTH.md); the Lean file covers the two walks that are used", "The correspondence between the Lean definitions and the notes, which rests on reading the definitions", "The finite checks of this computation, which are native"],
        "not_proved": ["Any statement about individual Collatz trajectories, cycles or divergence", "Decay of the survivor coefficients at every length"],
        "commands": ["cargo run --release --locked --bin verify-survivor-ballot-bounds", "lean lean/SurvivorBallotBounds.lean"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "kernel_roots": LEAN_ROOTS.len(), "conjecture_status": "unresolved"})));
}
