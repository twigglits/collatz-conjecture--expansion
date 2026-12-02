//! Items of the Python script `verify_record_fair_transfer.py` that another script imports: the
//! commit of the Lean toolchain and `tail_moment`, with the constants `R` and `GEOM` it needs. The
//! importer is `verify_record_residue_response.py` (as `fair`).
#![allow(dead_code)]

use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::One;

/// The commit that the Lean version string must contain.
pub const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";

/// The moment constants of the script's geometric sums, written as integers.
pub const GEOM: [u64; 5] = [36, 1260, 89460, 9526860, 1352724660];

/// The ratio `R = 35/36`.
pub fn r() -> Fraction {
    Fraction::new(35, 36)
}

/// Python's `math.comb(n, k)`, which is 0 for `k > n`.
pub fn comb(n: u64, k: u64) -> BigUint {
    if k > n {
        return BigUint::from(0u8);
    }
    let k = k.min(n - k);
    let mut result = BigUint::one();
    for i in 1..=k {
        result = result * (n - k + i) / i;
    }
    result
}

/// The exact tail bound `R^(N+1) * sum_{l<=k} C(k,l) (N+1)^(k-l) GEOM[l]` for `k <= 4`.
pub fn tail_moment(n: u64, k: u32) -> Fraction {
    let next = n.checked_add(1).expect("no overflow");
    let base = BigInt::from(next);
    let total: Fraction = (0..=k)
        .map(|ell| {
            let term = BigInt::from(comb(u64::from(k), u64::from(ell)))
                * base.pow(k - ell)
                * BigInt::from(GEOM[usize::try_from(ell).expect("small")]);
            Fraction::from_int(term)
        })
        .sum();
    r().pow(i64::try_from(next).expect("small")) * total
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Values of Python's `tail_moment` (run on 2026-12-02).
    #[test]
    fn small_tail_moments_match_python() {
        let cases = [
            (0, 0, "35"),
            (1, 1, "45325/36"),
            (2, 2, "7245875/81"),
            (5, 3, "576040754515625/60466176"),
            (10, 4, "1236425791618408056640625/914039610015744"),
        ];
        for (n, k, text) in cases {
            assert_eq!(tail_moment(n, k).to_string(), text, "{n} {k}");
        }
    }

    /// For `N = 2048`, the arguments of the importing script: leading digits, digit counts and
    /// residues modulo 1000000007 of Python's numerators and denominators.
    #[test]
    fn large_tail_moments_match_python() {
        let cases = [
            (0, "62434246355975888022", 3164, 569797628, "20301193533716037248", 3188, 653480929),
            (1, "32528242351463437659", 3167, 864562116, "50752983834290093122", 3187, 413370234),
            (2, "67808523848051936487", 3170, 233688697, "50752983834290093122", 3187, 413370234),
            (4, "29493514909618712829", 3177, 428870272, "50752983834290093122", 3187, 413370234),
        ];
        let p = BigInt::from(1_000_000_007u64);
        for (k, top, top_len, top_mod, bottom, bottom_len, bottom_mod) in cases {
            let v = tail_moment(2048, k);
            let (a, b) = (v.numerator().to_string(), v.denominator().to_string());
            assert!(a.starts_with(top) && a.len() == top_len, "{k}");
            assert!(b.starts_with(bottom) && b.len() == bottom_len, "{k}");
            assert_eq!(v.numerator() % &p, BigInt::from(top_mod));
            assert_eq!(v.denominator() % &p, BigInt::from(bottom_mod));
        }
    }

    #[test]
    fn binomials() {
        assert_eq!(comb(10, 3), BigUint::from(120u32));
        assert_eq!(comb(5, 7), BigUint::from(0u32));
        assert_eq!(comb(0, 0), BigUint::from(1u32));
    }
}
