//! Items of `verify_return_slope_tilt.py` that `verify_return_slope_occupation.py` and
//! `verify_return_ancestral_overlap.py` imported: `SOURCES` and `solve_walk`.
#![allow(dead_code)]

use collatz_search::python_fraction::Fraction;

/// The Lean files that `verify_return_slope_tilt.py` builds, in its literal `SOURCES` list.
pub const SOURCES: [&str; 7] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    "lean/ReturnCorrectionMoments.lean",
    "lean/ReturnSlopeTilt.lean",
];

/// The solution `[left, f(1), ..., f(K-1), right]` of `f(j) - p*f(j+1) - (1-p)*f(j-1) = costs[j-1]`.
pub fn solve_walk(k: usize, p: &Fraction, left: &Fraction, right: &Fraction, costs: &[Fraction]) -> Vec<Fraction> {
    let n = k - 1;
    let lower = -(Fraction::one() - p);
    let upper = -p.clone();
    let mut diag = vec![Fraction::one(); n];
    let mut rhs: Vec<Fraction> = costs.to_vec();
    rhs[0] -= &lower * left;
    rhs[n - 1] -= &upper * right;
    for j in 1..n {
        let ratio = &lower / &diag[j - 1];
        let d = &ratio * &upper;
        diag[j] -= d;
        let r = &ratio * &rhs[j - 1];
        rhs[j] -= r;
    }
    let mut solution = vec![Fraction::zero(); n];
    solution[n - 1] = &rhs[n - 1] / &diag[n - 1];
    for j in (0..n - 1).rev() {
        solution[j] = (&rhs[j] - &upper * &solution[j + 1]) / &diag[j];
    }
    let mut all = vec![left.clone()];
    all.extend(solution);
    all.push(right.clone());
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(n: i64, d: i64) -> Fraction {
        Fraction::new(n, d)
    }

    fn ints(v: &[i64]) -> Vec<Fraction> {
        v.iter().map(|&c| Fraction::from_int(c)).collect()
    }

    #[test]
    fn solve_walk_matches_python() {
        // Python: solve_walk(5, F(3,4), 0, 0, [1,0,0,0])
        let a = solve_walk(5, &f(3, 4), &f(0, 1), &f(0, 1), &ints(&[1, 0, 0, 0]));
        let want = [f(0, 1), f(160, 121), f(52, 121), f(16, 121), f(4, 121), f(0, 1)];
        assert_eq!(a, want);
        // Python: solve_walk(4, F(1,2), 1, 0, [0,0,0])
        let b = solve_walk(4, &f(1, 2), &f(1, 1), &f(0, 1), &ints(&[0, 0, 0]));
        assert_eq!(b, [f(1, 1), f(3, 4), f(1, 2), f(1, 4), f(0, 1)]);
        // Python: solve_walk(6, F(1,4), F(1,3), 2, [1,2,3,4,5])
        let c = solve_walk(6, &f(1, 4), &f(1, 3), &f(2, 1), &ints(&[1, 2, 3, 4, 5]));
        let want = [f(1, 3), f(1167, 364), f(712, 91), f(383, 28), f(1751, 91), f(7255, 364), f(2, 1)];
        assert_eq!(c, want);
    }

    #[test]
    fn sources_are_the_seven_lean_files() {
        assert_eq!(SOURCES.len(), 7);
        assert_eq!(SOURCES[0], "CollatzAffine.lean");
        assert_eq!(SOURCES[6], "lean/ReturnSlopeTilt.lean");
    }
}
