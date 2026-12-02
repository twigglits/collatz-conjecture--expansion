//! Items of `verify_lower_return_energy.py` that other verifiers imported
//! (`verify_all_return_lower_energy.py`, `verify_lower_return_clock_moments.py`): `SOURCES`
//! and `power`.
#![allow(dead_code)]

use crate::return_affine_budget::{power_bounds, precision};
use collatz_search::python_fraction::Fraction;

/// The Lean files that `verify_lower_return_energy.py` builds. That script builds the list as
/// `[*AFFINE_SOURCES, "lean/ReturnSlopeTilt.lean", "lean/LowerReturnEnergy.lean"]`, where
/// `AFFINE_SOURCES` is the `SOURCES` list of `verify_return_affine_budget.py` (ten files and
/// `lean/ReturnAffineBudget.lean`).
pub const SOURCES: [&str; 13] = [
    "CollatzAffine.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/CountReturnControl.lean",
    "lean/CountReturnClock.lean",
    "lean/ReturnCorrectionMoments.lean",
    "lean/OrderedWeightDrift.lean",
    "lean/ReversalPersistence.lean",
    "lean/ReturnImageBounds.lean",
    "lean/BinaryImageEnergy.lean",
    "lean/ReturnAffineBudget.lean",
    "lean/ReturnSlopeTilt.lean",
    "lean/LowerReturnEnergy.lean",
];

/// `power(value, eta)`: the pair `(lo, hi)` of fractions enclosing `value ** eta`.
pub fn power(value: &Fraction, eta: &Fraction) -> (Fraction, Fraction) {
    let (lo, hi) = power_bounds(value.numerator(), value.denominator(), eta);
    (Fraction::new(lo, precision()), Fraction::new(hi, precision()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn power_matches_python() {
        let (lo, hi) = power(&Fraction::new(7, 2), &Fraction::new(1, 2));
        assert_eq!(lo.to_string(), "131647865725181/70368744177664");
        assert_eq!(hi.to_string(), "526591462900725/281474976710656");
        let (lo, hi) = power(&Fraction::from_int(31), &Fraction::new(3, 4));
        assert_eq!(lo.to_string(), "3697950234002915/281474976710656");
        assert_eq!(hi.to_string(), "924487558500729/70368744177664");
        assert_eq!(SOURCES.len(), 13);
    }
}
