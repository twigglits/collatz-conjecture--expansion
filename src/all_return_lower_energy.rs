//! Items of `verify_all_return_lower_energy.py` that `verify_lower_return_clock_moments.py`
//! imported: `SOURCES`.
#![allow(dead_code)]

/// The Lean files that `verify_all_return_lower_energy.py` builds: the thirteen of
/// `verify_lower_return_energy.py` and then the three files it adds itself.
pub const SOURCES: [&str; 16] = [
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
    "lean/ReturnSlopeOccupation.lean",
    "lean/ReturnAncestralOverlap.lean",
    "lean/AllReturnLowerEnergy.lean",
];
