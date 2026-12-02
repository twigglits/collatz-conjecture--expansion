//! The value of `SOURCES` in `verify_signed_arrival_windows.py`, which that script builds as
//! `[*CLOCK_SOURCES, SOURCE]`: the list `SOURCES` of `verify_gradient_clock_obstruction.py` followed by
//! `lean/SignedArrivalWindows.lean`. `verify_prearrival_deficit_transfer.py` imported it.
#![allow(dead_code)]

pub const SOURCES: [&str; 8] = [
    "CollatzAffine.lean",
    "CollatzPacking.lean",
    "lean/CoalescenceTail.lean",
    "lean/EscapeWeightRefinements.lean",
    "lean/IntegerReturnCesaro.lean",
    "lean/AnnulusTimeBudgets.lean",
    "lean/GradientClockObstruction.lean",
    "lean/SignedArrivalWindows.lean",
];
