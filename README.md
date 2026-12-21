# collatz-conjecture--expansion

An attempt to disprove or prove the positive-integer Collatz conjecture using
exact computation and formally checked arguments. No counterexample or
complete proof has been found.

**Read [ATTEMPT.md](ATTEMPT.md)**: what stands, the exact remaining gap, and
what was tried and removed. [MEMORY.md](MEMORY.md) is the dated research
handoff.

## Layout

| Path | Contents |
|---|---|
| `CollatzContradiction.lean`, `CollatzAffine.lean` | The conjecture stated in Lean, its equivalence with universal descent, the shortcut map and the affine residue-class identity |
| `CollatzCycleCriterion.lean`, `CollatzPacking.lean`, `CollatzRepetition.lean` | Cycle criterion, finite packing lemmas, parity-collision lemma |
| `docs/SURVIVOR-*.md`, `docs/DIGIT-RUN-LINEAGES.md` | Survivor counts: the current frontier |
| [Survivor progressions](docs/SURVIVOR-PROGRESSIONS.md), [rational cycle denominators](docs/RATIONAL-CYCLE-DENOMINATORS.md), [Lean](lean/SurvivorProgressions.lean), [Rust](src/bin/survivor-progressions.rs) | Written counts for prescribed parity prefixes, displacement residues and cancellation in rational cycles, with selected kernel lemmas and finite checks |
| [`docs/THREE-BLOCK-SURVIVORS.md`](docs/THREE-BLOCK-SURVIVORS.md), [`lean/ThreeBlockSurvivors.lean`](lean/ThreeBlockSurvivors.lean), [`src/bin/three-block-survivors.rs`](src/bin/three-block-survivors.rs) | Written bound of `O(X^(15/16))` starts with long stopping time in any interval of length `X`, using the p-adic subspace theorem |
| [`docs/SURVIVOR-ENERGY.md`](docs/SURVIVOR-ENERGY.md), [`lean/SurvivorEnergy.lean`](lean/SurvivorEnergy.lean), [`src/bin/survivor-energy.rs`](src/bin/survivor-energy.rs) | Written estimates for collision probabilities and largest cells in the next parity block |
| `lean/SurvivorBallotBounds.lean`, `lean/SurvivorLocalLaw.lean`, `lean/challenge/` | Kernel proofs of the survivor counting bounds, and statement-only files to compare them with |
| `lean/FirstPassageCount.lean`, `docs/FIRST-PASSAGE-COUNT.md`, `docs/POWER-SAVING-DESCENT.md` | Kernel count of starts that fail to descend, and the written argument behind it |
| `docs/COEFFICIENT-STOPPING.md`, `docs/NATURAL-DENSITY-ALMOST-BOUNDED.md` | Finite coefficient-stopping certificate; written natural-density note |
| `docs/EXPLICIT-LOG-GAP.md`, `docs/NARROW-CYCLE-MASKS.md`, `docs/MASK-*.md`, `docs/MECHANICAL-MASKS.md`, `docs/FOLDED-CYCLES.md` | Cycle bounds and the notes their proofs cite |
| [`docs/FULL-MASK-EXCLUSION.md`](docs/FULL-MASK-EXCLUSION.md), [`lean/MaskStencilBounds.lean`](lean/MaskStencilBounds.lean) | All-period exclusion of independent `21 → 12` masks, with kernel checks of the residue argument and numerical comparisons |
| [`docs/STRICT-FOLDED-CONVEXITY.md`](docs/STRICT-FOLDED-CONVEXITY.md), [`lean/StrictFoldedConvexity.lean`](lean/StrictFoldedConvexity.lean), [`lean/FoldedGapCover.lean`](lean/FoldedGapCover.lean) | Strictly increasing folded gaps and exclusion of odd spread below four through `2^16000` odd steps, with a native cover and [Rust replay](src/bin/folded-gap-cover.rs) |
| [`docs/NARROW-TRAJECTORIES.md`](docs/NARROW-TRAJECTORIES.md), [`lean/TrajectoryScaleBounds.lean`](lean/TrajectoryScaleBounds.lean) | A positive fraction of odd states above `2.668m` for long simple segments bounded below by `m` and for nontrivial cycles of minimum `m` |
| [`docs/FOUR-BLOCK-TRAJECTORIES.md`](docs/FOUR-BLOCK-TRAJECTORIES.md), [`lean/FourBlockTrajectories.lean`](lean/FourBlockTrajectories.lean), [`src/bin/four-block-trajectories.rs`](src/bin/four-block-trajectories.rs) | Frequencies of visits above `3m`, `3.116m` and `81m/16` for long segments of distinct consecutive odd iterates bounded below by sufficiently large `m` |
| [`docs/DICTIONARY-COST.md`](docs/DICTIONARY-COST.md), [`lean/DictionaryCost.lean`](lean/DictionaryCost.lean), [`src/bin/dictionary-cost.rs`](src/bin/dictionary-cost.rs) | An explicit multiplier for descent when few distinct blocks occur in a parity word, with an ineffective starting threshold |
| `docs/ORBIT-PACKING-BOOTSTRAP.md`, `docs/FINITE-PATH-PACKING.md` | Orbit packing bound |
| [`docs/SYNCHRONIZED-PACKING.md`](docs/SYNCHRONIZED-PACKING.md), `lean/SynchronizedPacking*.lean`, `src/bin/synchronized-packing.rs` | Reciprocal sum over the least odd representatives of all nonconverging merging classes |
| [`docs/EXTREMAL-PREDECESSORS.md`](docs/EXTREMAL-PREDECESSORS.md), [`lean/ExtremalPredecessors.lean`](lean/ExtremalPredecessors.lean), [`src/bin/extremal-predecessors.rs`](src/bin/extremal-predecessors.rs) | An equivalent criterion using the largest affine correction, and the possible changes of representative |
| [`docs/INITIAL-RISE-COMPARISONS.md`](docs/INITIAL-RISE-COMPARISONS.md), [`lean/InitialRiseComparisons.lean`](lean/InitialRiseComparisons.lean), [`src/bin/initial-rise-comparisons.rs`](src/bin/initial-rise-comparisons.rs) | Reducing comparisons after a long initial rise to smaller starts and counting survivors at Mersenne starts |
| `docs/CONDITIONAL-FOURIER-OBSTRUCTION.md`, `docs/INTEGER-HORIZON-TRANSITION.md` | The two notes that motivated the survivor lane |
| `reports/`, `research_notes/` | Survey of published routes to the conjecture |
| `src/bin/verify-*.rs` | Rust verifiers, most of which write `results/<lane>/verification.json` |
| `src/lean_kernel.rs`, `tools/lean-compare/`, `tests/lean-hostile/` | Checks on the Lean files of the survivor lane, and deliberately wrong files that test those checks |
| `src/bin/record-dependencies.rs`, `src/bin/reverify-records.rs` | Which records pin which files; rerun every verifier in a private copy |
| `collatz-context-summary/` | Explanatory reports about this repository |

## Build and check

Lean is pinned to 4.33.1 in `lean-toolchain`. The Lean files use no Mathlib
and no Lake project.

```sh
cargo build --release --locked --all-targets
cargo test --release --locked
lean lean/SurvivorBallotBounds.lean
lean lean/FirstPassageCount.lean
```

The full list of commands is in section 5 of [ATTEMPT.md](ATTEMPT.md).

## History

On 2026-12-12 the lanes that added little toward the conjecture were removed
from the working tree: bounded searches, the generalized `ax+c` study, three
abandoned chains of lanes, closed dead ends, and records with no research
content. Everything is in git at commit `8a37a48`. The audit is in
[collatz-context-summary/low-value-audit.md](collatz-context-summary/low-value-audit.md).
