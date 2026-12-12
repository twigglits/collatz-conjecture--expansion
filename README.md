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
| `lean/SurvivorBallotBounds.lean`, `lean/SurvivorLocalLaw.lean`, `lean/challenge/` | Kernel proofs of the survivor counting bounds, and statement-only files to compare them with |
| `lean/FirstPassageCount.lean`, `docs/FIRST-PASSAGE-COUNT.md`, `docs/POWER-SAVING-DESCENT.md` | Kernel count of starts that fail to descend, and the written argument behind it |
| `docs/COEFFICIENT-STOPPING.md`, `docs/NATURAL-DENSITY-ALMOST-BOUNDED.md` | Finite coefficient-stopping certificate; written natural-density note |
| `docs/EXPLICIT-LOG-GAP.md`, `docs/NARROW-CYCLE-MASKS.md`, `docs/MASK-*.md`, `docs/MECHANICAL-MASKS.md`, `docs/FOLDED-CYCLES.md` | Cycle bounds and the notes their proofs cite |
| `docs/ORBIT-PACKING-BOOTSTRAP.md`, `docs/FINITE-PATH-PACKING.md` | Orbit packing bound |
| `docs/CONDITIONAL-FOURIER-OBSTRUCTION.md`, `docs/INTEGER-HORIZON-TRANSITION.md` | The two notes that motivated the survivor lane |
| `reports/`, `research_notes/` | Survey of published routes to the conjecture |
| `src/bin/verify-*.rs` | Rust verifiers; each writes `results/<lane>/verification.json` |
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
