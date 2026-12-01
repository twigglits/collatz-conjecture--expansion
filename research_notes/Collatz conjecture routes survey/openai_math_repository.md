# The `openai/math` repository: is anything in it usable for Collatz? (checked 1 December 2026)

Checked directly through the GitHub API, read-only. Nothing from it was copied into this project.

## What the repository is

- `https://github.com/openai/math`, Apache-2.0, last pushed 2026-11-25, about 1 GB.
- Its README: "mathematical manuscripts and supporting proof artifacts produced by an unnamed internal OpenAI model". The catalogue has 730 manuscripts in 375 result families (two more families were added on 2026-11-24).
- The README is explicit about status: the collection "includes results at different stages of verification"; "Not all have accompanying Lean formalizations"; "Some of the unformalized results could have issues"; the manuscripts "are best understood as a form of raw research data, rather than polished academic papers". About 42% of the top-line results are formalised in Lean.
- Lean setup: one library under `lean/`, toolchain `leanprover/lean4:v4.34.1`, Mathlib, and one "Comparator challenge" per formalised result (`lean/ComparatorChallenges/*.lean` with a `.json` configuration).

## What was searched

- `CONTENTS.md` (the manuscript map with every abstract, 648 KB), `overview.tex` (326 KB), `history.md`, and GitHub code search over the repository.
- Search terms, all with zero relevant hits: Collatz, 3x+1, Syracuse, stopping time, powers of 2 / powers of 3, binary or ternary digits, linear forms in logarithms, Baker, p-adic logarithm, S-unit, abc conjecture, Pillai, Waring, fractional part, continued fraction.
- All 375 family titles were read.

## Findings

1. **There is no Collatz result in the repository**, and none on the neighbouring topics this project depends on (digits of powers of 3 in base 2, 2-adic approximation of `h*3^(-n)`, linear forms in 2-adic logarithms).
2. **Nearest items, and why they do not give a route** (assessment from titles, abstracts and one introduction; the proofs themselves were not read):
   - *Family 017, "The irrationality exponent of π is 2"* (Lean formalised; challenge `PiExponent.lean`). The introduction describes an interpolation-determinant argument in the style of Roth and Laurent: several exceptionally good approximations with separated denominators, a multivariable interpolation theorem on logarithmic curves, and two incompatible estimates for a determinant. The bound is not effective. It concerns one fixed number. An analogue for `log 3 / log 2` is not in the repository; if it existed it would sharpen lower bounds for the length of a nontrivial cycle but would not exclude cycles. This project's barrier is of a different kind: it needs a bound uniform over `2^a` different 2-adic numbers `log_3(h/x)`, which is an abc-type statement, and by the project's own estimate even abc would not give a power saving.
   - *Families 148 and 153* (dimension formula for all self-similar measures on the line; classification of Bernoulli convolutions). Closest in spirit, because they claim to remove separation (Diophantine) hypotheses for random sums with overlaps. They are statements about measures (dimension, absolute continuity), not about every orbit of a map, and the measures are real, not 2-adic or 3-adic.
   - *Family 022* (weak inhomogeneous Duffin–Schaeffer): a metric statement, for almost every number.
   - *Families 004, 206, 242, 376* (undecidability results): they do not concern the specific map `3x+1`.
3. **The verification method is the useful part for this project.** Every formalised result is checked with Lean's `comparator`: a small trusted *challenge* file states the theorem (with `sorry`) and the definitions it needs; the *solution* module proves a theorem of the same name; the tool exports both and checks that the solution's statement is the challenge's statement as a kernel term, that only the permitted axioms are used, and that the kernel (optionally a second, independent kernel) accepts the proof. Per its README, comparator was merged into Lean core in release 4.35.0 as `lake comparator` and `lake check`; the standalone tool needs `landrun` (a Linux sandbox) and `lean4export`.
   - This is the standard answer to the weakness that seven referees found in this project's own checker (`src/lean_kernel.rs`), which compares printed statements and scans the text. With a challenge file, tricks inside the proof file (rogue instances, hidden keywords, macros) cannot change the statement that is checked, because the statement is elaborated from the challenge file alone.
   - Adopting it here would need: a `lakefile` for the two Lean files, challenge files holding the definitions and the root statements, and a toolchain at 4.35 or later (the project pins 4.33.1). The sandbox part is Linux-only; on macOS the comparison could still be run, without the protection against a proof file that attacks the build itself.

## Sources

- Repository README, `CONTENTS.md`, `history.md`, `overview.tex`, `lean/README.md`, `lean/ComparatorChallenges/README.md`, `lean/ComparatorChallenges/AbhyankarSathaye.{json,lean}`, `lean/docs/017.md`, and the source of the family 017 manuscript, all at `https://github.com/openai/math` (state of 2026-11-25).
- Comparator README: `https://github.com/leanprover/comparator`.

## Not checked

- No proof in the repository was read or verified; the statements above about what the manuscripts prove are the repository's own.
- The Lean library was not built.
