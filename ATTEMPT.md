# Attempt to disprove or prove the positive-integer Collatz conjecture

No positive-integer counterexample and no complete proof has been found.
Nothing in this repository is a proof of the conjecture.

This file was shortened on 2026-12-12, when the lanes that added little
toward the conjecture were removed from the working tree. The earlier text
(4,447 lines, one paragraph per lane) and every removed file are in git at
commit `8a37a48`:

```sh
git show 8a37a48:ATTEMPT.md
git show 8a37a48:docs/MINIMUM-ROOT-SPINE.md     # any removed file, same way
```

The audit behind the removal, with the tier of every file, is in
[collatz-context-summary/low-value-audit.md](collatz-context-summary/low-value-audit.md).

## 1. The problem

`C(n) = 3n+1` for odd `n` and `n/2` for even `n`; the shortcut map is
`U(n) = (3n+1)/2` for odd `n` and `n/2` for even `n`. The conjecture says
every positive integer reaches 1.

- [`CollatzContradiction.lean`](CollatzContradiction.lean) states the
  conjecture and proves in the kernel that it is equivalent to "every
  `n > 1` has an iterate below `n`", in ordinary and shortcut form.
- [`CollatzAffine.lean`](CollatzAffine.lean) has the definitions `U`,
  `orbit`, `wt` and the identity
  `U^k(2^k q + s) = 3^(wt k s) q + U^k(s)`.

A counterexample must either enter a nontrivial positive cycle or have an
unbounded orbit. For a positive halving word with `k` odd steps and total
halving count `H`, put `D = 2^H - 3^k` and
`W = sum_i 3^(k-1-i) 2^(h_0+...+h_(i-1))`. The word gives a positive integer
cycle exactly when `D > 0` and `D` divides `W`
([`CollatzCycleCriterion.lean`](CollatzCycleCriterion.lean), kernel).

Published context that this project does not improve: every `n < 2^71`
reaches 1 ([Barina 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0));
almost all orbits attain almost bounded values in logarithmic density
(Tao 2019); a nontrivial cycle has at least 92 descent segments
([Hercher 2023](https://arxiv.org/abs/2201.00406)).

## 2. What stands

"Kernel" means proved in core Lean 4 with the standard axioms. "Written"
means a proof in a note that no person has refereed; model referees read
some of them. Kernel lemmas do not certify the written arguments that use
them.

### 2.1 Survivor counts (the current frontier, 2026-11-27 to 12-02)

A survivor of length `t` is a parity word for `U` with `3^(ones) > 2^(length)`
on every prefix: a residue class modulo `2^t` whose coefficient stopping time
exceeds `t`. `G_(s,j)` is the set of survivors of length `s` with `j` ones,
`G_s` their union, `beta = log2 3`, `gamma = H_2(log_3 2) = 0.94995...`.

- **Kernel** ([`lean/SurvivorBallotBounds.lean`](lean/SurvivorBallotBounds.lean),
  57 root theorems; note [SURVIVOR-BALLOT-BOUNDS](docs/SURVIVOR-BALLOT-BOUNDS.md)).
  For `1 <= j < s` with `3^j > 2^s` and
  `m = floor((j*beta - s)/(beta - 1)) + 1`:
  `m*C(s,j)/s <= #G_(s,j) <= m*C(s,j)/(j+1)`. Hence
  `C(s,K) <= s*#G_s <= 30*C(s,K)` with `K` least such that `3^K > 2^s`, so
  `#G_s` is of order `2^(gamma*s) / s^(3/2)`. The same file has the cut
  formula for completions and the zero law: a uniformly chosen completion
  begins with a zero with probability at least `49/505`.
  [`lean/SurvivorLocalLaw.lean`](lean/SurvivorLocalLaw.lean) has the first
  local law. Both files are also compared, as kernel terms, with the
  statement-only files in [`lean/challenge/`](lean/challenge)
  (`tools/lean-compare`, `src/lean_kernel.rs`, test data in
  `tests/lean-hostile`). To see what is proved, read the 17 KB challenge
  file, not the 172 KB proof file.
- **Written.** `M(t,L)` counts the `N < 2^t` whose first `t+L` parities form
  a survivor; the density prediction is `P(t,L) = #G_(t+L) / 2^L`.
  - Most lengths ([SURVIVOR-COUNT-MOST-LENGTHS](docs/SURVIVOR-COUNT-MOST-LENGTHS.md)):
    `M/P = 1 + O(t^-kappa)` for `L <= c*log2 t`, `c < 0.4517`, for all `t`
    outside `O(X^(1-kappa))` lengths below `X`.
  - Every length ([SURVIVOR-DECAY-UNIFORM](docs/SURVIVOR-DECAY-UNIFORM.md),
    built on [SURVIVOR-DECAY-EFFECTIVE](docs/SURVIVOR-DECAY-EFFECTIVE.md) and
    [SURVIVOR-DECAY-EVERY-LENGTH](docs/SURVIVOR-DECAY-EVERY-LENGTH.md)):
    `M/P -> 1` for `L <= log t / (8700 (log log t + 25.5))`, with coefficient
    bound `exp(-log t / (1250 (log log t + 25.5)))` for `log t >= 1e7`. The
    rate comes from Yu's p-adic bound on runs of equal binary digits of
    `h*3^(-n)` ([DIGIT-RUN-LINEAGES](docs/DIGIT-RUN-LINEAGES.md)).
  - Definitions and the Fourier coefficients of least elements:
    [SURVIVOR-BINARY-CONTINUATION](docs/SURVIVOR-BINARY-CONTINUATION.md).
    A conditional criterion that would lower the exponent 0.950 to 0.926:
    [SURVIVOR-COLLISION-CRITERION](docs/SURVIVOR-COLLISION-CRITERION.md).
- **Why the lane was started.** Fourier decay fails after conditioning on
  survival ([CONDITIONAL-FOURIER-OBSTRUCTION](docs/CONDITIONAL-FOURIER-OBSTRUCTION.md)),
  and fair continuation past the binary horizon is known only without that
  conditioning ([INTEGER-HORIZON-TRANSITION](docs/INTEGER-HORIZON-TRANSITION.md)).
  The Lean files and verifiers of these two notes were removed; the notes
  are kept as written statements.

The exponent `gamma` is classical (Terras; Lagarias 1985). The two-sided
constants and the counts past the binary horizon were not found in print by
the 2026-12-12 review, which worked from recollection; a person should check
for prior art.

### 2.2 Counts of starts that fail to descend

- **Kernel** ([`lean/FirstPassageCount.lean`](lean/FirstPassageCount.lean),
  theorem `descent_count`; note [FIRST-PASSAGE-COUNT](docs/FIRST-PASSAGE-COUNT.md)).
  For `m >= 70`, `s >= m` and `50*s <= 2^(m+1)`, at most
  `3*(1 + s*(50*s)^2) * 2^s * (3125/3456)^floor(m/5)` integers `x < 2^s` keep
  `U^i(x) >= 2^m` for all `i <= 50*s`. The bound is below `2^s` only from
  `s = 1541`. It counts starts; it bounds no orbit.
- **Written** ([POWER-SAVING-DESCENT](docs/POWER-SAVING-DESCENT.md)): the
  orbit minimum is below `x^theta` for every `theta > 0` outside a
  power-saving exceptional set, and below `(log x)^C` outside
  `X/(log X)^A` starts, in natural density and with no mixing input.
- **Written, unrefereed** ([NATURAL-DENSITY-ALMOST-BOUNDED](docs/NATURAL-DENSITY-ALMOST-BOUNDED.md)):
  Tao's theorem in natural density. It rests on changes to Tao's Sections 5
  to 7 (a fixed-total joint mixing premise). It is the weakest-supported
  strong claim here.
- **Finite** ([COEFFICIENT-STOPPING](docs/COEFFICIENT-STOPPING.md), Lean
  with two native certificates): for every `x > 1`, coefficient stopping and
  actual stopping agree through 19,456 shortcut steps. Published work covers
  a longer range.

### 2.3 Orbit packing

Written ([ORBIT-PACKING-BOOTSTRAP](docs/ORBIT-PACKING-BOOTSTRAP.md),
[FINITE-PATH-PACKING](docs/FINITE-PATH-PACKING.md); finite lemmas in
[`CollatzPacking.lean`](CollatzPacking.lean) and `lean/FinitePathPacking.lean`):
a forward-invariant set on which `U` is injective, so every nonrepeating
orbit and every cycle, has at most `128 * L^sigma` points in any window of
length `L`, `sigma = H_2(log_3 2)`. For every finite simple path the
reciprocals of distinct values above `Y` sum to less than
`8192 * Y^(-1/20)`. These are necessary conditions that exponentially growing
orbits also satisfy. Nothing bounds growth from above.

### 2.4 Cycles

With `m`, `M` the least and greatest odd elements of a nontrivial positive
cycle and `N` its shortcut period (written proofs; new arithmetic in Lean,
some of it native):

- `20*M > 49*m` at every period ([MASK-SPAN-BOUND](docs/MASK-SPAN-BOUND.md)).
- `3*M + 1 >= 8*m` for `N <= 10^4000`
  ([NARROW-CYCLE-MASKS](docs/NARROW-CYCLE-MASKS.md),
  [MASK-RESONANCE](docs/MASK-RESONANCE.md)).
- `N*log 2 - k*log 3 > N^(-21/5)` for `N >= 10^4000`
  ([EXPLICIT-LOG-GAP](docs/EXPLICIT-LOG-GAP.md)), an in-house written bound
  that nobody has reviewed. The other two results depend on it and on
  Eliahou's 1993 small-period input.

The supporting notes are kept because the proofs cite them:
[MECHANICAL-MASKS](docs/MECHANICAL-MASKS.md),
[MASK-CYCLE-OBSTRUCTIONS](docs/MASK-CYCLE-OBSTRUCTIONS.md),
[MASK-TRANSITIONS](docs/MASK-TRANSITIONS.md),
[MASK-DENSITY](docs/MASK-DENSITY.md),
[MASK-FOLDED-ORDER](docs/MASK-FOLDED-ORDER.md),
[FOLDED-CYCLES](docs/FOLDED-CYCLES.md). The excluded region is one where no
cycle is expected, and nothing later uses these bounds.

## 3. The remaining gap

For the conjecture the survivor lane would need `M(t,L) = 0` for all
`L >= C*t` and all large `t` (`C` about 19 to 21): every large `N` has
coefficient stopping time at most `(C+1)*log2 N`. That is the conjecture in
quantitative form, not something easier. The lane's own results show it
cannot get there:

- Every estimate is identical for `3x-1`, where 1, 5 and 17 survive at every
  depth. No bound on coefficient moduli can show that nothing survives.
- The proved depth is about `log t / log log t`. Fourier control stops near
  `gamma*t` bits, against about `19*t` needed.
- The rate is capped by the number of scales that Yu's theorem gives, a
  barrier unchanged since Stewart 1980. A power saving needs
  `v_2(3^n q - h) <= a + t^(1/2 - delta)`.
- The theorems say nothing below `log t` about `2.8e5`.

Open and well posed: a renewal theorem for the degenerate slope at which the
survivor walk runs parallel to the digit runs (the "black triangles" of
Tao's proof).

Honest status, unchanged since 2026-09-13: useful restrictions, no
convincing proof strategy with only a few manageable gaps.

## 4. What was tried and removed

Each paragraph is the condensed outcome of lanes removed on 2026-12-12. All
are in git at `8a37a48`. Do not redo them without a new idea.

**Bounded computation.** 1,257 chosen starts above `2^71` reach 1; a sieve of
residue classes to depth 26; a GPU study of `ax+c` with range certificates to
100,000. All are weaker than published computation or concern other maps.

**Ranking functions and search (September to early October).**
1. Büchi models of parity streams: sound ones accept only eventually cyclic
   orbits.
2. With a well-founded rank and a verified base, "some forward or inverse
   neighbour decreases" forces a forward decrease at every step. That is
   impossible for ranks monotone in `n` at finitely many fixed valuation or
   residue features, for finitely many affine formulas, and for additive
   binary-window scores.
3. For `n = -1 (mod 2^K)` and `n = 0 or 1 (mod 3^K)` no smaller `m` meets
   the orbit of `n` with both times at most `K`; meeting horizons exceed
   `log_6 n`.
4. Residue classes modulo `2^A 3^B` cannot separate convergent from
   nonconvergent starts.
5. A time `K <= n` with `3^w / 2^K <= 1/2` gives descent; proving that it
   exists is as hard as the conjecture.
6. The real sum of the Collatz series of a parity word does not determine
   its 2-adic value (explicit aperiodic word: real sum -2, odd 2-adic sum).
7. No integer orbit follows a mechanical halving word of slope exactly
   `log2 3`.

**Density toolkit (October).** External input (Mazur, "Positive Lower Density
of Collatz Predecessors", Lean 4.30.0-rc2 with Mathlib, replayed here, not
refereed): for `a > 0` not divisible by 3 the predecessor set of `a` has
positive lower natural density. This would go well beyond the published
`x^0.84` count of Krasikov and Lagarias. With it, upper density one of
convergence would prove the conjecture; that premise is unproved. Under the
natural-density note of 2.2 the law of orbit minima exists and the
conjecture holds if and only if its mass at 1 is one. Two explicit modified
maps keep every density, passage, packing and congruence property used and
still have an escaping orbit, so a proof must use the exact arithmetic of
`3n+1`. Also closed: contraction of weighted survivor mass (equivalent to
the conjecture), a spectral gap for the killed operator (none exists),
finite exit certificates, odd and even credit bounds.

**Return, deficit and clock lanes (2026-10-13 to 10-16).** The refinement
energy of the escape weight satisfies `E_s = O(sqrt s)` and coalescence caps
cannot do better. Reversed drift is the whole difficulty and no pointwise
charge to parent losses works. The return-image density lies in `L^p` for
`p < 5/4`; `L^2` is open. The intended pairing with accumulated gradients is
closed: if the conjecture holds, no uniform `L^p` bound (`p > 1`) on those
gradients exists. A bounded pointwise lifetime deficit is stronger than the
conjecture. End point: the conjecture holds if and only if a limiting
constant `b` is zero, and every identity found holds for every `b`.

**Minimum lanes (2026-10-14 to 10-26).** With `m(n)` the orbit minimum,
`sum_{n<=N} m(n)*[m(n) > H] < N` for all `N` holds if and only if all minima
are at most `H`; nothing weaker suffices. Proved without hypotheses: the
mean of that sum is at most `2*(29/15)^k + k/2`, `k = floor(log2 N)`. No
fixed inverse even-budget gives a least counterexample a smaller merging
predecessor. `8^R - 5` is never a least counterexample; the partial
exclusions for `2*8^R - 5` and `4*8^R*w - 5` each leave an opposite-residue
branch, and nothing places a least counterexample in these families.

**Profinite and record lanes (2026-11-20 to 11-21).** Syracuse densities lie
in `L^p` only for `p < 2`. The fixed-time transfer exponent `1/2` is sharp.
A record minimum is not a fresh start: its law sits on `3^n` of `3^(n+j)`
points, and height and residue stay dependent at order `r^(-1/2)`. The
profinite ergodicity theorems are corollaries of Tao's result and hold
equally for `3x-1`.

**Cycles, restricted families.** Classical and not to be redone: an
eventually periodic itinerary forces an eventually periodic orbit;
mechanical words maximise the rational cycle minimum (Halbeisen and
Hungerbühler 1997). Unrestricted "mask" words beyond period `10^4000` are
open; closing them needs an effective irrationality exponent of `log_2 3`
below 3.82 (best cited 5.12) and would give only `M/m >= 8/3`. Integrality
of a mask is exactly `(1-z) * sum_j eps_j z^j = 1 (mod D)` with `eps_j` in
`{0,1}`. Residues modulo `2^a 3^b`, fixed small divisors of `D`, folded rank
order, height and count budgets cannot decide it: rational mask cycles pass
all of them.

## 5. Reproduction

Lean is 4.33.1 (see `lean-toolchain`). The files use no Mathlib and no Lake
project.

```sh
cargo build --release --locked --all-targets
cargo test --release --locked

lean CollatzContradiction.lean
lean CollatzAffine.lean
lean CollatzCycleCriterion.lean
lean lean/SurvivorBallotBounds.lean
lean lean/SurvivorLocalLaw.lean
lean lean/FirstPassageCount.lean

cargo run --release --locked --bin verify-survivor-binary-continuation
cargo run --release --locked --bin verify-survivor-collision-criterion
cargo run --release --locked --bin verify-survivor-count-most-lengths
cargo run --release --locked --bin verify-digit-run-lineages
cargo run --release --locked --bin verify-survivor-ballot-bounds
cargo run --release --locked --bin verify-lean-comparison
cargo run --release --locked --bin verify-survivor-decay-every-length
cargo run --release --locked --bin verify-survivor-decay-effective
cargo run --release --locked --bin verify-survivor-decay-uniform
cargo run --release --locked --bin verify-first-passage-count -- --threads 16
```

The verifiers write their records again under `results/`. Before running one
in the repository, check what pins its record:

```sh
cargo run --release --locked --bin record-dependencies -- --pinned-by results/<lane>/verification.json
```

`reverify-records --copy DIR --mode as-is` runs every program in a private
copy and leaves the repository alone.

State on 2026-12-12, after the removal: all 17 remaining programs were run
in a private copy and 16 passed. `verify-coefficient-stopping` stops, because
it re-hashes the files of its parent record `conditional-fourier`, which was
removed; `lean/CoefficientStopping.lean` itself still checks with `lean`.
Every kept Lean file compiles with Lean 4.33.1.

`lean/SyracuseEnergy.lean`, `lean/ProfiniteErgodicity.lean` and the records
`results/syracuse-energy/` and `results/profinite-ergodicity/` belong to the
removed profinite lane. They are kept only because the record of
`power-saving-descent` pins them, and `verify-first-passage-count` re-hashes
what that record pins. Five records without a program (`packing-bootstrap`,
`mask-decoder`, `folded-density`, `structural-restrictions`,
`syracuse-energy`) pin notes that are gone; they are history.

## 6. Distinctions to keep

- A finite bound, however large, does not measure distance to a proof.
- A statement about almost all starts, or about a density, controls no
  single orbit.
- A reformulation equivalent to the conjecture is not progress on it.
- Compatible local residues and positive rational cycles are not integer
  cycles.
- Progress on a restricted cycle family settles neither wider cycles nor
  divergence.
