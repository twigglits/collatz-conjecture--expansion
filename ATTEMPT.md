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

### 2.1 Survivor counts (2026-11-27 to 12-21)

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
  - **Power saving** ([THREE-BLOCK-SURVIVORS](docs/THREE-BLOCK-SURVIVORS.md)).
    `M(2L,L) = O(2^(15L/8))`. In any interval of `X` consecutive positive
    starts, at most `O(X^(15/16))` stay above or at their own start for
    `3 ceil((log2 X)/2)` steps. The proof uses the external p-adic
    subspace theorem to bound how often a block contributes the same high
    digits, then a two-point inequality at every bit of the sum. It gives
    no effective threshold. Lean checks the carry arithmetic, two-point
    polynomial and rational margin. Rust checks the block calculation.
    See also [Nashida's distinct strict improvement](https://github.com/harappa/collatz-terras-bound-improvement).
  - **Collisions** ([SURVIVOR-ENERGY](docs/SURVIVOR-ENERGY.md)). For
    \(k=t\log_3 2+o(t)\), the probability that two independent uniform
    members of \(G_{t,k}\) have equal images modulo \(2^L\) is at most
    \(2^{-0.979L}\) for proportional \(L\le t/2\). At \(L\le t/4\) the
    same upper bound holds for the probability of any specified image
    residue. The note gives rates tending to dimension one at smaller
    fixed fractions and an upper bound on \(M(t,L)\) within
    \(L^2/(18(t-L))+O(\log t)\) bits of the density prediction for
    fixed ratios up to \(1/7\). Ineffective via the same subspace theorem.
  - **Progressions and return residues** ([SURVIVOR-PROGRESSIONS](docs/SURVIVOR-PROGRESSIONS.md)).
    Put `F(t) = (log t)^2 / log log t`. For some `c > 0` at **every**
    sufficiently large length, `M/P = 1 + O(exp(-c F(t)))` for
    `L <= c F(t)`. The argument also treats a prescribed surviving
    parity prefix, a fixed suffix, and an offset congruence along
    specified progressions. Among starts surviving through a given time,
    or first descending there under the hypotheses of Theorem 2, the
    displacement is equidistributed modulo every integer up to
    `exp(c F(t))` with that relative error. The proof uses Yu and
    Matveev. [Core Lean](lean/SurvivorProgressions.lean) checks selected
    arithmetic lemmas and [Rust](src/bin/survivor-progressions.rs)
    replays finite instances. [rStation 91](https://rstation.ai/problems/collatz/papers/91)
    already gives the scale `F` for ordinary source intervals.
  - Most lengths ([SURVIVOR-COUNT-MOST-LENGTHS](docs/SURVIVOR-COUNT-MOST-LENGTHS.md)):
    `M/P = 1 + O(t^-kappa)` for `L <= c*log2 t`, `c < 0.4517`, for all `t`
    outside `O(X^(1-kappa))` lengths below `X`.
  - Earlier explicit bound at every length ([SURVIVOR-DECAY-UNIFORM](docs/SURVIVOR-DECAY-UNIFORM.md),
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

The exponent `gamma` is classical (Terras and Lagarias). No priority is
claimed for the constants or the counts past the binary horizon.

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

The [three-block argument, §5](docs/THREE-BLOCK-SURVIVORS.md) gives
an ineffective improvement to `O(L^(15/16))` points in any such interval.
In fact it bounds the number of distinct pairs of endpoint and odd-step
count at any common time at least `14 log2 L`, even when starting with
every integer in the interval. The same exponent applies when taking
one odd representative per synchronized class.

The [synchronized packing note](docs/SYNCHRONIZED-PACKING.md) gives a
global version for nonconverging odd integers. Identify two integers if
they meet after the same number of accelerated odd steps. Take one
smallest odd representative per class across every nonconverging
component. The sum of their reciprocals is less than `1/4`, using
[Bařina's external verification below `2^71`](https://pcbarina.fit.vutbr.cz/).
The product and mean-cost inequality have a core Lean proof. The finite
counts agree between native Lean and Rust. The application and the
infinite sum are written. Section 5 of the note gives restrictions on
the least unit representatives along an escaping component and explains
why they need not trace an orbit.

The [extremal predecessor note](docs/EXTREMAL-PREDECESSORS.md) gives
another choice in each such class, restricted to odd units. At a
common meeting after `j` odd steps, minimize `x/2^H_j(x)` over the
starting units. The same unique unit wins at every depth against
every competitor it has met. Existence uses only the qualitative
packing argument. Collatz is equivalent to 1 being the only unit
that wins all its comparisons. The next representative either is the
actual successor with at most four halvings or is larger than six
times the old one. [Core Lean](lean/ExtremalPredecessors.lean) checks
the comparison and the two cases. The equivalence is written. The
[Rust replay](src/bin/extremal-predecessors.rs) checks the finite
optimization through depth 14. The number of switches in a cycle
and the lengths of actual increasing runs remain uncontrolled
beyond the constraints in the note.

For `x = 2^t*m - 1` with odd positive `m`, take `N >= t` odd steps
using `N+E` halvings. When `t > E` and `t+2 >= 3E`, the entire
comparison reduces to testing at most `E-1` shorter rises with the
same multiplier ([initial rises](docs/INITIAL-RISE-COMPARISONS.md)).
For odd `t` between `R` and `2R`, the fraction of `2^t-1` passing
through shortcut time `t + floor(log2 R)` has order `1/sqrt(log R)`.
The proof uses a reflected trajectory and the synchronization method
of [Leen](https://doi.org/10.5281/zenodo.23268751). The note gives
the argument for the required pair and explicit long survivors.
The integral comparison bounds are checked in core Lean. Two Rust
counts of the word offsets agree through length 18.

The [narrow trajectory argument](docs/NARROW-TRAJECTORIES.md) bounds
the time spent close to a common lower bound. For some absolute
`epsilon, delta > 0` and all sufficiently large `m`, any segment of
`n >= m^(1/4 - epsilon)` distinct consecutive odd iterates all at least
`m` spends at least `delta*n` steps above `2.668*m`. The proof combines
rotation estimates, entropy of signed sums and a second derivative
estimate. It uses the written logarithm bound and no finite convergence
threshold. [Lean](lean/TrajectoryScaleBounds.lean) checks the folded
edge and selected estimates.

For longer segments, the [four-block argument](docs/FOUR-BLOCK-TRAJECTORIES.md)
gives a positive fraction above `81*m/16` once `n >= m^(199/400)`.
A segment confined to `[m,4*m]` has length below `m^0.434` for large
`m`. The thresholds are ineffective via the p-adic subspace theorem.
The argument counts ordered quadruples of offsets within the
possible height patterns. [Lean](lean/FourBlockTrajectories.lean)
checks the carry and phase arithmetic in the kernel and 49 finite
counts by native evaluation. [Rust](src/bin/four-block-trajectories.rs)
replays the counts. The trajectory bounds are written.

Section 7 gives explicit frequencies for shorter segments, still
for sufficiently large `m`. More than `1/900` of the states exceed
`3m` at length at least `m^0.333`, and more than `1/1050000` exceed
`3.116m` at length at least `m^0.3333`. With the external bound in
[Chudnovsky, Corollary 1.2](https://arxiv.org/html/2611.30820v1#S1),
these apply to all but finitely many primitive positive cycles.
That preprint has not been rechecked here and there is no numerical
bound on the possible exceptional periods.

The [dictionary argument](docs/DICTIONARY-COST.md) bounds how often
a parity word can reuse its pieces. Let `n = floor(log2 x)`. For fixed
`A >= 0`, `0 < eta <= 1` and `K > 1 + (log2 3)(A+1)`, if the first
`ceil(K*n)` shortcut bits contain at most `A*n` distinct contiguous
blocks of length `n`, some state by that time is below `x^eta` for
all sufficiently large starts. The threshold is ineffective via the
p-adic subspace theorem. [Weaver](https://rstation.ai/problems/collatz/papers/173)
gives the qualitative result for rationals with unspecified multiplier.
The length budget, explicit multiplier for integers and asymptotics
are written. [Lean](lean/DictionaryCost.lean) checks the offset and
last-occurrence lemmas. [Rust](src/bin/dictionary-cost.rs) checks
the cuts and reconstruction through length 15.

The [growing dictionary bound](docs/GROWING-DICTIONARIES.md) lets
`128 <= K <= (log log log n)/65536` with logarithms in bits. From
`x < 2^(n+1)`, either an input in the first `Kn` steps falls below
`2^(n/floor((log n)^(1/5)))` or those parities contain more than
`3Kn/5` distinct length-`n` blocks. On a nonrepeating orbit use the
window after the last state below `2^n`. This gives a specified
superlinear rate for every sufficiently large `n`. The same count
holds across at least `K^2 n/2` distinct successive inputs from such a start,
including a primitive cycle at least that long starting at its minimum.
Section 5 also gives a rank test for the offsets of different blocks.
The derivation is written and uses the external
[effective subspace theorem](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Subspace.lean).
[Lean](lean/GrowingDictionaries.lean) checks selected lemmas.
[Rust](src/bin/growing-dictionaries.rs) checks finite grids, coded
examples and lifting.

### 2.4 Cycles

With `m`, `M` the least and greatest odd elements of a nontrivial positive
cycle and `N` its shortcut period (written proofs; new arithmetic in Lean,
some of it native):

- If the number `k` of odd steps is at most `2^16000`, then `M > 4*m`
  and the discrepancy span is greater than 2.
  [Strict folded convexity](docs/STRICT-FOLDED-CONVEXITY.md) uses
  [kernel strict gap order](lean/StrictFoldedConvexity.lean) for an
  integer list, a written count of differences, the external convergence
  check below `2^71`, and a [native Farey cover](lean/FoldedGapCover.lean)
  with [Rust replay](src/bin/folded-gap-cover.rs). At arbitrary periods
  `M < 4*m` would require `4*m >= 3*k^2-k` and, for sufficiently large
  `k`, `m >= k^2.1729`. These latter bounds use no convergence computation.
- `250*M > 667*m` at every period. The discrepancy `i*N/k - H_i`, where
  `k` counts odd states and `H_i` counts halvings through the first `i`
  odd steps, has range greater than `177/125`. This excludes **all**
  independent `21 -> 12` masks. The [written derivation](docs/FULL-MASK-EXCLUSION.md)
  uses the signed differences of [Baton Relay, paper 259](https://rstation.ai/problems/collatz/papers/259)
  with this project's logarithm estimate and finite cover.
  [Lean](lean/MaskStencilBounds.lean) checks the signed residue argument
  and selected inequalities. The entropy comparison is written.
- An absolute positive fraction of the odd states exceed `2.668*m`
  ([narrow trajectories, §7](docs/NARROW-TRAJECTORIES.md#7-a-positive-fraction-of-every-cycle)).
  This uses the preceding maximum bound, the segment result in §2.3
  and a window of length equal to the reduced denominator of the
  average halving count. The fraction is not evaluated.
- `20*M > 49*m` at every period ([MASK-SPAN-BOUND](docs/MASK-SPAN-BOUND.md)).
- `3*M + 1 >= 8*m` for `N <= 10^4000`
  ([NARROW-CYCLE-MASKS](docs/NARROW-CYCLE-MASKS.md),
  [MASK-RESONANCE](docs/MASK-RESONANCE.md)).
- `N*log 2 - k*log 3 > N^(-21/5)` for `N >= 10^4000`
  ([EXPLICIT-LOG-GAP](docs/EXPLICIT-LOG-GAP.md)), an in-house written bound
  that has not had independent review. The all-period bounds depend on
  this estimate and on Eliahou's 1993 small-period input.

**Rational cycles and divisibility tests (written).**
[RATIONAL-CYCLE-DENOMINATORS](docs/RATIONAL-CYCLE-DENOMINATORS.md)
counts cancellations in the cycle equation for first coefficient drops
when a prefix and suffix are fixed and the integer representatives
are restricted to an interval of indices. For `t` free bits and
`D = 2^N - 3^K`, the fraction with `gcd(offset,D) = b` is
`phi(D/b)/D` up to a relative error `O(exp(-c F(t)))` for divisors
`b <= exp(eta sqrt(t))`. [Hong's fixed-weight result](https://hexagonmath.org/pdf/2612.04976v1#page=2)
treats the unrestricted law. Section 6 of the note shows that, around
any sufficiently long hypothetical integer cycle, exponentially many
nonintegral rational cycles can match all but a short window of its
parities and the prescribed congruences there. Exact integrality requires
`b = D`, well beyond the relative range.

The supporting notes are kept because the proofs cite them:
[MECHANICAL-MASKS](docs/MECHANICAL-MASKS.md),
[MASK-CYCLE-OBSTRUCTIONS](docs/MASK-CYCLE-OBSTRUCTIONS.md),
[MASK-TRANSITIONS](docs/MASK-TRANSITIONS.md),
[MASK-DENSITY](docs/MASK-DENSITY.md),
[MASK-FOLDED-ORDER](docs/MASK-FOLDED-ORDER.md),
[FOLDED-CYCLES](docs/FOLDED-CYCLES.md). Wider cycles and divergent
trajectories remain open.

## 3. The remaining gap

One possible target is a uniform logarithmic bound on actual stopping
times together with a verified initial range. The density prediction for
coefficient stopping only gets below one at about `L = 19*t`. It gives no
such uniform bound. Even a coefficient drop requires a separate argument
to pass to an actual descent.

- The counts of parity words satisfying the coefficient test are identical
  for `3x-1`, where 1, 5 and 17 survive at every depth. Bounds on the
  absolute values of the corresponding Fourier coefficients alone
  cannot exclude every survivor.
- The three-block bound at `L = t/2` still allows exponentially many
  survivors in `t` and has no computable cutoff from the proof.
- [An infinite word](docs/GROWING-DICTIONARIES.md#6-why-the-tests-leave-room-for-infinite-words)
  can have every prefix multiplier above one and pass the growing
  dictionary and rank tests on all eligible windows. Its length-`T`
  prefixes require starts of at least `2^(T/8)` for large `T`.
  The tests alone leave open whether a single positive integer
  can sustain an exceptional orbit.
- The asymptotic formula for `M/P` at every length now reaches a
  constant times `(log t)^2 / log log t`. The argument at the critical
  slope uses the last crossing of a height level and the residue after
  a count threshold. A renewal theorem where the walk is parallel to
  the digit runs remains open. The estimate leaves the linear range
  open and its error bound in counts is exponentially larger than one.
- The return tests of §2.1 hold for exponentially many starts even
  when they first descend at the tested time. The small-prime part of
  the cycle denominator can cancel simultaneously on many rational
  cycles. Neither result excludes a single integer cycle.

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
Hungerbühler 1997). For unrestricted independent `21 -> 12` masks beyond
period `10^4000`, the old single-word count would need an effective
irrationality exponent of `log_2 3` below 3.82. The signed sums in
[§2.4](#24-cycles) avoid that requirement. Integrality
of a mask is exactly `(1-z) * sum_j eps_j z^j = 1 (mod D)` with `eps_j` in
`{0,1}`. Residues modulo `2^a 3^b`, fixed small divisors of `D`, folded rank
order, height and count budgets cannot decide it: rational mask cycles pass
all of them.

**Angles examined on 2026-12-12 (reasoning on paper; nothing kernel
checked).** Each ends at a barrier already listed above. The identities in
items 1 and 2 were checked on 300 random halving words with exact rationals
or floating point, and the transitions of item 5 for `n < 3000`, in a
throwaway script outside the repository. There is no verifier or record for
them.
1. Transfer of the Lean proof of the Riemann hypothesis released on
   2026-11-20 (Alpöge; exposition by Banks, arXiv:2612.09198). That proof
   reduces the hypothesis to a one-sided bound, then proves the bound with a
   lattice: integrality bounds a Gram determinant from below, a full set of
   short independent vectors bounds it from above (Hadamard), and the main
   terms cancel. Collatz has the first move: by the external theorem on
   positive lower density of predecessors, upper density one of convergence
   would suffice. It has no known second move. For a cycle with odd elements
   `y_i` and halving counts `e_i`, the lattice of integer relations
   `2^(e_i) y_(i+1) - 3 y_i - 1 = 0` gives exactly
   `D^2 (1 + sum y_i^2) <= prod (10 + 4^(e_i))`, which is true and too weak
   by a factor exponential in the period.
2. Cycles in `Q(2^(1/k))`. With `g = 2^(H/k)` and
   `W(X) = sum_n X^(k-1-n) 2^(d_n)`:
   `W(g) = (g - 3) * sum_n y_n 2^(d_n) g^(k-1-n)`, and `g - 3` has norm
   `+-D` when `gcd(H,k) = 1`. With `x_n = 2^(d_n - nH/k)` and
   `z_n = y_n x_n` the cycle equations become `g z_(n+1) - 3 z_n = x_n`,
   with constant coefficients. This repackages `D | W`; the product formula
   in that field holds trivially. A consequence in the integers: with
   `a H + b k = 1` and `rho = 3^a 2^b mod D`, one has `rho^k = 2` and
   `rho^H = 3 (mod D)`, and the word gives an integer cycle exactly when
   `sum_n rho^(-c_n) = 0 (mod D)`, where `c_n = H n - k d_n` is the distance
   of the path below the line of slope `H/k`. So a cycle is a vanishing sum
   of `k` powers of one residue. The norm of the corresponding algebraic
   integer gives only that the discrete Fourier transform of the sequence
   `M / y_n` has geometric mean at least about 3, which is far weaker than
   what a typical sequence satisfies. The equivalence was checked on all
   270,374 words with `2 <= k <= 8`, parts at most 5, `gcd(H,k) = 1` and
   `|D| > 1`, in a throwaway script.
3. Real against 2-adic sum of the orbit series. A divergent orbit has a real
   `rho` with `y_k + tau_k = rho 3^k / 2^(d_k)`,
   `tau_k = sum_(l>=0) 2^(d_(k+l) - d_k) / 3^(l+1)`. Over the places
   infinity, 2 and 3 the product of the approximation qualities is of order
   `tau_k`, so approximation theorems (Baker, Ridout, subspace) exclude
   nothing.
4. Averaging the survivor Fourier coefficients over frequencies. The
   frequencies with a long run at a corridor point are multiples of a small
   one, so the excess is governed by long runs for small frequencies: the
   same Diophantine barrier. The elementary run cap does not bound the width
   of a lineage. The second-moment criterion needs the images
   `T^t(N_w) mod 2^L` to have collision dimension above `gamma`.
   The new three-block estimate in §2.1 bypasses that criterion.
   The energy estimate crosses \(\gamma\) in the near-critical classes
   up to half depth. The stronger random-value hypothesis stays open.
5. Coalescence of `n` and `n+1`. With `y = 3^i x + r` the pair follows an
   exact chain on `(i, r)` driven by the parities of `x`, absorbed at
   `(0, 0)`. The unabsorbed probability is expected to decay like
   `j^(-1/2)`, which is not summable. No density argument goes below the
   density, about `1/m`, that a counterexample with minimum `m` would have.
6. A search of neighbouring fields for a missing tool (transcendence,
   times-2 times-3 dynamics, random affine walks, rewriting and
   machine-found proofs, Collatz papers of 2026). None was found. The
   results, and several external claims that bear on sections 2 and 3, are
   in `reports/Neighbouring fields survey 2026-12-12.md`. Those claims are
   not verified here.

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
lean lean/ThreeBlockSurvivors.lean
cargo run --release --locked --bin three-block-survivors
cargo test --release --locked --bin three-block-survivors
lean lean/SurvivorProgressions.lean
cargo run --release --locked --bin survivor-progressions
cargo test --release --locked --bin survivor-progressions
lean lean/SurvivorEnergy.lean
cargo run --release --locked --bin survivor-energy
cargo test --release --locked --bin survivor-energy
lean lean/FirstPassageCount.lean
lean lean/SynchronizedPacking.lean
lean lean/SynchronizedPackingReplay.lean
cargo run --release --locked --bin synchronized-packing
cargo test --release --locked --bin synchronized-packing
lean lean/ExtremalPredecessors.lean
cargo run --release --locked --bin extremal-predecessors
cargo test --release --locked --bin extremal-predecessors
lean lean/InitialRiseComparisons.lean
cargo run --release --locked --bin initial-rise-comparisons
cargo test --release --locked --bin initial-rise-comparisons
lean lean/MaskStencilBounds.lean
lean lean/TrajectoryScaleBounds.lean
lean lean/FourBlockTrajectories.lean
cargo run --release --locked --bin four-block-trajectories
cargo test --release --locked --bin four-block-trajectories
dictionary_dir=$(mktemp -d)
lean -o "$dictionary_dir/DictionaryCost.olean" lean/DictionaryCost.lean
cargo run --release --locked --bin dictionary-cost
cargo test --release --locked --bin dictionary-cost
LEAN_PATH="$dictionary_dir" lean lean/GrowingDictionaries.lean
cargo run --release --locked --bin growing-dictionaries
cargo test --release --locked --bin growing-dictionaries
lean lean/StrictFoldedConvexity.lean
lean lean/ExplicitLogConstants.lean
cover_dir=$(mktemp -d)
lean -o "$cover_dir/MaskResonance.olean" lean/MaskResonance.lean
LEAN_PATH="$cover_dir" lean lean/FoldedGapCover.lean
cargo run --release --locked --bin folded-gap-cover
cargo test --release --locked --bin folded-gap-cover
LEAN_PATH="$cover_dir" lean lean/MaskResonanceExtended.lean
cargo run --release --locked --bin verify-explicit-log-gap -- --cover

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

The synchronized packing, explicit log gap and survivor-progressions
commands print their replays to stdout. The survivor and first-passage
commands starting with `verify-` write their records again under
`results/`. Before running one in the repository, check what pins its
record:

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
