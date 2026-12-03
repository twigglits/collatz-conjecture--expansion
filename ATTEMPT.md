# Attempt to disprove or prove the positive-integer Collatz conjecture

**Status: unresolved.** No counterexample or complete proof has been found.
The objective is still convergence for **every positive integer** under
`C(n) = 3n+1` for odd n and `C(n) = n/2` for even n. Structural theorems,
finite computations, and obstructions to particular constructions are partial
results. They do not establish that finding a counterexample is impossible.

## Counterexample search

The current search uses arbitrary-precision integers and ordinary Collatz steps.
The Rust implementation is in [`src/`](src/); the Python implementation is kept
as an independent reference for output comparison and benchmarking.

The initial dataset contains **1,257 distinct odd starts above 2^71**, spanning
**72–8,198 bits**. It combines offsets around powers of two, starts of the form
`q·2^k−1`, prescribed parity prefixes whose affine slope never drops below one,
and deterministic SHAKE256 controls. The longest prescribed prefixes contain
8,192 shortcut steps. This is a selected dataset, not verification of an interval.

All 1,257 reached 1. Their trajectories contain **12,417,483 ordinary steps** in
total; the largest encountered value has **12,996 bits**. The hardest tested seed,
`11·2^8192−1`, first fell below its start after **52,367 steps** and reached 1 after
**111,072 steps**. These numbers are independently replayed and checked in Lean,
including the first descent, first arrival at 1, and peak bit length.

The fuel limit is 300,000 ordinary steps per start. Reaching that limit is
explicitly **unresolved**, never proof of divergence. Brent detection flags a
nontrivial repeated value for an additional cycle certificate; no such case
occurred. There is no machine-word escape window and no reliance on an externally
verified range to conclude convergence of these starts.

The Python baseline is [`results/counterexample_search.json`](results/counterexample_search.json)
with [`CollatzSearchCerts.lean`](CollatzSearchCerts.lean). The Rust replay produces
`results/counterexample_search_rust.json` and `CollatzSearchCertsRust.lean`.
The generic checker-soundness theorem has no axioms. The finite computations use
`native_decide`, so they trust Lean's compiler and native runtime in addition to
the logical checker. This distinction is recorded in the logs and manifests.

The much larger *continuous interval* verification in the literature is separate:
Barina's project reports all starts below `2075·2^60` verified when checked on
12 September 2026. Large isolated starts here do not extend that continuous
bound. [Project status](https://pcbarina.fit.vutbr.cz/)

## Exact descent over infinite residue classes

The Rust [`residue-sieve`](src/bin/residue-sieve.rs) explores exact identities
`U^k(2^k*q+r) = A*q+b`. When `A < 2^k`, the smallest quotient guaranteeing
strict descent is zero if `b < r`, and otherwise
`floor((b-r)/(2^k-A))+1`. The additive term is included. The sieve closes a
whole class only when all its members greater than 1 descend; it continues
splitting classes with nontrivial finite exceptions.

At depth 26, **66,071,490 of the 67,108,864 residue classes** are accepted.
Every member greater than 1 of an accepted class descends within 26 shortcut
steps. The other **1,037,374 classes remain unresolved** by this certificate.
This is a statement about infinite classes, not merely the first block of
starting values, and it proves descent rather than full convergence of each
accepted start.

[`CollatzResidueCerts.lean`](CollatzResidueCerts.lean) independently recomputes
the accepted count. It includes the kernel proofs from
[`CollatzAffine.lean`](CollatzAffine.lean) and
[`lean/ResidueSieveBody.lean`](lean/ResidueSieveBody.lean): exact affine
thresholds, whole-class soundness, periodicity of the acceptance predicate,
and equality of the pruned tree count with the actual residue count in every
aligned block. Only the numeric count uses `native_decide`. The verified
manifest is [`results/residue_sieve_rust.json`](results/residue_sieve_rust.json);
other Rust diagnostics are explicitly marked as uncertified.

## Attempt by contradiction

[`CollatzContradiction.lean`](CollatzContradiction.lean) proves the exact equivalence

\[
 (\forall n>0,\;\exists t,\ C^t(n)=1)
 \quad\Longleftrightarrow\quad
 (\forall n>1,\;\exists t,\ C^t(n)<n).
\]

The reverse implication uses strong induction: a smaller positive iterate
converges by the induction hypothesis, so its predecessor does too. No uniform
bound on t is assumed. The file also proves the correspondence with the shortcut
map `U(n)=(3n+1)/2` for odd n and `n/2` for even n.

If the conjecture is false, well-ordering gives a smallest counterexample N.
Every forward iterate of N stays at least N, and no smaller positive integer
can reach N. These two directions yield infinite-family exclusions:

- Even starts descend immediately.
- `4q+1` reaches `3q+1` in three ordinary steps, giving descent for q>0.
- `16q+3` reaches `9q+2` in six ordinary steps, giving descent for all q≥0.
- `6q+5` has the smaller predecessor `4q+3`, which reaches it in two steps.

Consequently a smallest counterexample must satisfy

\[
 N\bmod48\in\{7,15,27,31,39,43\}.
\]

Lean proves that universal eventual descent restricted to these six classes is
still equivalent to the full conjecture. **The missing proof is descent for
every member of those infinite classes.** Their finite set of residue labels
does not make that a finite problem.

## Why arbitrarily long growth does not disprove the conjecture

[`CollatzGrowth.lean`](CollatzGrowth.lean) proves, for q>0,

\[
 U^k(2^{k+m}q-1)=2^m3^kq-1.
\]

In particular, for every chosen horizon K there is a positive start that does
not descend in its first K shortcut steps. Thus a proof based on one fixed
descent horizon for all starting values cannot work.

This does not provide a single start that grows forever. The compatible residue
conditions `n ≡ −1 (mod 2^k)` for all k would require every power of two to divide
the positive integer n+1. Lean also proves this impossible for every natural n.
The quantifiers `for every K, some n` cannot be swapped to `some n, for every K`.

## Attempt to construct divergence with repeating or growing patterns

For an accelerated odd orbit write `2^h_i n_(i+1)=3n_i+1`, where h_i≥1.
[`CollatzPeriodic.lean`](CollatzPeriodic.lean) proves that an eventually periodic
halving schedule forces an eventually periodic integer orbit. A positive period
is required for the cycle interpretation. No boundedness assumption is used.

For a fixed block, let P=3^k, Q=2^H, and W be its positive affine correction.
Successive block boundaries satisfy `Qx_(j+1)=Px_j+W`. Differences therefore obey
`Q^r d_r=P^r d_0`. Since P and Q are coprime, every Q^r divides d_0, forcing
d_0=0. Thus repeating an expanding real affine formula cannot construct an
infinite divergent integer Collatz orbit. The formal file also proves that an
arbitrary infinite positive halving schedule has at most one integer realization.

The written proof in [`PERIODIC-OBSTRUCTION.md`](PERIODIC-OBSTRUCTION.md) goes
further for a specific nonperiodic construction. A run of L exponents equal to
one beginning at odd-step time t requires

\[
 2^{L+t+1}\le3^t(n_0+1).
\]

The schedule formed by concatenating `(2,1)`, `(2,1,1)`, `(2,1,1,1,1)`, and so on
violates that inequality for every fixed positive n_0. It cannot be an integer
counterexample. This last exclusion is a written mathematical proof, not a
claim of Lean verification. Other aperiodic schedules remain possible under the
constraints proved here.

These periodicity principles are classical; the contribution here is their
explicit derivation, application to proposed counterexamples, and formal
checking, without a claim of mathematical novelty.
[Bernstein–Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)

## Nonperiodic patterns: growth and word complexity

The written [`APERIODIC-ATTEMPT.md`](APERIODIC-ATTEMPT.md) proves a power
bound on how many values a nonrepeating orbit can occupy in an interval.
It yields a finite sum of reciprocals and a bounded multiplicative correction:
for an accelerated divergent orbit, `3^k / 2^H_k` must tend to infinity.
[`CollatzPacking.lean`](CollatzPacking.lean) now checks the finite ingredients:
the sharp residue-image bound `U^k(r) < 3^wt(k,r)` and a corresponding
fixed-weight packing theorem. The summability and limit arguments remain
written proofs.

[`ORBIT-ESCAPE.md`](ORBIT-ESCAPE.md) strengthens the counting estimate to
`#(O ∩ [a,a+X)) ≤ 10 X^θ`, where θ is defined by an entropy equation and is
approximately 0.96538. It follows that `Σ A_k^(-s)` converges for every
`s>θ`, and the running maximum of `A_k=3^k/2^H_k` is at least a constant
times `k^(1/θ)`. Hence any orbit with `A_k=O(k^β)`, `β<1/θ`, eventually
repeats. This is an aggregate growth restriction, not a bound on every
individual iterate. Exponential growth remains compatible. A rational
exponent 31/32 suffices for a weaker version; its two integer comparisons
are kernel-checked in [`CollatzEscapeBounds.lean`](CollatzEscapeBounds.lean),
while the full counting and analytic proof remains written.

The [recursive packing proof](docs/ORBIT-PACKING-BOOTSTRAP.md) now improves
this to `#(S ∩ [a,a+L)) ≤ 128 L^σ` for integer intervals, with
`σ=H₂(log₃2)≈0.94996`. It applies to arbitrary forward-invariant sets where
the shortcut map is injective, including every nonrepeating orbit and every
cycle. Its running-maximum exponent is `1/σ≈1.05268`; in particular,
`A_k=O(k^(20/19))` forces eventual repetition. The new finite image-transfer
lemmas and rational-exponent comparisons are kernel checked. Entropy,
strong-induction assembly, and the limit consequences remain written.
The same note also proves, using the mechanical-word exclusion, that every
nontrivial integer cycle has odd maximum greater than twice its odd minimum.
Neither result provides a universal upper bound on growth or cycle spread.

The [logarithmic refinement](docs/ORBIT-PACKING-LOG.md) retains the
square-root binomial factor and proves the additional uniform bound
\(32768L^\sigma/\sqrt{1+\log L}\). Its running-maximum lower bound gains
\((\log N)^{1/(2\sigma)}\), so even \(A_k=O(k^{1/\sigma})\) forces repetition.
This closes the endpoint left by the earlier power-only estimate.
The full refinement is a reviewed written proof using the existing finite
Lean transfer lemmas and Robbins's factorial inequalities.

The [no-descent ballot argument](docs/NO-DESCENT-BALLOT.md) separately gives
\(\#(E\cap[a,a+L))\le C L^\sigma/(1+\log L)^{3/2}\) for starts that never
fall below themselves. It uses a published ballot theorem and implies
\(\sum_{n\in E}n^{-\sigma}<\infty\). Future-tail minima of a divergent orbit
obey the resulting count bound, but their frequency in time is unknown.
The set E is not forward invariant, so this does not strengthen the
all-state running-maximum bound by itself. This is a reviewed written proof.
The same note now bounds all visits of a nonrepeating orbit to \([m,2m)\)
when its entire tail stays above m. It forces a first crossing of 2m within
\(O(m^\sigma/(1+\log m)^{3/2})\) steps, but crossing does not establish a
new permanent lower floor.

The [mechanical-mask construction](docs/MECHANICAL-MASKS.md) identifies a
limitation of bounded-discrepancy arguments: exponentially many primitive
rational cycle words have prefix error at most one and odd-state spread
below eight, while some have linear distance from every mechanical word
and large factor catalogs. A concrete Lean witness has nearest half-Hamming
distance 35 and 289 distinct length-32 factors. Its numerator is not divisible
by its denominator, so it is not an integer counterexample. The general
family leaves an explicit modular subset-sum condition unresolved.

The [mask obstruction analysis](docs/MASK-CYCLE-OBSTRUCTIONS.md) now proves
the exact normal form `D | (4C-X)` in Lean, including the coefficient
construction and all-edited rotation identity. A written combination of
Wu–Wang's effective logarithm bound and parity catalogs excludes every
sufficiently long primitive cycle in the independent `22→13` mask family
and in the family allowing `21→12` edits at alternating eligible positions.
These permit linearly many edits. That argument gives exclusions beginning at
`max(H₀, 2^40)` and `max(H₀, 2^192)` respectively, where `H₀` is the
threshold of that logarithm bound. The later argument below
closes these two gaps. The unrestricted `21→12` family remains open.

The later [explicit logarithm argument](docs/EXPLICIT-LOG-GAP.md) now closes
both family exclusions at every period. It proves
\(\lambda>N^{-21/5}\) for the required critical counts once
\(N\ge10^{4000}\); this is the bound the earlier argument actually needs.
An extended exact resonance cover closes the finite range; its catalog also
dominates the independent \(22\to13\) family. The small-period conclusion
retains the published Eliahou input described below. The full integral,
all-index denominator, and family arguments are written proofs with checked
finite arithmetic.

A [further transition bound](docs/MASK-TRANSITIONS.md) proves that an integer
primitive cycle in this unrestricted family, at
\(N\ge10^{4000}\), must contain more than \(N/(24\log_2N)\)
cyclic halving-11 occurrences. This excludes the entire no-11 subclass and
any family with \(o(N/\log N)\) such occurrences. Its elementary comparisons
and local repairs are kernel checked; the uniform catalog argument is written.
The [empirical-diversity refinement](docs/MASK-DENSITY.md) strengthens this
to \(N/8192<q<(2N-3k)-N/8192\) for
\(N\ge2^{16384}\). It counts many windows with few marked blocks,
and gives a finite conditional-entropy bound without an independence
assumption. Frequent good and bad blocks remain possible.

These numerical cutoffs use the new explicit logarithm bound in the earlier
transition and density proofs. Together with the finite cover, the argument
excludes the no-halving-11 mask subclass at every period. The displayed
statements no longer depend on an unspecified \(H_0\).

The exact subset decoder is now kernel checked in
[MaskSubsetDecoder.lean](lean/MaskSubsetDecoder.lean). Its completeness theorem
supports [finite all-mask certificates](lean/MaskSubsetFinite.lean) at
\((k,N)=(193,306)\) and \((2966,4701)\), covering \(2^{80}\) and \(2^{1231}\)
independent masks respectively. The larger certificate checks 315555 quotient
targets and rejects them all. These fixed-count exclusions do not depend on
the unknown \(H_0\); their finite computations explicitly use native_decide.

The [resonance argument](docs/MASK-RESONANCE.md) now excludes every
primitive positive integer cycle in the full critical \(21\to12\) mask
family throughout \(2^{21}\le N\le10^{4000}\), using the
[extended cover](lean/MaskResonanceExtended.lean). A uniform parity-factor
catalog and the integer collision lemma force a rational approximation
too close to \(\log2/\log3\); an exact dyadic logarithm enclosure and checked
Farey brackets reject it for every denominator in the interval. The local
certificate uses no unknown \(H_0\). Its finite cover uses native evaluation,
its checker soundness and Farey arithmetic are kernel proved, and the
catalog, real logarithm bounds, and cycle assembly are written.
Eliahou's published lower cycle-length bound, with its cited external
convergence computation, closes the range below \(2^{21}\). With that
external input, any nontrivial primitive cycle in this full mask family
would have \(N>10^{4000}\). Infinitely many larger periods, arbitrary other
halving words, and divergent trajectories remain unresolved.

The extension uses 32,768-bit dyadic arithmetic and the same kernel cover checker.
The original \(10^{1000}\) certificate is retained for provenance.

A separate finite obstruction is checked in
[`CollatzRepetition.lean`](CollatzRepetition.lean). Two starts agreeing for
k parity steps differ by a multiple of `2^k`. If the difference is smaller
than `2^k`, the starts are identical. The file also proves that P+1 small
orbit states covered by a catalog of P parity words force an actual repeat.
This is a conditional theorem; it does not supply the required catalog or
height bound for every orbit.

[PrefixRepetition.lean](lean/PrefixRepetition.lean) now combines that
congruence with universal shortcut growth: agreement for m parity bits
between n and \(U^\ell(n)\), together with \(3^\ell(n+1)\le2^{m+\ell}\),
forces \(U^\ell(n)=n\). The [written consequences](docs/PREFIX-REPETITION.md)
exclude aperiodic itineraries with arbitrarily large prefix squares, including
an explicit word with full factor complexity. Arbitrary itineraries need not
have those repetitions.

The [folded-cycle argument](docs/FOLDED-CYCLES.md) shows that odd spread
\(M/m<8\) forces \(\gcd(k,H)=1\). Its normalized successor ranks rotate
mechanically, but three possible scale layers leave many actual halving
words. The finite arithmetic, rotation-coprimality implication, and a local
order reversal just above spread eight are kernel checked. The full cycle
assembly and its remaining divisibility test are written.

The [forward-closure extension](docs/FOLDED-CYCLE-INVERSIONS.md) strengthens
the coprimality conclusion to \(M<9m+2\). For \(M<16m\), if \(t\) counts
pairs \(x,8x+1\) in the odd cycle and \(g=\gcd(k,H)\), it proves the
necessary conditions \(t\ge g-1\) and \(t\equiv g-1\pmod2\). Exact local
inversion classification and forced successor paths are kernel checked in
[FoldedCycleNine.lean](lean/FoldedCycleNine.lean); sorting, permutation
cycle counting, and the full cycle conclusions remain written proofs.
The narrow coprime mechanical-mask families still survive these conditions.

The [narrow-cycle reduction](docs/NARROW-CYCLE-MASKS.md) now proves that
every nontrivial primitive integer cycle satisfying \(3M+1<8m\) belongs
to the full critical \(21\to12\) mask family. Odd spacing forces \(k\le m\),
an integer power bound forces the critical total count, and every state
at least \(2m\) selects an isolated edit of the folded mechanical word.
Thus for \(2^{21}\le N\le10^{4000}\), every nontrivial cycle satisfies
\(3M+1\ge8m\). The same bound covers smaller periods with the external
Eliahou input already identified above. Sorting and global cycle assembly remain written proofs,
with the new local arithmetic and power bounds checked in Lean.

The explicit logarithm argument also removes the earlier span bound's dependency on \(H_0\):
every nontrivial positive integer cycle satisfies
\[
 \boxed{4M\ge9m+5.}
\]
The all-period conclusion combines the narrow-cycle classification, the
complete no-halving-11 mask exclusion, and the two-rise identity.
It retains the identified published prime estimates and external small-period
input, and its full analytic and cycle assembly remains a written proof.
The stronger finite-range bound \(3M+1\ge8m\) now holds through \(10^{4000}\);
an all-period \(8/3\) span bound is not proved.

The later [restriction on edit positions](docs/MASK-SPAN-BOUND.md) now proves
\(20M>49m\), or \(M/m>2.45\), at every period. Under the contrary maximum
bound, selected edits must lie in a short rotation interval. Every 1054
consecutive positions then admit at most 196 possible edit centers, giving
a factor catalog too small for the existing height bound. The extended
finite exclusion covers the initial range. The new integer arithmetic is
kernel checked; the circle counting, logarithms, and complete cycle
deduction remain written proofs with the same external inputs.

The [automatic-order theorem](docs/MASK-FOLDED-ORDER.md) also makes a
limitation precise. At the close counts required of any surviving integer
mask, positive forcing already gives the prescribed folded rank order
for every edit choice. Those masks have odd spread below four, but this
does not settle their integer divisibility.

[`CollatzComplexity.lean`](CollatzComplexity.lean) adds a checked bound using
the actual number `w_t` of odd steps. If preceding states are at least M,
then `2^t M^w_t U^t(n) ≤ n(3M+1)^w_t`. Combined with a parity catalog, it
gives a sufficient finite condition for descent below the seed or repetition.
The catalog coverage and weight bounds remain explicit premises.

The written [`COMPLEXITY-GROWTH.md`](COMPLEXITY-GROWTH.md) derives a stronger
complexity requirement from the upper odd density. At critical odd density,
the number `p(m)` of distinct parity factors must satisfy `p(m)/m → ∞`.
More generally, a divergent orbit cannot combine polynomial upper growth
with a zero-entropy parity word. This excludes further joint classes without
assuming all itineraries have low complexity.

The written [`STURMIAN-ATTEMPT.md`](STURMIAN-ATTEMPT.md) excludes every
irrational mechanical halving schedule and every mechanical halving slope
at most `log_2(3)`. It also excludes the substitution `1→110, 0→011`.
Mechanical words have at most k+1 factors of length k. For the substitution, the factor count is
less than 12k, while aligned three-step growth is at most 9/8; the exact
inequality `(9/8)^4 < 2` closes the collision argument. These exclusions
also hold after finite initial segments. The rational extension, factor
counts, and asymptotic steps are written proofs, not locally compiled Lean
claims. The complexity method is classical; see
[Dubickas, Theorem 5 and its proof](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C40C0C07FEC20797475BB2899C436C9A/S0017089508004655a.pdf/on_integer_sequences_generated_by_linear_maps.pdf).

For positive cycles, [`CYCLE-ATTEMPT.md`](CYCLE-ATTEMPT.md) applies the
packing idea to the distinct members of one primitive cycle. It obtains
`0 < H log 2 - k log 3 < C m^(-δ)`, where m is the cycle minimum, C is
explicit, and `δ=log_32(3456/3125)>0`, independently of the period k.
The note also shows exactly why this fails to prove cycle uniqueness:
infinitely many integer pairs (H,k) remain compatible with the scalar
inequalities. The ordered divisibility conditions are still missing.
This cycle bound is a written proof and is not claimed as a competitive
numerical exclusion record.

[`CYCLE-WORDS.md`](CYCLE-WORDS.md) attacks the ordered condition directly.
For a cycle word consisting of r repeats of a fixed block followed by a fixed
connector, its denominator must divide a constant determined by those two
blocks. [`CollatzCycleBlocks.lean`](CollatzCycleBlocks.lean) checks the finite
affine elimination, cancellation, and the zero-constant case. The written
note derives finite-candidate results and excludes additional word families.
It supplies no bound on the complexity of every possible cycle word.

The cycle analysis now extends to arbitrary positive halving exponents.
[`CollatzCycleBudget.lean`](CollatzCycleBudget.lean) checks the exact centered
budget `3^q 2^(2R+E) ≤ 5^q 3^R`, where q counts exponent-1 steps, R counts
the other steps, and E sums their excess above two. The explicit premises
are the cycle equations, closure, positive exponents, and states at least
seven. The written [`GENERAL-CYCLE-DEFECTS.md`](GENERAL-CYCLE-DEFECTS.md)
establishes that minimum restriction for a nontrivial integer cycle and
derives `k<3q`, `H<5q`, a bound on every exponent, and a height bound.
This supersedes the earlier quadratic count estimate with a stronger linear
one. The parameter q remains unbounded.

[`CYCLE-EXTREMA.md`](CYCLE-EXTREMA.md) solves the ordering optimization for
fixed `(k,H)` over rational cycles: mechanical words maximize the smallest
cycle value, with a quantified loss for every other word. Its generic
prefix-rotation step is checked in
[`CollatzCycleExtrema.lean`](CollatzCycleExtrema.lean); the weighted extrema
and equality cases are written proofs. The notes construct primitive,
nonmechanical positive rational cycles with unbounded minimum. Those satisfy
the real inequalities and expose why integer divisibility remains essential.

The constructed one-swap families are now excluded as integer cycles in
[MECHANICAL-SWAP-EXCLUSION.md](docs/MECHANICAL-SWAP-EXCLUSION.md), at every
length. A mechanical binary word with one adjacent unequal-bit swap has few
distinct parity factors, forcing any integer cycle to have an exponentially
large diameter. Its rational height bound then forces exponentially close
powers of two and three. Matveev's published bound, exact rational separation,
and finite certificates close this family. The complete argument is written;
the generic range lemmas and identified arithmetic are checked in Lean.

The same note obtains a necessary condition for every primitive cycle:
if its parity word differs from a same-count mechanical word at 2h positions,
then its period is effectively bounded for each fixed h. In any hypothetical
family with periods N tending to infinity,
liminf h/√N ≥ √(log 2/(2 log 3)). This argument supplies no uniform bound on h.

[MECHANICAL-DISTANCE-EXCLUSION.md](docs/MECHANICAL-DISTANCE-EXCLUSION.md)
now excludes h≤31 at every period: every nontrivial primitive cycle must
differ from every same-count cyclic mechanical word of slope p/N in at least 64 positions.
Matveev and exact rational separation reduce this family to N<12288. Lean
checks that each remaining count pair either contradicts the diameter bound
or forces an odd state below one million. A new direct Lean certificate
proves convergence for every start 1 through 1,000,000, with no escape-window
alternative, and kernel soundness then excludes the cycle. The all-period
argument is written; its finite arithmetic and reachability components are
formalized. It gives no upper bound on h and does not address divergence.

The separate [local separation proofs](results/cycle_separation_notes.md)
exclude single transfers in repeated blocks and single-copy replacements
when at least three copies were present.

## Audit of a proposed non-divergence route (2026-10-08)

The search result for Eltgroth's [v1.2 manuscript](https://zenodo.org/records/19054281)
claims non-divergence for every positive integer. Its
[v1.3 replacement](https://zenodo.org/records/19058317) explicitly retreats to
a density statement and acknowledges the missing pointwise implication.
Neither version supplies an accepted dependency for this repository.

There is also an independently checked obstruction to the finite-modulus
argument used in its tower re-entry analysis. Distinguish the odd map
\(F(n)=\operatorname{odd}(3n+1)\) from its first-return map \(R\) to
\(1\bmod4\). Put \(\rho(k)=(2^k-5)/3\), for odd \(k\ge5\).
Direct iteration gives
\[
 R(\rho(k))=2\cdot3^{k-3}-1,\qquad
 R^2(\rho(k))=(3^{k-2}-1)/2.
\]
For completeness, the first odd step from \(\rho(k)\) removes two
factors of two and lands at \(2^{k-2}-1\). The next \(r\) odd steps
give \(2^{k-2-r}3^r-1\), for \(0\le r\le k-3\).
All values before the last are 3 modulo 4; the last is 1 modulo 4.
Thus the first return uses \(k-2\) odd steps with deposits
\((2,1,\ldots,1)\). Its output is 1 modulo 8, and one more odd step
with deposit 2 gives the displayed second return, which is 1 modulo 4.

Now choose \(k=2^{s+1}+1\), \(s\ge1\), and write
\(x_s=R^2(\rho(k))\). Then
\[
 \boxed{\nu_2(3x_s+1)=s+2.}
\]
An elementary induction proves
\(3^{2^{s+1}}=1+2^{s+3}q_s\) with \(q_s\) odd:
\(q_0=1\) and \(q_{s+1}=q_s+2^{s+2}q_s^2\).
Also \(3x_s+1=(3^{2^{s+1}}-1)/2\), proving the box.
[TowerDepositObstruction.lean](lean/TowerDepositObstruction.lean) kernel
checks this induction, the equation for the explicitly defined \(x_s\),
and divisibility by \(2^{s+2}\) but not by \(2^{s+3}\), for every \(s\).
The identification with the two first returns is the written argument above.

Consequently no finite modulus in \(k\) can fix even the **first deposit
of the third contracting return** on every residue class: a finite table
would have bounded entries, whereas these deposits are unbounded. The first
contracting return itself already has an unbounded number of odd steps.
Pointwise finite dependence on binary digits therefore does not provide
the uniform finite partition needed for the manuscript's fixed-coefficient
argument. A fixed number of odd steps and a fixed number of contracting
returns cannot be interchanged. This identifies a gap in that proposed
proof; it does not disprove tower re-entry finiteness by another method.

The independent [Rust replay](src/bin/verify-tower-deposits.rs) checks the actual
first-return stopping rule for \(s=1,\ldots,13\), including a 16,384-bit
seed. All checks passed. The [verification record](results/tower-deposits/verification.json)
separates the universal kernel arithmetic from the written orbit argument
and these finite examples. Reproduce with `lean lean/TowerDepositObstruction.lean`
and `cargo run --release --locked --bin verify-tower-deposits`.

The audit rules out importing this proposed shortcut to non-divergence.
It neither produces a divergent orbit nor removes either unresolved
possibility below. A repaired re-entry argument would have to handle
unbounded deposit patterns, and a density estimate would still need a
separate pointwise argument.

## Audit of a claimed universal 200-step budget

The [CollatzLayerA v8.1 source audit](docs/BUDGET-AXIOM-AUDIT.md) found
that its claimed complete proof imports an axiom asserting at most
44 odd and at least 71 even ordinary steps in some prefix of length
at most 200, for every large start congruent to 3 modulo 4.
The explicit start `2^111−1` contradicts it: every such prefix has
`ceil(k/2)` odd and `floor(k/2)` even steps.
[BudgetAxiomAudit.lean](lean/BudgetAxiomAudit.lean) kernel checks all
201 counts and negates the stated universal axiom. It also proves that
this witness reaches 1 after 1,476 steps. This is a counterexample to
the imported assumption, not to Collatz. An independent exact replay
checks 105 instances of the growing-prefix family; no full foreign
repository build or convergence proof for all those instances is claimed.
[Verification](results/budget-axiom-audit/verification.json).

## Real-series density argument: a necessary source correction

An explicit symbolic construction now demonstrates the real/2-adic gap
described earlier in [APERIODIC-ATTEMPT.md, Section 6](APERIODIC-ATTEMPT.md#6-an-explicit-counterexample-to-identifying-real-and-2-adic-series-limits).
It has an aperiodic word of lower one-density strictly above \(\log_3 2\),
yet its real Collatz-series sum is exactly \(-2\). The same series has an
odd 2-adic limit, so the two limits cannot be identified.

This contradicts an intermediate real-irrationality inference and the
limit-identification argument in the [López–Stoll 2021 preprint](https://arxiv.org/html/2101.12747),
Sections 2 and 6. It does not disprove that preprint's stated theorem about
rational Collatz trajectories. That theorem is not imported here to claim
exact critical lower density or to exclude all automatic itineraries.
The independently proved restrictions in this repository remain valid.

[RealShadowObstruction.lean](lean/RealShadowObstruction.lean) checks the
all-index integer invariants and density inequality. Real convergence,
aperiodicity, and the two-metric conclusion remain written deductions;
2,000-step exact replay and four parity-prefix reconstructions passed.
The [verification record](results/real-shadow/verification.json) separates
these scopes. This construction is not a positive-integer orbit and is
not a counterexample to Collatz.

## First-passage refinement of the orbit bound

The [first-passage argument](docs/ORBIT-PACKING-LOG.md#6-first-passage-refinement-2026-10-08)
strengthens the uniform interval count for every nonrepeating orbit and
every cycle. With \(\sigma=H_2(\log_3 2)\), it proves the written bound
\[
 \#(S\cap[a,a+L))\le C\,
 \frac{L^\sigma[1+\log(1+\log L)]}{(1+\log L)^\beta},
 \qquad
 \beta=\frac32-
 \frac{\log(\log_3 2/(1-\log_3 2))}{\sigma\log3}
 \approx0.9862105455.
\]
In particular the earlier square-root logarithmic denominator can be
replaced by exponent \(9/10\), with an unspecified absolute constant.
The proof groups states by their first coefficient crossing below a chosen
threshold, rather than only by the weight at the final observation time.
Each group maps into a shorter interval; a uniform ballot estimate counts
the remaining parity words.

[FirstPassagePacking.lean](lean/FirstPassagePacking.lean) kernel checks the
new exact transport, crossing-weight uniqueness, and power comparisons.
The external probability estimate and the complete analytic induction
remain written dependencies. The [verification record](results/first-passage/verification.json)
records 454,632 finite image checks and 135 independent partition checks.
This gives stronger necessary growth and summability restrictions, but no
upper bound contradicting all divergent orbits and no full cycle exclusion.

## Büchi models and arithmetic repetition certificates

The [automata investigation](APERIODIC-ATTEMPT.md#7-büchi-automata-and-exact-arithmetic-for-repeated-blocks)
proves in writing that the complete positive-integer parity language is
not omega-regular. It also proves that every Büchi language consisting
entirely of genuine positive-integer parity streams contains only
eventually cyclic orbits. These statements restrict exact recognizers
and sound sublanguages; they do not exclude useful overapproximations
or automata with additional arithmetic state.

For a block \(F(x)=(Ax+B)/D\), its defect
\(\Delta(x)=(D-A)x-B\) gives finite certificates:
an integer prehistory of \(r\) copies ending at \(m\) requires
\(A^r\mid\Delta(m)\), and a forward history starting at \(n\) requires
\(D^r\mid\Delta(n)\). [BuchiArithmetic.lean](lean/BuchiArithmetic.lean)
checks these necessities, the finite cutoff, and fixed-point rigidity
under arbitrarily long inverse pumping. The sufficiency of the tests
for actual parity blocks and the automata arguments remain written.
The [verification record](results/buchi-arithmetic/verification.json)
includes 783,360 directional checks and 2,048 forbidden odd-prefix
extensions. A changing block changes the defect, so these individual
counters do not yet give a ranking function for an arbitrary orbit.
The kernel-checked family \(2(2^k-1)\to2^k-1\) shows that switching
from the even-block counter to the odd-block counter can raise it
from 1 to \(k\) in one step. A uniform bound on such resets is therefore
unavailable; an additional size-dependent argument is needed.

The [subsequent size-ranking test](APERIODIC-ATTEMPT.md#8-why-finitely-many-valuation-corrections-do-not-repair-a-size-ranking)
rules out a specific proposed repair. The genuine path
\(192s-5\to288s-7\to432s-10\to216s-5\) grows overall while preserving
the endpoint valuations of \(n,n+1\) at 2 and 3; taking \(s\) divisible
by a chosen modulus also preserves that residue. Its finite arithmetic
is kernel checked. A written extension constructs such growing paths
for any fixed finite collection of polynomial valuations and residues.
Consequently no rank nondecreasing in size when these features are
held fixed can strictly decrease at every step outside a finite set.
This eliminates that class of ranking attempts, without excluding
more general ranks or proving convergence.

## Coalescence induction and an unbounded horizon

[CoalescenceDescent.lean](lean/CoalescenceDescent.lean) proves that Collatz
is equivalent to every start above 1 sharing an iterate with a smaller
positive start, allowing different times on the two orbits. This extends
the available induction certificates beyond direct descent. At depth eight,
the kernel verifies 240 of 256 residue classes, including three additional
classes obtained by coalescence. Sixteen infinite classes remain; the
reduction does not prove convergence for them.

The same module proves a universal limitation: **for every fixed horizon,
some positive start cannot meet any smaller start within that many steps
on either orbit.** This includes unequal meeting times and arbitrary
smaller positive starts. The proof uses starts that are -1 modulo a large
power of 2 and 0 modulo a corresponding power of 3. It does not construct
an orbit that fails to converge; the chosen start depends on the horizon.

The [argument and remaining classes](APERIODIC-ATTEMPT.md#9-coalescence-induction-and-its-finite-horizon-limit)
and [verification record](results/coalescence/verification.json) separate
the universal kernel theorems, the kernel depth-eight table, and independent
Python checks at larger depths. A universal coalescence proof still needs
an unbounded, start-dependent argument; expanding a fixed table cannot
settle the conjecture by itself.

[CoalescenceHeight.lean](lean/CoalescenceHeight.lean) sharpens this limitation:
for every K≥1 there is a start between `3^K` and `6^K` that cannot meet
any smaller start within K steps on either side. Thus a uniform search
bound growing more slowly than the logarithm of the start is impossible.
The module also proves that 27 has no smaller-start meeting before its
own step 59, allowing arbitrarily long time on the smaller orbit.
These are kernel results; the [separate verification record](results/coalescence-height/verification.json)
distinguishes them from finite tests of possible logarithmic upper bounds.
No universal upper bound or first-multiplier-drop-to-coalescence theorem
has been established.

The subsequent [bidirectional rank search](APERIODIC-ATTEMPT.md#11-bidirectional-ranking-search-and-a-finite-affine-obstruction)
tested global ranks that may decrease along either direction of a Collatz
edge. [CoalescenceEnvelope.lean](lean/CoalescenceEnvelope.lean) proves the
sufficient rank criterion and a two-sided affine envelope on the growing
CRT classes. Exact SMT searches rejected all 22 tested residue moduli.
A written argument using the envelope excludes every finite family of
positive-slope affine rank formulas, even with arbitrary assignments to
integers and finite exceptional ranges. The full finite-family argument
is not Lean formalized; [the verification record](results/coalescence-envelope/verification.json)
separates it from the kernel lemmas and SMT checks. Nonlinear or infinitely
parameterized ranks remain possible; none has yet proved convergence.

The [four-feature valuation follow-up](APERIODIC-ATTEMPT.md#12-a-four-feature-valuation-rank-obstruction)
also excludes bounded-below ranks of the form
`C log₂n + a ν₂(n) + b ν₂(n+1) + c ν₃(n) + d ν₃(n+1)`, `C>0`,
from supplying a decreasing adjacent edge outside any finite base.
Five infinite progression patterns lead to 108 exhaustive linear
contradictions. Their finite certificates and progression identities are
kernel checked; the full real/logarithmic deduction is written. The
[verification record](results/valuation-graph-rank/verification.json)
keeps these scopes separate. General nonlinear valuation ranks remain open.

The [quadratic follow-up](APERIODIC-ATTEMPT.md#13-proper-nonlinear-ranks-and-a-quadratic-obstruction)
extends the written exclusion to every quadratic polynomial of the same
four valuations plus `C log₂n`, `C>0`, when the rank has finite sublevel
sets. This condition prevents infinite descending paths, which boundedness
below alone does not do for real ranks. A new kernel graph lemma forces
natural-valued ranks to decrease forward on multiples of three; its
written proper-real extension supplies necessary coefficient restrictions.
Six progression patterns and 162 kernel-checked arithmetic certificates
then contradict local progress. The [verification scope](results/quadratic-valuation-rank/verification.json)
separates the formal inputs from the written real and polynomial arguments.

The subsequent [graph orientation theorem](APERIODIC-ATTEMPT.md#14-graph-ranks-must-follow-the-forward-map-outside-the-base-closure)
is stronger for proofs with a verified finite base: well-founded local
graph descent necessarily follows the forward map outside the base's
forward closure. Combining its kernel proof with the earlier growing
feature-matched paths excludes arbitrary nonlinear corrections from any
fixed finite list of polynomial valuations and residues, when the rank
is nondecreasing in size at fixed features. The broad corollary is written;
the natural-rank four-valuation case is kernel checked. This requires
bounded forward closure of the base and does not prove Collatz or exclude
all possible ranks. [Verification scope](results/graph-rank-orientation/verification.json).

The [binary-digit follow-up](APERIODIC-ATTEMPT.md#15-separated-binary-blocks-and-weighted-digit-pattern-ranks)
tests information outside the polynomial-valuation class. Four infinite
families rule out weighted bit length plus zero-padded binary-window
counts, for every fixed window width and arbitrary real coefficients.
Their rank changes cancel with positive weights `(2,1,1,1)`.
The separated-block integer-rank theorem is kernel checked; the universal
window-count and real-score interpretation is written. [Verification](results/digit-block-rank/verification.json).
General boundary-dependent and non-additive digital ranks remain open.

The [inverse-basin audit](APERIODIC-ATTEMPT.md#16-inverse-basin-counts-do-not-supply-an-injective-orbit-packing-contradiction)
checks a different proposed route: combining inverse-tree lower bounds
with the project's orbit-packing upper bound. Kernel results show why
the injectivity hypothesis prevents that direct comparison: roots not
divisible by three have basin collisions, while forward-closed injective
subsets of a single basin must be chains. In the basin of one, such
subsets contain only the two shortcut cycle states. A new branching-set
estimate or an injective-chain lower bound is still missing; no density
contradiction follows. [Verification](results/inverse-basin-audit/verification.json).

The [quantitative follow-up](APERIODIC-ATTEMPT.md#17-the-inverse-fibre-multiplicity-loss-is-exponentially-large)
shows that the worst same-time, same-weight fibre at depth k has at least
`ceil(4^k/((k+1)3^k))` members. The written pigeonhole proof uses parity-word
counts and the exact residue-image bound. Kernel lemmas show that fibre
partitions repeat in every aligned block, and certify 48 colliding starts
per block at depth 16. Thus a uniformly small collision correction cannot
repair the basin-packing comparison.
[Verification](results/inverse-fibre-growth/verification.json).

The [uniform branching result](APERIODIC-ATTEMPT.md#19-uniform-inverse-branching-within-every-unit-root-basin)
strengthens this obstruction inside each fixed unit-root basin. Lean proves
that every a not divisible by three has 2^h distinct positive unit ancestors
at time 6h and weight h, with `3^h*n≤64^h*a`. Thus even a hypothetical
exceptional component cannot have subexponential unrestricted fibre sizes.
These trees also exist in the known basin of one; they do not give a
lower bound on one forward orbit or prove convergence.
[Fresh builds and replay](results/uniform-inverse-branching/verification.json).

A [targeted review of openai/math](APERIODIC-ATTEMPT.md#18-methods-reviewed-from-the-openai-mathematics-collection)
identifies collision-aware entropy accounting and scale-dependent trapping
as methodological leads, and records their missing Collatz hypotheses.
No theorem from that external collection is used as a proof dependency.

The subsequent [mixed-residue construction](APERIODIC-ATTEMPT.md#20-every-unit-root-basin-meets-every-mixed-residue-cylinder)
shows, in a written proof, that the inverse basin of every root coprime
to three has arbitrarily large members in every residue class modulo
`2^A*3^B`. Hence convergence of an entire tail of even one such class
would imply the full conjecture. If a counterexample exists, every class
instead has both convergent and nonconvergent starts. Lean verifies the
conditional arithmetic transport; the universal modular lifting is
written. This gives no sufficiently small predecessor or trapping bound.
[Verification](results/basin-residue-shadow/verification.json).

The [quantitative refinement](APERIODIC-ATTEMPT.md#21-linear-cost-residue-embeddings-and-their-sharp-fixed-prefix-limitation)
gives bounded time and a linear size cost for each fixed cylinder, with
an injective construction on odd unit roots. It can transfer counts of
bad roots into any cylinder with only a constant size rescaling. The
sharp worst multiplier of the fixed-prefix/pure-halving scheme exceeds
one, and infinitely many roots admit no smaller value anywhere on its
constructed path. Other paths are not excluded. Size and injectivity
lemmas are kernel checked; the existence and sharpness arguments are
written. [Verification](results/residue-shadow-cost/verification.json).

The [adaptive inverse audit](APERIODIC-ATTEMPT.md#22-all-bounded-inverse-paths-and-a-unit-root-meeting-obstruction)
checks all inverse branches: every ancestor of `3^K*q+1` within K
steps is an explicit lift of an ancestor of one, and is at least its
root. This is kernel proved. A written extension excludes every
smaller-start meeting with both times at most K when additionally
`2^K` divides `n+1`. These witnesses are coprime to three, unlike
the earlier CRT witnesses divisible by three. No unbounded adaptive return
rule is excluded. [Verification](results/adaptive-inverse-barrier/verification.json).

The [half-multiplier criterion](APERIODIC-ATTEMPT.md#23-a-half-multiplier-margin-that-guarantees-actual-descent)
supplies a positive sufficient estimate. At the first time k with
`3^wt(k,n)/2^k≤1/2`, Lean proves
`3*2^k*U^k(n)≤3^wt(k,n)*(3*n+2*wt(k,n))`. At that crossing,
`2*wt(k,n)<3*n` guarantees actual descent. In particular, any half
crossing by time n guarantees descent by that time. A kernel theorem
combines this with a convergent finite base to give a sufficient global
certificate. Existence of these crossings within the required budget
remains unproved. Exact Python checks cover starts 1..32768 and 3,072
CRT-family instances; they do not supply the universal premise.
[Verification](results/half-slope-descent/verification.json).

The [first-drop budget](APERIODIC-ATTEMPT.md#24-a-size-budget-for-a-first-multiplier-drop-below-one)
also permits smaller coefficient margins. With `A=3^wt(k,n)`,
`D=2^k`, and k a first drop below one, Lean proves
`3*D*U^k(n)≤A*(3*n+wt(k,n))` and descent when
`A*wt(k,n)<3*n*(D-A)`. A kernel power-budget theorem and the written
logarithm estimate give the sufficient size condition
`k^26≤(3*n)^5` for first drops with `k≥10^4000`.
The exact integer gap can also be checked directly at smaller times.
Neither a universal first-drop time nor the unrestricted coefficient
stopping-time claim is proved.
[Verification](results/first-slope-budget/verification.json).

The [weighted survivor investigation](docs/WEIGHTED-SURVIVORS.md) keeps
one certified floor, H=64, and the finite mass
`M_k=sum_{tau_64(n)>k} n^(-3/2)`. Vanishing mass is equivalent to every
start reaching that floor. Exact predecessor transport retains the
odd-source cutoff and affine correction. The kernel checks the inverse
branches, finite inverse-cone characterization, base convergence, and
integer comparisons used in the conditional contraction bound.

The written analysis distinguishes two targets. An exponential mass
envelope is equivalent to a universal `O(log n)` floor-hitting bound.
A fixed contraction at merely infinitely many horizons already suffices
for convergence, without that timing conclusion. Specifically, if the
eligible residue-2 mass `Q_k` is at most `69 M_k/200` infinitely often,
then full Collatz follows. The unconditional critical bias bound gives
strict positive loss at each horizon, but does not prove that the sum of
relative losses diverges. That is the remaining global estimate.

Exact Python enclosures independently refute `Q_k<=M_k/3` at k=19
and verify the weaker 69/200 bound only for k=0,...,36. The last cone
contains 2,510,783 absorbed starts. No all-time or infinitely recurrent
share bound is proved. A written all-odd-path argument also excludes
pointwise inverse contraction for every weight uniformly comparable to
`n^(-s)`, while leaving aggregate contraction open.
[Verification](results/weighted-survivors/verification.json).

The [closure obstruction](docs/WEIGHTED-BASIN-BARRIER.md) tests a possible
way to prove the missing aggregate estimate. Backward closure, cofiniteness,
and a provably absorbed finite complement do not imply uniform weighted
contraction. A written construction gives counterexamples for every fixed
block length, even after any fixed amount of survival information. Its
supporting all-index rising paths end at powers of two and converge;
their integer arithmetic and ancestor-basin boundary are kernel checked.
The constructed populations need not be actual survivor sets S_k.

The same construction rules out a uniform lost-mass bound `c*mass^p` on
that class whenever `1<=p<log_2(3)`. A concrete counterexample to the
`p=3/2,c=1` estimate uses a source and target that the kernel checks reach
one in 560 and 496 shortcut steps. Bounds with larger exponents are not
excluded here, and none is established. The proof must retain additional
information about the actual common clock, or obtain a weaker loss
estimate that still forces the mass to zero.
[Verification and scope](results/weighted-basin-barrier/verification.json).

The [finite-path extension](docs/FINITE-PATH-PACKING.md) retains information
about exact first-entry paths. The packing induction now applies to every
finite trajectory with distinct states, giving `256 L^sigma` states in
any interval of length L, where `sigma=H_2(log_3 2)<19/20`. At each
scale, discarding only the final observation-length positions restores
the required injective image inside the same prefix. The kernel checks
that finite transfer and proves distinctness up to first entry.

The written shell estimate then bounds the reverse correction sum before
first entry below Y by `4096 Y^(-1/20)`, independently of the entry time.
This gives a bound for each fixed-time, fixed-landing fibre in a dyadic
source interval, with kernel-checked odd-count uniqueness. The explicit
constant gives a useful margin only at an enormous floor. Exact replay
checks 19,082 finite first-entry paths and a separate 6,270-step large-floor
witness. Neither a union bound over all times nor universal first entry
follows. The mass of eternal survivors remains uncontrolled.
[Verification and scope](results/finite-path-packing/verification.json).

The [equal-weight fibre analysis](docs/EQUAL-WEIGHT-FIBRES.md) gives two
kernel affine envelopes after shifting states by one. A complete inverse
fibre with k steps and j odd steps contains at most `2^(k-j)` starts;
with at most one even step it contains at most one. A written consequence
gives the sharp uniform exponential rate of the inverse coefficient
moment, which is not a survivor-mass contraction.

Along a divergent trajectory, reciprocal summability supplies a bounded
normalized endpoint. The nested sets of starts that merge with it at
equal time and odd count must therefore eventually stabilize. The finite
cap and conditional stabilization are kernel checked; the divergence
bridge remains written analysis. No universal growth theorem for these
particular fibres is proved.

Two complete examples prevent overclaiming the approach. The kernel
proves `F_34(1)={1}` and `F_35(1)={1,159}`, so a finite plateau does
not certify stabilization. It also proves that 27 reaches one but has
no positive smaller equal-time, equal-weight mate at any time. A written
arrival-label argument supplies unboundedly many convergent examples of
this latter obstruction. Thus a universal smaller-mate induction cannot
require equal times and equal odd counts, even beyond a finite base.
The broader coalescence criterion remains available.
[Verification and scope](results/equal-weight-fibres/verification.json).

The [arrival-grade extension](docs/COALESCENCE-GRADES.md) now kernel-checks
the classification and makes the nonnegative minimal representatives
explicit: the least convergent start of grade `a>=0` is exactly `2^a`.
It also proves that allowing either unequal odd counts at a common clock,
or unequal clocks with equal odd counts, restores a criterion equivalent
to the full conjecture. Both universal meeting premises remain unproved.
For 27, any smaller partner at a common clock must have at least six fewer
odd steps; at equal odd counts its clock must be at least twelve steps
later. Both all-time lower bounds are sharp and kernel checked.

There is also a kernel termination bound conditional on finite odd/even
credit. If `2*wt(k,n)<=k+A` at every index, then the rank
`R(x,g)=2^(g+1)*(x-1)+g`, with `g=A+k-2*wt(k,n)`, strictly decreases
until one is reached. The hitting time is at most `2^(A+1)*(n-1)+A`.
A finite credit for each positive source is equivalent to full Collatz,
including exclusion of nontrivial cycles. A counterexample would exceed
each proposed credit A by time `R(n,A)+1`. No general source-dependent
credit bound is proved. A Python census through 2,000,000 and independent
direct replay supplement the kernel implications; neither finite check
supplies the missing universal bound.
[Verification and scope](results/coalescence-grades/verification.json).

The [parity-survival follow-up](docs/PARITY-SURVIVAL.md) strengthens that
conditional time bound to `4A+5b+71` when `n<=2^b`. In fact, the single
endpoint condition `2*wt(K,n)<=K+A` at `K=4A+5b+1` suffices; earlier
violations of the same allowance are permitted. The proof uses exact
growth while avoiding the kernel-certified base 1..64. A counterexample
would satisfy `5k<=8*wt(k,n)+5b` at every clock, hence would have lower
limiting odd frequency at least 5/8. The finite inequalities and time
bound are kernel checked; the limiting statement is their written
consequence. No individual-orbit estimate crossing this threshold is
proved. The exact inequalities also show that a proposed uniform
`O(log n)` credit bound is equivalent to a uniform `O(log n)` total
stopping-time bound, rather than an easier quantitative target.
[Verification and scope](results/parity-survival/verification.json).

The [parity-prefix fibre bound](docs/FIBRE-PREFIX-BOUND.md) improves the
universal multiplicity estimate. A kernel-checked recurrence `B(e,a)`
tracks both the number `e` of remaining even steps and the grid spacing
`3^a`. It stops at one member when `3^a+1>=2^e`, and otherwise splits
as `B(e-1,a)+B(e,a+1)`. Every same-time, same-weight fibre has at most
`B(e,0)` members. In particular, two even steps permit at most two
members, with a kernel all-index family attaining two at arbitrarily
large targets.

Written analysis bounds this recurrence by `2*alpha^e`, where
`alpha=1.726541...` and `alpha=2^delta`, `2^(-delta)+3^(-delta)=1`.
This extends the optimal uniform-target time-exponential rate for
coefficient moments to `s>0.497100...`, including the explicit bound
`Z(k,1/2,y)<=4000*(3/2)^(k/2)`. The kernel certifies the integer
comparisons supporting that explicit constant; the real-analysis
deduction is written. This remains a coefficient estimate whose right
side grows with time, not contraction of actual survivor mass. The
upper bound does not force new merging starts along an individual
orbit. No convergence conclusion is inferred.
[Verification and scope](results/fibre-prefix-bound/verification.json).

An [independent exit-mass replay](docs/SURVIVOR-EXIT-MASS.md) certifies
`M(k+1)<=0.993*M(k)` for the actual infinite survivor mass at floor64,
exponent3/2, for `k=0..126` and `k=128`. It uses exact first-entry times
through 2,000,000 and a written infinite-tail bound: known exit mass
divided by a full mass upper bound gives a lower bound on relative
loss. All numerical comparisons are exact integer Python checks, not
new Lean proofs. The first inconclusive test, at k=127, does not refute
the actual contraction inequality. The 128 certified horizons do not
establish infinitely many contractions, vanishing survivor mass, or
Collatz. [Verification and scope](results/survivor-exit-mass/verification.json).

A [certificate budget](docs/EXIT-CERTIFICATE-BUDGET.md) now quantifies
what an infinite extension of that test would require. Certifying the
factor 993/1000 at G distinct horizons requires a largest cutoff
`R >= 64*(1000/993)^(2G)`, even for an adaptive schedule. If the exit
lower bounds use integer scales at most S, then
`S > 4*(1000/993)^(G-1)` for G>=1. The abstract integer telescoping
theorem is kernel checked; the integral-tail and real-mass applications
are written. Exact comparisons bound the success count by 736 when all
cutoffs are at most 2,000,000, and by 9276 when all scales are at most
2^96. These necessary bounds do not predict attainable counts. Growing
cutoffs and scales still do not force new successful horizons, and the
existing 128 certificates remain the full certified scope.
[Verification and scope](results/exit-certificate-budget/verification.json).

A [weighted operator calculation](docs/KILLED-OPERATOR-BOUNDS.md) now
converts inverse coefficient estimates into bounds for actual source
weights. For killed composition `K_H f(n)=1_{U(n)>H} f(U(n))` on
`l1(n^(-s),n>H)`, with fixed H>=1 and s>1, the written proof gives both
spectral radius and essential spectral radius exactly `(3/2)^s`. At
H64,s3/2, its kth operator norm lies between `(3/2)^(3k/2)` and five
times that quantity. The kernel verifies the integer comparisons and
arbitrarily large surviving column witnesses; the Banach-space and
spectral arguments remain written analysis.

An explicit positive function of finite weighted norm, supported on
powers of two, has iterates that eventually vanish at each fixed source
while their norms tend to infinity. Its contributing sources all have
certified paths to one. This rules out uniform contraction on that whole
function space, even after finite-rank corrections or an equivalent
renorming. The actual mass is the norm of `K_H^k` applied to the constant
function, and its decay remains open. The result does not refute that
decay or add a successful survivor horizon.
[Verification and scope](results/killed-operator-bounds/verification.json).

## The two unresolved possibilities

A counterexample must either enter a nontrivial positive cycle or have an
unbounded orbit. If no value repeats, the orbit eventually leaves every finite
set, since revisiting any value would make the subsequent trajectory periodic.

The cycle equation is exact. For a positive exponent word, set

\[
 D=2^H-3^k,\qquad
 W=\sum_{i=0}^{k-1}3^{k-1-i}2^{h_0+\cdots+h_{i-1}}.
\]

Such a word gives a positive integer cycle precisely when D>0 and D divides W;
[`CollatzCycleCriterion.lean`](CollatzCycleCriterion.lean) now proves this
equivalence for every nonempty positive halving word, including intermediate
integrality, positive odd states, and the exact halving exponent at each step.
The theorem permits imprimitive repetitions of the known cycle. What remains
unproved is that every solution gives only the known cycle. Even proving cycle
uniqueness would leave aperiodic divergence to exclude. Published lower bounds
already make any nontrivial cycle enormous; these searches do not supersede
those bounds. [Hercher](https://arxiv.org/abs/2201.00406)

The [local-lift theorem](docs/CYCLE-LOCAL-LIFTS.md) rules out one proposed
way to close the divisibility gap: every positive-denominator word admits
exact residue-cycle witnesses modulo every \(2^a3^b\). The new Lean proof
checks actual integer edge witnesses, their exact halving exponents, and
the precision lost during division. These witnesses close only modulo
the chosen modulus. A complementary kernel lemma recovers \(D\mid W\)
when a fixed integer height bound makes the congruence an equality.
Thus larger residue-consistency graphs alone do not exclude the masks;
global integer information must remain in the test.

The [rank arithmetic](docs/MASK-RANK-ARITHMETIC.md) now gives a simpler
form of the mask equation at coprime counts. With `s=2k-N` and an explicit
unit `z` modulo `D`, the edit coefficients in mechanical rank order are
`c_j = 2^(N-2) z^j` modulo `D`. Their total satisfies `gcd(C,D)=1`, and
integer realizability is equivalent to
`(1-z) sum_j epsilon_j z^j = 1` modulo `D`.
The modular algebra and phase-exponent identity are kernel checked; the
mechanical reindexing is a written bridge. This is an equivalent condition,
not an all-mask exclusion. A separate written subset-sum argument shows
that divisibility tests with a fixed bounded combined modulus eventually
allow some mask, so those tests alone cannot settle the unbounded family.

Negative expected drift and almost-bounded-minimum results do not establish
convergence to one.
Tao proves almost-bounded orbit minima in logarithmic density, which is not a
theorem that almost every orbit reaches 1 or becomes periodic.
[Tao's theorem](https://arxiv.org/abs/1909.03562)

A [written natural-density version](docs/NATURAL-DENSITY-ALMOST-BOUNDED.md)
now gives `#{N≤X: Col_min(N)>N₀} ≪ X(log N₀)^(-c)`, so almost bounded
minima hold outside a set of natural density zero. The proof follows
Tao's Remark 1.16. His Fourier bound survives a tilt by `e(θ|a|)`, which
gives fine-scale mixing jointly with the total valuation. A renewal lemma
for `{k log₂3}` then recovers his first-passage constant `2/ln(4/3)`.
Tao's propositions and an irrationality exponent for `log₂3` are external
inputs. The [numerical checks](results/natural-density/verification.json)
are floating-point and Monte Carlo sanity checks only. The audit supplies
the uniform harmonic counting bound and renewal tail estimate explicitly.
Stabilisation throughout the interval of scales also gives a written
proof that each set `Col_min(N)≤B` has a natural density, and that these
densities tend to one as B grows. This written argument alone does not
establish positive density for the basin of 1. The exceptional set still
need not be empty.

The [total-variation deduction](docs/DENSITY-TO-POINTWISE.md) strengthens
this written consequence: the full distribution of orbit minima among
starts up to X approaches a probability law p at rate `O((log X)^(-c))`,
uniformly over all sets of minima. It also gives a direct proof of the
almost-bounded-minima estimate from first-passage stabilisation.
Coalescence-component densities form a countably additive probability
distribution. This does not determine `p_1`, the density of convergence
to one. With only the older published `X^0.84` inverse-basin bound,
even `p_1=1` would have needed a better exceptional-count estimate for
that comparison to exclude a counterexample.

The newer [positive predecessor-density theorem has passed independent
source replay](docs/PREDECESSOR-DENSITY-REVIEW.md). Both published
archives and all 404 assembled files were authenticated; all 389 Lean
modules passed and the three public roots report only `propext`,
`Classical.choice`, and `Quot.sound`. Pinned third-party compiled
libraries were reused. The external theorem is now a verified input
within that scope. It proves that upper natural density one for
convergence excludes every positive counterexample. With the written
minimum law, `p_1=1` suffices without an improved error rate; `p_1>0`
also follows. The remaining premise `p_1=1` is still unproved.

The written first-passage argument also gives natural densities `r_a`
for predecessor sets of each fixed odd target. An early-valuation bound
puts the first-passage landing above `x^(7/10)` with probability
`1-O(x^(-c))`, extending the profile argument to every positive target.
Finite orbit packing implies `sum r_a ≤ 256 L^σ` over odd targets in
any length-L integer interval, and `≤512 L^σ` over all targets, where
`σ<19/20`; uniform positive target-independent lower bounds are therefore
impossible. Along a forward orbit these densities increase to its
component density. Targets divisible by three have density zero because
their predecessors are only repeated doublings; the external PLD theorem
makes all other target densities positive. Neither the summed upper bound
nor positivity excludes a sparse divergent orbit. These are
[written deductions](docs/DENSITY-TO-POINTWISE.md#4-densities-of-odd-target-predecessor-sets),
not new kernel proofs or a proof of the remaining density-one premise.

A [further first-passage argument](docs/PREDECESSOR-DENSITY-FLOW.md)
gives a limiting landing law whose largest atom tends to zero as the
floor grows. Combining it with finitely many first-hit paths below the
floor proves `r_b -> 0` uniformly for large targets b within each fixed
predecessor basin `P_a`. In particular `r_(2^j a) -> 0`. For an odd
nonperiodic root this removes the remainder from the finite inverse-branch
partition and proves `r_a = sum_k r_((2^k a-1)/3)` over eligible k.
The finite fibre bound and nonperiodic branch-disjointness are kernel
checked; the limiting laws and infinite sum remain written analysis.
The threshold depends on the fixed basin. Later states of a divergent
forward orbit lie outside every earlier fixed basin, so this new decay
does not yet contradict their increasing densities or prove `p_1=1`.

A [target-uniform approximation](docs/UNIFORM-PREDECESSOR-APPROXIMATION.md)
now strengthens the written density limit to
`sup_a |#{n<=X: n reaches a}/floor(X) - r_a| = O((log X)^(-c))`.
The new kernel comparison says that a hit is either after first passage
or shares the target's passage mark, including nonentry. The earlier
small-atom bound then gives a Cauchy estimate uniform over all targets.
It also approximates the entire function `a -> r_a` by a finite weighted
sum of the actual forward-orbit indicators of small seeds. Eleven new
Lean theorems and separate finite checks passed; the analytic limits and
rate remain written, conditional on the earlier first-passage estimates.
Uniformity permits a moving target but does not make its density small:
in a hypothetical divergent component, a sufficiently late target can
receive every component start below X. Its observed proportion and r_a
can both approach the positive component density. That missing smallness
bound, and exclusion of nontrivial cycles, remain unresolved.

A [branch-density audit](docs/DENSITY-BRANCH-LEAKAGE.md) makes the missing
comparison more precise. Along a hypothetical divergent Syracuse orbit
`b_j`, the unused ordinary branches `u_j=2(3b_j+1)` have summable densities
and summable ratios `r_(u_j)/r_(b_j)`. A lower bound on those ratios by
`kappa/(1+log b_j)` would contradict summability and exclude divergence;
no such bound is established. Even a target-uniform absolute lower bound
`r_a >= c/a` would not give this contradiction, because the existing
packing estimate makes reciprocal orbit values summable. The exact
finite replay passed 4551000 parent partitions, but its strongly unequal
branch counts are not certified asymptotic density ratios. These written
deductions do not exclude divergent orbits or nontrivial cycles.

An [explicit comparison map](docs/DENSITY-COUNTERMODEL.md) now shows
that these general density properties alone cannot supply the missing
comparison. It keeps even halving and the cycle `1 -> 4 -> 2 -> 1`,
but changes the odd branch. Half its starts escape despite a written
uniform lower bound `r_a >= 1/(2a)`, small first-passage atoms, a uniform
density limit, and logarithmic orbit packing. Fourteen kernel theorems
verify its escaping family and distinguish its map from ordinary Collatz.
Its density and packing calculations remain written, with separate exact
finite checks. It does not retain the `3n+1` odd-parent arithmetic or the
zero-density predecessor property at multiples of three. Those additional
arithmetic constraints remain potential inputs to the actual open problem;
this comparison is not a positive-integer Collatz counterexample.

A [finite-clock audit](docs/DENSITY-TIME-TRUNCATION.md) uses the actual
ordinary inverse congruences. Seventeen kernel theorems prove that every
target has at most 38 distinct twelve-step predecessors, with equality
at target 364, and give bounds at every even depth. A written corollary
bounds all sources hitting a target by time T by `195 * 38^(T/12)`.
Capturing a fixed positive fraction of starts through X at one target
therefore needs at least `(12/log 38) log X - O(1)` ordinary steps,
approximately `3.29889 log X`. This is a necessary clock, not a time
by which convergence has been established.

The same note proves in writing, under the preceding density inputs,
that positive accumulation values of `r_a` as `a -> infinity` are exactly
the densities of divergent components. For a fixed source sample, the
uniform error from truncating eventual hits is eventually exactly its
largest divergent-component fraction. Consequently, existence of a clock
whose uniform truncation error tends to zero is equivalent to exclusion
of divergence, using external predecessor positivity. The earlier uniform
limit over targets does not already supply this clock. Cycles remain a
separate problem. The independent replay checked 455 complete forward
fibres, 2184 residue fibres, and 24 finite clock comparisons; its sample
orbits all converge and make no assertion about infinite trajectories.

A [minimum-clock argument](docs/CLOCKED-MINIMUM.md) now retains both
passage times when coupling sources with a common first odd landing.
Conditional on the existing written first-passage stabilization, the
first attainment time of the **global orbit minimum**, divided by `log n`,
tends in natural density to `3/log(4/3)`, approximately `10.42818`.
The minimum exists even for a divergent orbit; its equality to one is
not asserted. Twenty-two kernel theorems establish exact minimum and
clock transfer, including the signed difference of first-minimum times.
The concentration and density arguments remain written analysis.

For any fixed target, the fraction hitting it by `c log n` tends to zero
below that coefficient and to its full predecessor density above it.
For the population clock `c log X`, the uniform truncation defect tends
to the largest component density below the coefficient and to the largest
divergent-component density above it. The equality case is undetermined.
In particular `11 log X` gives a concrete sufficient clock for each
fixed target's limiting density. Full Collatz would require the density
of hitting one within that clock to tend to one, using external PLD;
the argument only identifies this limit with the still-unknown `p_1`.
The finite replay passed 8192 complete trajectories, 57344 coupled clocks,
480 one-sided and 640 centered probability comparisons. These checks
do not certify the asymptotic conclusions or exclude divergent orbits.

A [coalescence and source-interval audit](docs/PREFIX-COALESCENCE-AUDIT.md)
tests whether whole-period parity statistics can determine that missing
`p_1`. Seven new kernel lemmas prove an all-depth reflection between the
shortcut `3n+1` and `3n-1` maps: endpoints sum to a power of three and
odd counts agree. This makes their adjacent weighted coalescence counts
identical at every depth, although the minus map has the separate cycle
`5 -> 7 -> 10 -> 5`. The first twenty counts match the known
[OEIS A398792](https://oeis.org/A398792); no novelty is claimed.

The earlier kernel fibre bound also gives the unconditional written
bound `F_(2^(6q))(6q) <= 390*(19/32)^q -> 0`, where `F_X(k)` is the
proportion through `X` entering the shortcut cycle by time `k`.
In contrast, the prior conditional clock argument gives
`F_X(ceil(11 log X)) -> p_1 > 0`. At that clock, the actual source
interval occupies only `Theta(X^(1-11 log 2))` of a full parity period.
The full-period average therefore cannot replace the required estimate
on the initial interval. The exact finite replay checks both maps through
depth 20 and entry times for all starts through 65536; it proves no
asymptotic density. The new audit supplies neither `p_1=1` nor a
counterexample to positive-integer Collatz.

A [sparse-perturbation construction](docs/SPARSE-COLLATZ-PERTURBATION.md)
tests the remaining inverse-congruence argument more sharply. It exchanges
two ordinary odd outputs at each of a geometrically spaced sequence of
inputs, changing only `O(log X)` values through `X`. The altered map
retains even halving, the known cycle, the allowed odd-image congruence,
at most two parents, and pure-doubling predecessor sets at multiples of
three. Its explicit path from `21845` escapes; actual Collatz sends that
same start to `65536` and then to one. The construction can preserve any
prescribed finite set of checked Collatz trajectories by delaying the swaps.

Twenty main kernel theorem roots were audited, including an exact
inclusion of an original unit-target basin into every altered unit-target
basin. External PLD therefore supplies positive lower density of both
convergence and escape in the altered map. A separate written coupling
argument transfers the existing large-floor passage premise: the chance
of encountering a changed input before the early old-map passage is
`O(x^(-c)) + O(x^(-3/5))`. Fixed-depth parity frequencies and the written
packing exponent also persist. Consequently the proposed logarithmic
relative-branch bound cannot follow from these shared properties alone.
The exact odd-parent value changes at the swapped images, so this supplies
no counterexample for actual Collatz. All finite checks passed, including
1048592 forward-source inverse checks and classification of the altered
map through 262144. No asymptotic fraction is inferred from those counts.

The follow-up [weighted loss identity](docs/WEIGHTED-DISSIPATION.md) returns
to the exact ordinary map. Multiplying a weight by `3n/(3n+1)` at each
odd input gives an exact finite conservation law: remaining weight plus
all preceding losses is one. Eighteen kernel roots verify the integer
accounting, its affine formula, concatenation, and geometric repetition
on any positive cycle. Using the earlier written packing estimate, the
infinite remaining weight is positive exactly for divergent orbits.

Conditional on the written passage premise, the entire distribution of
losses over odd targets, with remaining weight assigned to an infinity
symbol, has a natural-source total-variation limit. If `D_N` is weighted
first-hit density and `B_N` the cycle repetition factor, its mass identity
is `d + sum_(N odd) B_N*D_N/(3N+1) = 1`. External PLD makes `d=0`
equivalent to universal eventual periodicity; **the equality `d=0`
remains unproved**, and additional cycles are not excluded. The earlier
written clock theorem gives mean remaining weight tending to one below
`(3/log(4/3))*log X`, and to `d` above it, including clock `11 log X`.
Exact checks cover 2048 full sample paths and 436800 source-clock pairs
through source cutoff 65536. Their rational enclosures have no certified
asymptotic error. A related public weighted-density manuscript was read
as context; its new claims and formal audits were not adopted or replayed.

The [coalescence-tail follow-up](docs/COALESCENCE-TAIL.md) tests whether
balanced merging of adjacent inputs could make the remaining weight
vanish through dyadic refinement. The odd-count difference of two
adjacent shortcut trajectories holds or makes a fair unit step as each
new input bit is exposed. Stop its absolute value at the first zero.
Twenty-three audited kernel roots prove that its sum over `2^H` residues
is exactly `2^H`, and its sum over either initial-parity half is `2^(H-1)`.
Since its value is at most `H` and it vanishes on balanced-coalescent
pairs, the unmerged fraction is at least `1/H`, separately for either
initial parity. Thus the whole-period errors are not summable. A written
simple-walk coupling strengthens this to a central-binomial lower bound
of order `H^(-1/2)`; the coherent fair-bit fusion time has infinite mean.
Neither conclusion asserts divergence of a positive Collatz orbit.

A separate written argument shows that summable measures of changes in
the dyadic functions `2^k*W_infinity(floor(2^k*x))/floor(2^k*x)`, for
`1<=x<2`, would force `d=0`, assuming its previously conditional natural
mean exists. Balanced even adjacent pairs give exact stability on the
odd half-cells, but the full-period estimates cannot supply a summable
bound at depths within the source scale. This does not prove that the
actual refinement errors are nonsummable: later merging or equal zero
weights can make them much smaller. Exact checks through depth 20,
including 48151 independent direct pair paths and 456 nonzero quotient
lifts, passed. The missing actual-weight estimate and other-cycle
exclusion remain open; no new external density-one input was adopted.

The [next dyadic audit](docs/DYADIC-COALESCENCE-DEFECTS.md) rules out the
unweighted summability premise itself, on the actual source intervals.
For a convergent start with grade `g=t-2a`, the auxiliary weight
`V(n)=2^g/n` is at most `(5/6)^a`, where `a` counts odd inputs before
the first arrival at one. Each uninterrupted balanced binary refinement
increases the grade by one while keeping `V` bounded below. Its descendants
therefore have a uniformly bounded number of odd inputs. Eighteen kernel
roots check this arithmetic, finite parity-word injectivity, and the
sharper cap of three odd inputs for balanced descendants of one.

A written counting argument bounds such descendants by a polynomial
in their binary depth, so their fraction among all descendants tends to
zero. It follows that binary paths eventually using only balanced
refinements can visit the known basin later only on a null set. Reusing
the external theorem's positive lower density at one proves that the
actual eventual-unbalanced even-pair fractions `B_k` have divergent sum.
This uses neither the written natural-passage premise nor density-one
convergence. If full Collatz holds, almost every binary path still has
infinitely many such grade defects, while all infinite weights are zero.
Thus the earlier implication from summable `B_k` remains valid but has
a false premise under the replayed input. The smaller, actually weighted
change sets remain the relevant unresolved quantity. Fresh builds and
an exact first-arrival census through 524288 passed; all 389 external
project source, object, and log hashes were revalidated without a rebuild.

The [grade-weight moment follow-up](docs/GRADE-WEIGHT-MOMENTS.md) supplies
an unconditional quantitative bound for that auxiliary weight. Its finite
extension is `V_t(n)=2^t*U^t(n)/(4^a*n)`, where `a` counts odd inputs.
It decreases to the arrival-grade weight on the known basin and to zero
on every orbit that never reaches one. Thirteen kernel roots prove exact
integer affine identities and full-period moments: the principal mass is
`7^t`, and the scaled correction mass is `(10^t-7^t)/3`. A written source
split controls the correction separately, giving mean `V_T` through `X`
at most `(14/3)*X^(-log₂(8/7))` for every `T>=ceil(log₂ X)`, and the same
bound for its limit. No external density or passage theorem enters this
bound. It also makes auxiliary dyadic amplitudes summable almost surely.

The exact identity `V_t*W_t=(3/4)^a` prevents transferring that upper
bound to the escape weight. A separate written criterion weakens the
earlier finite-change condition: assuming the prior natural component
law and external PLD, any divergent orbit would force infinite squared
variation of the actual escape-weight dyadic refinements almost surely.
The required finite-variation estimate for `W_infinity` remains unproved,
as do vanishing escape mass and exclusion of other cycles. Fresh builds
and exact finite moment checks through depth 20 and source cutoff 1048576
passed; the new asymptotic auxiliary bound is a written deduction from
all-depth identities, not an extrapolation from those finite data.

The [actual escape-weight refinement audit](docs/ESCAPE-WEIGHT-REFINEMENTS.md)
uses `H_(s,k)=2^k*W_(s+k)(floor(2^k*x))/floor(2^k*x)` for `1<=x<2`.
Matching one extra time step to each binary refinement makes the even
child copy its parent exactly. Twenty-one kernel roots prove the finite
path arithmetic, reciprocal affine moments, and an explicit family of
parent-to-odd-child decreases at least `27/512` at arbitrarily fine
levels, even with offset `s=6` fixed. The refinements are not a
martingale, and their maximum jump does not tend to zero.

A written geometric tail gives finite total squared-increment energy
`E_s` at every fixed offset, with `E_s<=3s/2+23/4`. Exact rational
checks through binary level 12, together with that tail bound, give
`E_0<1/7` and `E_16>1/4`, disproving monotone energy contraction.
Neither fact excludes a larger bound independent of the offset.

The limiting criterion now needs no written passage-mixing premise.
A written rigidity argument shows that an actual Collatz-invariant
binary label with an almost-everywhere limit along binary prefixes has
a constant zero-or-one limit: exact odd arithmetic makes the real
scaling limit invariant under both multiplication by two and by three.
Applied to divergence, finite limiting squared variation would force
density zero or one. Replayed PLD at a divergent target and at one would
contradict either alternative. Thus a bounded subsequence of `E_s` at
offsets tending to infinity would exclude escape by Fatou, but that bound
is **unproved**. Other cycles also remain unexcluded. Fresh builds and
finite checks passed; the real energy and rigidity arguments are written.

The [coalescence energy caps](docs/COALESCENCE-ENERGY-CAPS.md) sharpen
the written estimate to `E_s <= (28401483/52428800)*s+6`, below
`0.542s+6`. Seventeen new kernel roots transport balanced coalescence
to the actual dyadic annuli and verify an all-offset integer cutoff.
A separate direct census through depth twenty supplies the finite
coalescence constants. The strongest levelwise certificate formed from
these counts and the existing geometric tail must itself grow at least
on the order of `sqrt(s)`, by the earlier written walk comparison.
This is a lower bound on that **upper-bound certificate**, not on `E_s`.
Thus deeper full-period counts alone cannot establish the bounded-energy
subsequence. The actual weights of unmerged pairs remain uncontrolled.
An even-input residue class also reaches equal odd counts at time eleven
without fusion; its base pair `6,7` is kernel proved never balanced,
although both starts reach one. Equal-count absorption therefore cannot
replace balanced coalescence in the energy cap. No divergent orbit or
additional positive cycle is excluded by this refinement.

The [ordered weight drift argument](docs/ORDERED-WEIGHT-DRIFT.md) now
controls one part of that actual weighted contribution. Before the odd
member of an adjacent even/odd pair has accumulated fewer odd steps than
the even member, a downward weight change requires a parent parity prefix
consisting of odd steps followed by even steps. Thirty-one new kernel
roots check the transition arithmetic, first-return endpoint order,
shifted reciprocal moments, and exactly `k+1` such prefixes on every
depth-`k` source annulus. A written source-height bound and nonnegative
summation give `sum_s N_ordered(s) <= 14` over **all** offsets and levels.
This is an actual weighted drift bound, not a coalescence-only cap.

The negative contribution after count reversal remains unbounded by the
present argument. An exact infinite family at offset six makes its
downward product tend to `81/1024` while both immediate parent time losses
tend to zero, excluding any uniform pointwise loss-charge constant.
The exhibited cells have summable lengths, so this does not refute a
bound on the integrated reversal contribution. A bounded subsequence of
its Cesaro means would suffice for the prior escape-exclusion criterion;
that estimate and the exclusion of additional cycles are still open.
Fresh kernel builds and independent finite rational checks passed. The
real drift estimates and all-offset sum remain written deductions.

The [reversal persistence argument](docs/REVERSAL-PERSISTENCE.md) strengthens
that obstruction. Eight new kernel roots prove original and shifted
endpoint-retention bounds, then show that every even-indexed family member
has parent value at least `1/2` and odd-child value at most `27/64` for
`3j-4` consecutive offsets. Its unaveraged negative drift over those
offsets is at least `5(3j-4)/128`, while the parent's entire future loss
budget is less than `45/16`. Thus no uniform multiplier can charge that
accumulated drift to all future parent losses. Even charging just the
initial jump to a fixed block of future steps fails; the failure extends
to the displayed horizons proportional to source bit length. These are
written consequences of the kernel endpoint comparisons, not divergent
orbits. The guaranteed persistence rectangles have finite total measure.

A precise remaining sufficient estimate compares each level's reversal
drift with the losses averaged over its whole source annulus. A universal
constant `C` would imply a Cesaro energy bound `1/2 + 121C/10` and feed the
existing conditional escape-exclusion route. Exact rational checks verify
`C=8` only for `k<=10,s<=96`; `C=6` fails at `k=5,s=46`. No uniform
constant is established. The new verification record preserves and
revalidates the earlier ordered-drift record. Collatz remains unresolved.

The [count-return control argument](docs/COUNT-RETURN-CONTROL.md) now
provides a different positive input. Its written probability proof bounds
the first positive count-return tail uniformly in endpoint separation,
then proves a contraction with a bounded additive term for the separation's
`1/16` power at returns. A finite-set return argument and explicit paths
to balanced fusion give a finite expected number of count-return cycles.
Consequently the full, unstopped odd-count gap has bounded mean over
every complete residue period, and balanced noncoalescence is
`O(H^(-1/5))`. No external coalescence theorem is imported.

Combining this with the existing actual-annulus energy cap yields
`E_s = O(s^(4/5)) = o(s)`, improving the growth order of the previous
linear bound. The explicit constant is extremely large; the old linear
bound remains useful numerically. Twelve new Lean roots check the exact
restart identity, deterministic return transitions, and integer constants.
The stopping-time, fractional-moment, finite-set, and real-energy arguments
remain written proofs, with exact finite distributions checked separately.
Sublinear energy growth still does not imply the bounded subsequence
required to exclude escape. The whole-annulus reversal charge and the
exclusion of additional cycles remain open.

The [actual-annulus height coupling](docs/ANNULUS-HEIGHT-COUPLING.md)
now transfers that count control to a real endpoint-height bound. For
even `m` in `[2^t,2^(t+1))`, let `X=U^t(m),Y=U^t(m+1)` and let `a,b`
be their odd counts. Twelve new kernel roots give integer forms of
`mean |X/3^a-Y/3^b| <= (2/3)^t` and `mean(b-a)=1`. A written logarithm
comparison then gives
`mean |log(Y/X)-(b-a)log(3)| <= (2/3)^t`, hence a bounded mean logarithmic
height separation using the earlier count-return constant. The integral
of disagreement over all logarithmic height thresholds is bounded too.

The signed logarithmic mean tends to `log(3)`, although coalescence makes
the difference vanish in probability. Thus these differences are not
uniformly integrable. A separate written telescoping argument bounds the
expected sum of `D_j^(1/16)` over all Haar count returns. Exact weight
transport after a return puts actual endpoints in a progression of spacing
`3^a`; recovering its binary branch probability from an interval average
requires controlling that progression. The new finite replay retains the
progression and verifies its factor exactly. No such averaging estimate,
uniform later-clock weight bound, or escape exclusion is claimed.
An exact progression example already requires a multiplier greater than
eleven: the first-return prefix `r=200,tau=10,a=4` samples endpoints
`98,97` inside an interval of 81 terms, and at continuation clock 128 its
normalized squared-difference ratio is `10453976883/926254009`.
This is a finite obstruction to small constants in that comparison,
not a disproof of every uniform constant or of the distinct parent-loss
averaging estimate.

The [sharper count-return clock argument](docs/COUNT-RETURN-CLOCK.md)
now improves that energy estimate to `E_s=O(sqrt(s))`. Instead of stopping
the embedded count-gap walk after a prescribed number of active steps,
it stops on reaching gap zero or a height boundary `K`. The exact
valuation formula for `3^d-1` and the finite walk's Green function bound
the expected physical clock by `9K-8`. The probability of reaching `K`
is `1/K`, giving the written uniform return tail `7/sqrt(H)`.
The previous return-cycle budget then gives balanced noncoalescence
`O(H^(-1/2))`, with the same decay order as the earlier lower bound.

Fifteen new Lean roots check the cofactors, valuation-sum arithmetic,
and finite Green equations; the stopping and energy deductions remain
written. Independent exact finite checks passed. The same argument
also bounds the expected sum of return-separation powers for every
exponent strictly between zero and `1/3`. An exact first-return family
with returned separation four has multiplier `(243/256)*(3/2)^m`, so
the raw aggregate endpoint coefficients have no uniform constant bound.
This does not rule out bounds for the actual weighted gradients.

The coalescence-only cap and geometric-tail method now has a matching
square-root growth order for its upper-bound certificate. This is not
a lower bound on actual energy. Bounded actual energy, the weighted
progression comparison, escape exclusion, and other-cycle exclusion
all remain open; the full Collatz objective remains active.

The [return-image bounds](docs/RETURN-IMAGE-BOUNDS.md) now give positive
sampling control despite those unbounded coefficients. If `K_beta` is
the ternary image density weighted by the returned separation's `beta`
power, the written joint-moment argument gives
`K_beta in L(log L)^alpha` whenever `beta>=0`, `alpha>0`, and
`3beta+2alpha<1`. It also gives a quantitative coarse-cylinder
approximation and a modulus of absolute continuity.

Twelve new kernel arithmetic roots check prefix weights, endpoint caps,
and integer residue counts. A tilted prefix inequality yields
`sum_(tau<=H) lambda <=2^H`. Consequently the truncated density's mean
over any integer interval of length `M` differs from its Haar mean by
at most `2^beta*(2*3^beta)^H/M`. The logarithmic moment transfers with
the corresponding extra `(H+1)^alpha` factor. For the unweighted density,
depth `H=floor((1-epsilon)log_2 M)` gives uniform integrability on these
finite intervals. Infinite integration and convexity are written steps;
the finite integer checks passed independently.
An explicit unweighted logarithmic quarter-moment is less than `80`
under Haar and less than `82` on any such integer interval whenever
`2^H(H+1)<=M`; these constants do not use the large return-cycle budget.

These bounds do not permit an infinite return cutoff at a fixed integer
interval, and they do not control the density's pairing with the actual
future weight differences. Thus the actual energy bound remains
`O(sqrt(s))`, and the full convergence objective is still unresolved.

The [stopped-correction argument](docs/RETURN-CORRECTION-MOMENTS.md)
now improves the return-separation moment range to every `0<beta<1/2`.
Each affine correction has conditional drift `1/4`. Stop at the first
count return or gap boundary `K`: the previous expected clock bound
`9K-8`, finite stopping, and Fatou give
`Pr(B_tau>L)<=7/(2 sqrt(L))`. Applying the same calculation to the
slope and both corrections yields
`Pr(D'>L)<=(D+6)/sqrt(L)`, with coefficient seven for adjacent starts.
Twelve new kernel arithmetic roots and independent exact stopped-law
checks support these written probability arguments.

The resulting quarter-power drift gives the smaller explicit cycle
budget `E N<=540*2^5180`, and the expected sum of `D_j^beta` over all
needed return cycles is finite for `0<beta<1/2`. The image-density
logarithmic-moment region improves to `beta+alpha<1/2`. Its Haar
truncation error is now at most
`7 H^(beta-1/2)/(1-2 beta)` for `0<=beta<1/2`, including that endpoint
decay rate. The finite-interval sampling formulas retain their necessary
depth/length errors. None of this proves a bounded actual-energy
subsequence or closes the escaping-orbit and other-cycle gaps.

The [all-return occupation argument](docs/RETURN-OCCUPATION-DENSITY.md)
now gives the written exponential cycle moment
`E[(1+2^(-5192))^N]<=2^5182`. This concerns the number of return
cycles; the physical fusion clock still has infinite mean. It permits
counting every nonfused return, including nested prefixes, and proves
that the resulting ternary density `K*_beta` lies in `L(log L)^alpha`
when `beta>=0`, `alpha>0`, and `beta+alpha<1/2`. Its Haar clock
truncation error is `O_beta((1+log H) H^(beta-1/2))`; its finite
integer-interval estimates retain explicit depth/length errors.

Fifteen new kernel arithmetic roots and exact independent finite checks
support these written arguments. The same module shows that the
persistent family always first returns at clock six, common count two,
and separation one, followed by a second excursion of unbounded
pointwise drift cost. Thus a return cost depending only on those data
cannot replace averaging over the returned endpoints. The comparison
with actual future weighted gradients and a bounded-energy subsequence
remains unproved.

The [gradient norm obstruction](docs/GRADIENT-ORLICZ-OBSTRUCTION.md)
now rules out one direct use of those logarithmic density bounds.
On actual returned intervals of length `M=9*2^(12m+6)`, a finite sum
`G_m` of squared future gradients is at least `25(6m+2)/4096` at one
point of the sampled progression. Therefore the interval and progression
averages of `exp((G_m/C)^p)` are unbounded for every fixed `C>0,p>1`.
The corresponding Luxemburg norms grow at least as `m^(1-1/p)`.

Eight new kernel arithmetic roots and exact finite replay support the
written exponential and convex-conjugate deductions. In particular,
summing time contributions and then applying a single uniform
complementary norm against `L(log L)^alpha`, `alpha<1`, cannot work.
The exceptional point's contribution to the ordinary mean still tends
to zero; no failure of a direct averaged density-gradient estimate or
of a bounded-energy subsequence follows.

The [binary image energy argument](docs/BINARY-IMAGE-ENERGY.md) now
provides stronger density integrability. At fixed clock and odd count,
the affine numerator identifies each source in a full binary period.
Within one ternary image fibre, its quotient by `3^a` is therefore
injective. Counting these distinct nonnegative quotients, together with
the exact identity `4 sum_(r<2^t) N_t(r)=t*4^t`, gives the written
bound `||rho_t||_2^2<=(t+1)(t+4)/2` for the full image density.

Every return layer is a subset of this law. Thus the all-return
truncation has `L2` norm at most `3H^2`. Interpolating dyadic increments
against the established `L1` truncation error
`O((1+log H)/sqrt(H))` proves `K*_0 in Lp` for `1<=p<10/9`.
Column Hölder then gives `K*_beta in Lp` for
`0<=beta<1/2`, `1<=p<10/(9+2beta)`. In particular, every finite
logarithmic moment order is now allowed for each such separation
weight. The truncated density's integer-interval `p`th mean is bounded
by `(1+3^H/M)` times the full Haar `p`th moment.

Eleven new kernel arithmetic roots and exact complete-period checks
support these written analytic deductions. No new external theorem is
used. A uniform complementary power norm of the actual gradients is
still unproved, and their prefix-dependent clocks and image scales
still have to be handled in the pairing. The actual energy estimate
remains `O(sqrt(s))`; escape, other cycles, and full Collatz remain open.

The [temporal budget argument](docs/ANNULUS-TIME-BUDGETS.md) now gives
a weaker sufficient escape criterion: at each fixed source level `k`,
the time average `S^(-1) sum_(s<S) N^rev_(s,k)` need only tend to
zero, with no uniformity across `k`. The ordered negative contribution
already tends to zero. Since every cell's weights and history indicator
have limits, this would force the limiting refinements to be
nondecreasing, with total limiting squared energy at most `1/2`.

For this criterion, an explicit inverse spine removes the external
predecessor-density dependency. Starting at one and repeatedly choosing
the earlier six-step inverse child gives `U^(6j)(v_j)=1` and
`3v_(j+1)=64v_j-d_j`, `4<=d_j<=32`. Kernel bounds place
`3^j v_j/64^j` between `29/61` and one; it decreases to a positive
limit. A written irrational-rotation argument makes its leading binary
digits dense, so every binary cone contains a known convergent member.
Under the proposed temporal condition, a positive limiting weight
would persist through both binary children and contradict this cone
intersection. This implication uses no PLD or mixing theorem. Its
universal temporal hypothesis remains unproved, and other cycles
remain a separate gap.

Twelve new kernel roots and exact finite checks passed. The census
includes every future offset for all parents `1<=n<32768`, using
certified known-cycle entry and exact two-phase geometric tails. It
checks temporal energy below four and reversed drift below `5/4` on
each of those fifteen annuli, as well as the weaker charge made only
after time summation. Actual returned progressions and containing
intervals have separate complete-time moment checks. None of these
finite-source results is extrapolated to all source levels.

The [cumulative affine budget](docs/RETURN-AFFINE-BUDGET.md) strengthens
the available return-density estimate to `K*_beta in Lp` for
`0<=beta<1/2`, `1<=p<6/(5+2beta)`. In particular the unweighted
range improves from `p<10/9` to `p<6/5`. Write the formal affine
coefficient as `C_t=(3^a_t+N_t)/2^t`. Its composition across a return
is `C_next=lambda*C_current+b`. The existing conditional slope and
correction estimates now give a summable budget for `C^eta` over all
nonfused returns, for every `eta<1/2`.

Fractional fibre counting bounds each clock/count density component by
this coefficient cost. A written binomial concentration bound removes
atypical counts; the remaining dyadic clock block has only
`O(H^(3/2)*sqrt(log H))` components. Combining their costs with the
occupation-clock tail proves the improved range. The proof includes
the overlap between components, rather than inferring an `Lp` bound
from summability of their separate `p`th powers.

Eight new kernel arithmetic roots and exact finite checks passed. The
fractional moments, concentration, and infinite-density theorem remain
written. For the unweighted density a complementary power strictly
above six could now suffice, in place of one strictly above ten. No
such uniform bound for the actual accumulated gradients is proved;
infinite-cutoff integer sampling also remains unresolved. The temporal
criterion, escape exclusion, and other-cycle exclusion are still open.

The [local obstruction-repository review](docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md)
examines Lucas Valbuena's clone at commit `a7275d5a7381`. It finds a direct
written connection: our full binary image density `b_t` is `L^t 1` for
its binary transfer operator. Its external positive stationary envelope
therefore gives `b_t<=2^(-t)+(3/c)(1-2^(-t))E`, hence uniform full-image
`Lp` norms for every `1<=p<2` and a bound at each fixed positive integer.
The majorant depends on the integer trace. Summing selected return layers
with the existing clock tail recovers `p<6/5`; it does not improve the
local range or control actual gradients and infinite-cutoff sampling.

The clone also isolates a finite masked cylinder energy whose sublinearity
is equivalent to universal eventual periodicity, and an occupation upper
bound that would exclude escape. Their remaining small-ancestor and upper
estimates are unproved, and eventual periodicity still allows other cycles.
Its Fourier selection theorem conditions on total exponent, not arbitrary
paired return histories. This review authenticated 7,493 distributed files
and checked the binary transfer identity on all ternary residues through
depth ten. It did not replay the external Lean bundles; these analytic
inputs remain external dependencies, not additional local kernel results.

The subsequent [active-gap potential](docs/ACTIVE-GAP-POTENTIAL.md) gives
an independent written improvement. At absolute count gap `d`, use
`F(B,d)=q^d B^eta+h_q(d)`, where `r_eta<q<1` and
`h_q(d)=2 sum_(j>=1) min(d,j)q^(j-1)(j+3)` is bounded. Its discrete
curvature pays for the expected affine correction during the next active
block. Nonnegative stopping at active epochs proves returned correction
moments for every `eta<1`, extending the previous `eta<1/2` range.

Killing at balanced fusion then gives summable `C^eta` and `D^eta` over
all nonfused returns. The fractional-fibre and concentration argument
therefore improves to `K*_beta in Lp` for `0<=beta<1` and
`1<=p<5/(4+beta)`, in particular `p<5/4` unweighted. Weighted clock
truncation is `O_beta(H^(-(1-beta)/2)(1+log H)^(1+2beta))`.
Nine kernel arithmetic roots and exact finite stopping checks support
this result; the probability and infinite analysis remain written.
No new external theorem is used. Complementary actual-gradient powers
above five, infinite-cutoff integer sampling, and the global Collatz
conclusion remain unproved.

The [integer return Cesaro argument](docs/INTEGER-RETURN-CESARO.md) now
uses two analytic results from the local clone: periodic weighted
first-hit source means and the first-hit shortcut clock on odd basin
sources. A dyadic valuation split extends the clock to all sources;
partial summation and the finite source cutoff then give marked
physical-time first-hit means. Repeated visits to periodic targets add
the usual finite geometric factor. Thus every fixed periodic source
mark `p` gives `H^-1 sum_(t<=H) B_t^p(n) -> g(n) mean(p)` at each
fixed positive target `n`.

Taking `p` to be nonfusion by a fixed clock `L`, then sending `H` and
afterward `L` to infinity, proves `K*_(0,H)(n)/H -> 0` for every fixed
positive integer. Nine new local kernel roots and exact finite checks
verify the integer correspondence and mask inputs. The analytic limits
are written deductions from external results, without a fresh external
Lean replay. This establishes sublinear truncated occupation at fixed
targets, not finite total occupation, a growing-interval estimate, the
actual-gradient criterion, or the Collatz conjecture.

The [harmonic return trace proof](docs/HARMONIC-RETURN-TRACE.md) now
strengthens that conclusion independently of the clone's analytic
theorems. Bounded-clock predecessors of any target have a uniformly
bounded ratio of largest to smallest source. On a binary source range,
use the earlier of its range index and the nonfusion clock: its
reciprocal-weighted mask mass is at most that earlier mask's full-period
probability. This includes the small sources, where using only the
later mask's mean would fail.

The written square-root fusion tail then gives, uniformly in every
positive target and H>=1,
`K*_(0,H)(n)<=Z_H(n)<=350 C_star n G_n sqrt(H)`, where `Z_H` counts
all nonfused visits. The cycle factor is one for nonperiodic targets
and at most `3n+1` always, by new kernel arithmetic. Ten kernel roots
and exact finite rational checks passed. This provides a quantitative
fixed-target limit and normalized moving-target control without an
external density or clock theorem. Time-discounted return occupation
is finite at each integer for every discount power greater than one half.
The bound still allows a positive single
column along a divergent moving target; the actual-gradient criterion
and full Collatz remain unproved.

The [return-slope tilt argument](docs/RETURN-SLOPE-TILT.md) now identifies
the critical first moment under the coherent binary residue law.
Weighting by one endpoint's affine slope changes its next odd probability
to `3/4`. Tilted holding times remain finite, so the embedded biased
count-gap walk computes the exact stopped slope mass. At fresh odd
separation, the common returned slope has mean exactly `1/2`, conditional
on either initial parity. At even separation the return takes one step
and its unconditioned mean slope is one.

For odd separation, the endpoint initially odd has returned correction
of mean at most `5/4`; the initially even endpoint has infinite mean
correction. The returned separation also has infinite mean. The latter
comes from the exact Green occupation of every positive gap level,
not an extrapolation of finite experiments. Already the first nonfused
return from an even adjacent source forces `K*_beta` to fail Haar `L1`
for every `beta>=1`. Thus the allowed separation range `beta<1` is sharp;
this does not determine the optimal separate density exponent `p`.

Below one, fractional gap roots improve the fresh correction bound to
`E b_tau^eta<=72/(1-eta)` for `1/2<=eta<1`. Occupation coefficient and
separation tails improve to `O((log u)^2/u)`, and weighted clock truncation
to `O_beta(H^(-(1-beta)/2)(1+log H)^(1+beta))`. Nine kernel arithmetic
roots, 419,328 direct fresh-return paths, and exact tilted holding and
fractional-power checks passed. The probability and infinite analysis
remain written and use no external analytic theorem. These results
do not establish actual-gradient control, exclude escape or additional
cycles, or settle Collatz.

The [slope occupation argument](docs/RETURN-SLOPE-OCCUPATION.md) now
controls cumulative slopes over all count returns, including every
one-step return and terminal fusion. For initially adjacent inputs,
`E sum_j Lambda_j<=44` and `E sum_j Lambda_j h_j<=70`, where `h_j` is
the length since the preceding return. These are weighted budgets;
they do not bound the unweighted physical fusion clock.

Under the slope tilt, an odd-separation excursion returns with
probability one half. Conditional on returning, its mean clock is at
most 27. Grouping the consecutive returns at even separation and using
`log_2(D+1)` gives a contracting killed drift. This avoids the large
unweighted cycle-count constant. For the even-source image columns it
proves `sum_i ||p_i F_i||_2^2<=44` and the same diagonal sum weighted
by excursion length is at most 70. It does not bound the squared norm
of their sum: actual overlapping columns have positive cross terms.

Thirteen kernel arithmetic roots and exact finite checks passed,
including all returns on 69,888 finite paths and a direct computation
of truncated image-density norms with their cross terms. The infinite
probability and logarithmic arguments remain written. The needed
overlap estimate, actual forward-loss pairing, temporal criterion Q,
and both parts of Collatz remain unresolved.

The [comparable-source overlap argument](docs/RETURN-ANCESTRAL-OVERLAP.md)
now bounds all cross terms whose binary source prefixes are nested.
Under the slope tilt, a fresh odd-separation clock conditioned on returning
has second moment at most 6369. A squared logarithmic drift then gives
`E sum_j Lambda_j log_2(D_j+1)<=12383` for adjacent inputs, including
all one-step returns; fusion contributes zero logarithmic cost.

Under the original binary law, the mean remaining fusion count from any
fresh separation D is at most `C_star+100 log_2(D+1)+2`, where
`C_star=540*2^5180`. For a nested pair of source prefixes, bound their
image intersection by the shallower slope and apply this restart estimate.
The total diagonal plus nested-source cross energy is at most
`88 C_star+2476820`. Thus the full return density belongs to Haar `L2`
if and only if its disjoint-source cross sum is finite. Finiteness or
divergence of that remaining sum is unproved.

Twelve kernel arithmetic roots, nine fresh sequential builds and exact
finite checks passed. The energy decomposition was checked independently
by binary source paths and prefix lookup through clock sixteen, with
full pair enumeration through clock twelve. Probability, logarithmic
moments and infinite energy arguments remain written. No external
analytic theorem is used. This does not establish an actual-gradient
bound, criterion Q, escape exclusion or exclusion of additional cycles.

The [lower-endpoint energy argument](docs/LOWER-RETURN-ENERGY.md)
now controls some disjoint-source collisions after changing the endpoint
label and grouping returns. Although the initially even correction has
infinite mean, clipping it at the returned slope times the initial
separation gives mean at most `12 log_2(D+1)`. The proof uses a
fractional moment of the reciprocal-slope perpetuity under the tilt.

The smaller formal endpoint consequently has finite total mean
coefficient over nonfused ends of odd-separation excursions, bounded by
`4100+36000 C_star`. Selecting the smaller actual endpoint of an even
source pair preserves distinct source inputs in the full binary period.
Quotient injection then bounds the sum of the ENTIRE squared image norms
at each fixed clock and common odd count by `8200+72000 C_star`.
This includes cross terms between disjoint sources within each component.

Eleven kernel arithmetic roots, thirteen fresh builds and exact finite
checks passed; the probability and infinite energy arguments remain
written. The squared pairwise gradient is invariant under the endpoint
relabeling, but the one-endpoint density changes. Products between
different clock/count components and the omitted one-step returns remain
uncontrolled in this bound. No full `L2` estimate, actual-gradient
criterion Q, or exclusion of escape or additional cycles follows.

The [all-return lower-endpoint argument](docs/ALL-RETURN-LOWER-ENERGY.md)
now includes the omitted one-step returns. At every positive count-gap
prefix the initially odd endpoint's new correction has mean at most two.
Its correction contributions weighted by their remaining physical age
have total mean at most `315/4`. Splitting at a fixed clock and applying
the entropy inequality proves the written bound
`E[b_F log_2,+ b_F]<=480`, although the initially even correction still
has infinite mean.

This controls the mixed group-start moment `P log_2(D+1)`. The exact
common-parity block cost is `v_2(D) P+v_2(D)(v_2(D)+1)/8`; summing it
gives a finite total lower coefficient over ALL nonfused count returns,
at most `A_star=2100000+281000000 C_star`. Consequently the sum of
complete clock/count component squared norms is at most `2 A_star`.
The preceding nested-source estimate also applies after relabeling.
The remaining part of this lower-image `L2` decomposition is precisely
the disjoint-source cross sum between different components; it remains
uncontrolled. No full density norm or actual-gradient bound follows.

Thirteen arithmetic roots passed fresh kernel builds. Independent exact
checks retain unfinished paths, test actual positive-gap restarts and
suffix correction ages, and split all-return lower-image energies
through clock sixteen. Entropy, stopping, mixed moments and infinite
Haar sums remain written. Criterion Q, escape and other positive cycles
remain unresolved; no external analytic theorem was used in this step.

The [joint lower-return clock argument](docs/LOWER-RETURN-CLOCK-MOMENTS.md)
now controls full density norms below power `4/3`, including the
cross-component terms. It first proves summability of the group-start
minimum multiplied by every power below `1/2` of the TOTAL elapsed
clock. Restoring common-parity returns with Holder gives
`E sum_(j<N) P_j^theta (1+S_j)^q < infinity` for `theta<1`, `q<1/2`.
The excluded endpoint `theta=1` with positive `q` is not asserted over
all returns.

The fibre estimate and typical-count concentration consequently give
`K_low,beta in Lp` for `0<=beta<1`, `1<=p<4/(3+beta)`. At `beta=0`
the clock-truncation error in `Lp` is `O(H^-delta)` for every
`delta<(4-3p)/(2p)`, `1<p<4/3`. These are full Haar norms of the
LOWER-endpoint density; they do not upgrade the original fixed-endpoint
density or establish its integer trace. They reduce a potential
complementary gradient exponent to any power above four, but that
actual-gradient estimate and its required integer sampling remain open.

Seven new kernel arithmetic roots and exact finite checks passed,
including complete finite power norms at `p=13/10` and the clocked
group drift. The infinite probability and norm proofs remain written.
The boundary exponent, full `L2`, criterion Q, escape and other-cycle
exclusion remain unproved.

The [known-basin nonfusion trace argument](docs/KNOWN-BASIN-NONFUSION-TRACE.md)
rules out finiteness of the larger all-clock integer majorant at targets
one and two. The dyadic defect argument now restricts defects to parents
already in the basin of one. After the last such marked edge, a later
known-basin visit would initiate an infinite balanced refinement chain,
an event of measure zero. External positive lower density at one therefore
forces these known-basin defective parents to have divergent harmonic mass.

The local simple-path packing bound gives a uniform positive first-hit
weight. The exact known-cycle Green factor is four, so the selected even
sources contribute `2 sum w_1(n)/n` at one and twice that at two. Both
series diverge, while the earlier upper bound remains `O(sqrt H)`.
This closes the finiteness question for the LARGER nonfusion majorant
at these targets; it does not settle either selected equal-count return
trace or a power bound for the actual gradients.

Eight new kernel roots and exact finite checks passed, including 65,535
paired classifications and inverse traces through clock 32. The infinite
measure, packing and divergence proof is written and uses the previously
replayed external PLD theorem. All 389 retained external objects and logs
were reauthenticated; their source hashes match the retained archive
inventory. The temporary external source files are now absent, so no
fresh external source audit or rebuild is claimed. Collatz remains open.

The [arrival-clock gradient argument](docs/CONDITIONAL-GRADIENT-POWER-OBSTRUCTION.md)
now gives a conditional obstruction to broad uniform gradient powers.
**Assume every positive integer reaches one.** On the kth source band,
the remaining first-arrival clock has mean at least `k/2`. Even binary
children preserve this remaining clock, and a fused odd edge cannot
change it. The fraction of edges still able to change it is `O(k^-1/2)`.
Telescoping and Holder force the sums of clock-increment pth moments
through level K to grow at least as `K^((p+1)/2)` for every `p>1`.

The uniform first-hit weight floor from local packing converts a long
arrival-clock difference into a long window of separated actual weight
profiles. Hence the complete accumulated squared gradient `G_k` satisfies
the same lower growth for `sum_(k<K) mean G_k^p`, conditional on universal
convergence. A uniform full-interval power bound above one is therefore
incompatible with that hypothesis. No counterexample or unconditional
infinite moment divergence is obtained.

Twelve new kernel roots and exact finite checks passed. The infinite
argument remains written and needs no external density theorem. The
result concerns complete source intervals; it does not disprove a bound
on a particular returned progression, the actual density-weighted
pairing, reversed negative drift, or uniform first moments. Those more
specific estimates, bounded fixed-offset energy, Q, and Collatz remain
open.

The [signed arrival windows](docs/SIGNED-ARRIVAL-WINDOWS.md) sharpen
this distinction. Under the same universal-convergence hypothesis,
the upward accumulated squared gradient alone has the preceding
`K^((p+1)/2)` lower power growth. The signed clock identity does not
force growth in the opposite direction. If the parent arrives later,
however, the long window after the child's arrival forces the current
odd-count order to reverse and gives a lower bound on reversed drift.

For a convergent pair, its reversed cost is comparable, up to fixed
constants and a nonfusion allowance, to the negative arrival advance
plus the cost before either endpoint arrives. That latter term cannot
be omitted from a pure clock charge: `823` and `2471` both first reach
one at shortcut clock 86, yet their normalized reversed cost is exactly
`6289513358589/491370708992000>0`. This does not rule out a bound with
an additive constant or an averaged bound.

Eleven supporting kernel roots and exact full-future checks of all
32,767 parents in levels 0 through 14 passed. The infinite analytic
argument remains written, and the finite first-hit floor of `3/4`
is not promoted to a universal floor. Neither the negative clock
advances nor the pre-arrival costs have a proved uniform mean bound.
Reversed drift, Q, escape and additional cycles remain unresolved.

The [pre-arrival deficit transfer](docs/PREARRIVAL-DEFICIT-TRANSFER.md)
now reduces a uniform pointwise pre-arrival bound to a single-trajectory
quantity. For a known convergent start, define
`D(v)=sum_(h<tau(v))(1-W_h(v))`. Doubling preserves `D`, and an odd
step gives `(3v+1)D(v)=3vD(Uv)+tau(Uv)`. The pre-arrival supremum over
pairs whose odd child converges is finite exactly when `D` is uniformly
bounded on the convergent starts coprime to three. This would also give
a uniform linear arrival-clock bound on that basin; no such bound is
proved here.

The affine family `n_j=8(10*64^j-1)/9` has pre-arrival cost tending to
`243/1600`, while its parent losses during that entire interval tend
to zero. Thus no universal multiplier can charge this cost to those
contemporaneous parent losses. Separately, a 404-bit source from the
same construction with target `597484` exceeds even its complete future
parent-loss budget by more than `1/200` with multiplier one. Both starts
in that finite example are certified to reach one.

Thirteen kernel inputs and exact finite replay passed. The infinite
transfer and real limits remain written, and neither family is an
infinite convergence certificate for all its parents. Extending the
supremum to all finite prefixes before either arrival gives a sufficient
condition for full Collatz, equivalent to universal convergence together
with bounded `D` on the unit basin. That stronger supremum is unbounded
if a nonconvergent start exists, and its finiteness remains unproved.
The known-basin and unrestricted suprema are different conditions.
Averaged pre-arrival bounds and the remaining reversed drift stay open.

The [deficit limiting law](docs/DEFICIT-LIMIT-LAW.md) supplies a weaker
positive result for actual source populations. Define `D_m(n)` by stopping
the deficit at the first attainment of the orbit's global minimum. This
time is finite by well-ordering, without assuming that the minimum is one.
Conditional on the local written first-passage stabilization and packing
arguments, the global minimum, `D_m`, and the terminal weight have a joint
limiting distribution under uniform integer sampling. In particular,
`D_m` is tight. On the basin of one it is the preceding lifetime deficit.

The proof couples sources at a common first odd landing. The exact
concatenation identity bounds their deficit difference by their remaining
minimum clocks times the small prefix weight loss. A finite chain down
to a fixed population controls those clocks; the fixed population's
unknown but finite clock is absorbed only after the starting scale tends
to infinity. No effective bound for that clock is assumed. The preceding
transfer then makes known-child pre-arrival costs uniformly tight on
actual binary source bands. Tightness does not supply an integrable tail
or a uniform first moment. Ten finite rational kernel roots and exact
coupling replay passed; the limiting law and its analytic inputs remain
written arguments. Reversed drift and full Collatz remain unresolved.

The [remaining-clock moment](docs/DEFICIT-CLOCK-MOMENT.md) identifies a
specific unbounded observable in the existing weight-loss probability
measure. Each loss at shortcut clock `j` contributes
`(tau(n)-1-j)` times that loss to `D(n)`. Equivalently, on the basin
of one it contributes the remaining arrival clock after its odd target.
The written total-variation limit controls bounded clock cutoffs, but
does not establish the needed uniform tail estimate. Vanishing uniform
clock-moment tails would give convergence of the source mean and a
bound `46A+1` for the known-child pre-arrival mean when the prefix
deficit means are bounded by `A`.

Seven finite rational kernel roots and exact replay of 8,191 convergent
starts passed. With the additional external reciprocal weighted-density
floor, a bounded mean would force summability of quadratic-normalized
arrival clocks and `tau(v)=o(v^2)` on the known basin. That is a
conditional consequence, not a proved clock bound. Mean deficit control
is sufficient for this pre-arrival route; it is not shown necessary for
the original averaged reversed-drift question.

The [whole tail profile](docs/DEFICIT-TAIL-PROFILE.md) now closes the
identification left open between the two preceding results. Let
`Q_L(n)=sum_(h<(T(n)-L)_+)(1-W_h(n))`, with `T` the first attainment
of the global minimum. The common-landing estimate controls every
cutoff simultaneously, so the finite coupling chains give a written
limiting law in the sequence space `c_0`, with its supremum norm.
This yields uniform decay of tail profiles in probability over source
populations. Norm bounds alone would not give compactness in this space.

On the basin of one, `Q_L` is exactly the excess-clock moment
`integral (G-L)_+ dmu_n`; set this restricted profile to zero off that
basin. Its bounded differences `D_B-Q_L` identify the first moment of
the limiting deficit law with the weighted clock series, as an extended
value that may be infinite. This does not exchange unbounded source
moments with their limit. Source-deficit uniform integrability, uniform
decay of mean clock tails, and convergence of source means to that
finite common moment are equivalent, and all remain unproved.

Under these conditions the known-child pre-arrival mean would tend to
zero: its support has vanishing nonfusion frequency, and the clock
tail controls what remains after a fixed cutoff. Eight finite kernel
roots, all tail cutoffs on 4,095 independently checked convergent starts,
and 24,570 whole-profile common-landing comparisons passed. The
sequence-space and density conclusions retain their written analytic
dependencies. No external reciprocal density floor is needed here;
negative arrival advances, post-arrival drift and full Collatz remain open.

The [censored-deficit clock](docs/CENSORED-DEFICIT-CLOCK.md) returns to
all positive sources without requiring the preceding unbounded mean.
In **ordinary** time, let `A_T(n)` accumulate `1-W_t(n)` only until
the first arrival at one or the finite cutoff `T`, whichever comes first.
The existing written clock and weight phase laws imply
`mean A_floor(c log X)/log X -> b(c-kappa)_+`, locally uniformly in
`c`, where `kappa=3/log(4/3)` and `b=1-r_B-d` is lost weight outside
the basin of one. Bounded integration justifies this limit without
assuming lifetime-deficit uniform integrability or a finite limiting mean.

This mass includes both escaping and additional cyclic components.
Tightness of the minimum law gives `b=0` exactly when the known basin
has density one; the separately external positive predecessor-density
theorem then makes this equivalent to full Collatz. An integer version
of the missing estimate is
`sum_(n<=2^k) A_(8k)(n)=o(k*2^k)`. Every finite term is computable
from bounded prefixes, but the required zero limit remains unproved.
Continuing to accumulate after arrival would give the different slope
`1-d`; restricting the average to known convergent starts would always
give zero. Neither modification tests the full conjecture.

Ten finite kernel roots and exact ordinary-clock replay through 16,384
passed. At the finite cutoff 112, 5,541 sampled starts are still alive;
their later first arrivals are independently checked. These survivors
are not counterexamples. No effective asymptotic error, direct sparse-pair
mean bound, escape exclusion or additional-cycle exclusion is established.

The [censored progression transport](docs/CENSORED-PROGRESSION-TRANSPORT.md)
now gives an exact finite recurrence for these all-source deficits.
For `q=3n+2`,
`A_(t+2)(2n+1)=A_t(q)+(1+min(t,tau_1(q))-A_t(q))/(2q)`.
The even identity and parity splitting yield a population recurrence
with two separate terms: a positive affine correction bounded by
`(t+1)H_X/6`, and the progression sampling error
`X delta`, where `delta=mean_(n<=X) A_t(3n+2)-mean_(n<=3X+2) A_t(n)`.
Eight kernel roots prove the finite actual-map transport and bounds.

At `X=2^20`, `t=160`, a checked-overflow native interval census certifies
`delta>9t/X` and `X delta>8` times the explicit affine correction.
Three further kernel roots check the closed comparisons of its recorded
interval endpoints; the census itself is not kernel certified.
An independent Python census through 393,218 sources at clock 136
reconstructs exact affine weights and agrees with the native bounds.
Fraction replay also checks 132,096 cases of each individual transport
identity and 42 population identities. The proposed inequalities with
those constants fail; larger constants and asymptotic estimates remain
open. No all-source zero limit or complete Collatz proof follows.

The [clocked progression-mixing argument](docs/CLOCKED-PROGRESSION-MIXING.md)
now supplies a written asymptotic estimate for that sampling error:
for every fixed `R>0`, `|delta_t(X)|<=C_R t/(log X)^R`, uniformly over
finite `t`, once `X` exceeds a threshold depending on `R`. The constants
and thresholds are not explicit. In particular the absolute discrepancy
at `X=2^k,t=8k` tends to zero faster than any fixed inverse power of `k`.
This is compatible with the earlier counterexamples to specific `t/X`
bounds, which are much stronger estimates in the source variable.

The proof encodes a source class modulo three as one extra ternary
digit of the affine offset, fixes one endpoint valuation in the joint
mixing argument, and retains both the first odd landing and its ordinary
clock. At matched clocks, the same tail controls every future cutoff.
The same-scale comparison avoids the renewal-phase step used for
different source scales. These analytic steps are a local WRITTEN
extension using Tao's published inputs, not a kernel theorem or a new
claim attributed to his paper. Ten finite kernel roots, exact modular
and convolution checks, and 12,797 matched-clock cutoff checks passed.

This quantitative estimate still leaves the all-source zero limit open.
Above the critical clock, the bulk profile `b(t-kappa log X)` satisfies
the leading population balance for every `b`, because
`kappa log(4/3)=3`. That algebra does not determine `b=0`; controlling
the full iteration and its boundary data is necessary. The later
critical-window argument below carries this out at a moving cutoff,
while leaving the amplitude unknown. No escape or additional-cycle
exclusion follows.

The [minimum logarithmic-moment argument](docs/MINIMUM-LOG-MOMENTS.md)
now iterates the progression estimate for the global-minimum label.
For each fixed `r>0`, it gives the WRITTEN bound
`sup_N Pr_(n<=N)(m(n)>H)<=C_r/(log H)^r`, with constants and thresholds
depending on `r`. The prior coupling preserves the whole minimum on a
good event, so its progression error is uniform over the threshold `H`.

The actual odd relation retains the factor `1_(2n+1>H)`; sources already
below the floor are killed. The resulting source-cutoff averaging has
branches `a=floor(N/2)` and `b=3floor((N-1)/2)+2`, with `4ab<3N^2`.
This gives negative logarithmic drift for an auxiliary fair chain.
Its stopped states remain at least `H/2`, and a convex logarithmic
potential sums the progression errors to obtain the stated bound.
This chain describes source averaging, not individual Collatz orbits.

Every fixed power of `log m` is consequently uniformly integrable;
with the earlier written minimum law, its source moments converge.
Sixteen finite kernel roots, 2,377,728 checks of each shifted survival
identity, 1,800 population comparisons, and exact rational auxiliary
chains passed. The analytic mixing and infinite potential argument
remain written. There is no effective bound at a specific small floor,
no lifetime-deficit or arrival-clock moment bound, and no proof that
the minimum is one. The all-source zero limit and Collatz remain open.

The [marked preimage audit](docs/MARKED-PREIMAGE-AUDIT.md) now checks the
finite bridge behind that analytic premise. Eleven kernel roots prove
that a positive valuation word with an odd affine endpoint is an actual
odd Collatz chain, uniquely determined by its source and length, and
that its ordinary clock is the word length plus its valuation sum.
First-passage splicing requires excluding an earlier crossing. The
kernel witness `19->29->11->17->13`, at floor 16, shows why that
condition cannot be omitted. The existing intermediate-height window
provides it for sufficiently large scales.

Unique inversion also bounds interval-replacement errors by actual
boundary sources rather than by the number of words. Forward and
inverse complete marked count tables agree in 52 finite comparisons;
52 further comparisons check exact fixed-total residue reassembly,
including a rational endpoint that changes source membership.
This audit supports the retained-clock step and does not refute the
existing argument. Fourier decay, the mixing extension and its
asymptotic error estimates remain written, without effective constants
or independent peer review. Collatz remains unresolved.

The [critical-clock window argument](docs/CRITICAL-CLOCK-WINDOW.md)
now retains the clock shifts throughout the cutoff iteration. Under
the earlier written progression-mixing, minimum-clock, tightness and
lost-weight inputs, put `kappa=3/log(4/3)` and
`sigma^2=2(log 6)^2/[log(4/3)]^3`. At the ordinary clock
`T=floor(kappa log N+u sqrt(log N))`, the written limits are

* `mean_(n<=N) z_T(n) -> b Phi(u/sigma)`;
* `mean_(n<=N) A_T(n)/sqrt(log N) -> b[u Phi(u/sigma)+sigma phi(u/sigma)]`.

Here `Phi,phi` are the standard normal distribution function and density,
and `b` is the same unknown nonconvergent lost-weight mass. In particular
the critical instantaneous limit is `b/2`, previously left undecided,
and the critical cumulative scale is `sqrt(log N)` with coefficient
`b sigma/sqrt(2pi)`. The earlier normalization by `log N` gives zero at
criticality for every `b`; it cannot detect that mass.

The auxiliary chain stops at the moving cutoff
`floor(exp((log N)^(1/4)))`. A stopped-sign isometry gives its Gaussian
clock fluctuations, while two-sided occupation bounds make the full
recurrence error negligible on the square-root scale. The terminal
population means settle uniformly to `b` when their remaining time is
super-logarithmic in their cutoff. This step uses minimum tightness and
the minimum clock, with no exit-state/clock independence or lifetime-
deficit moment assumption. The chain still represents source averaging,
not a random model of an individual Collatz trajectory.

Fifteen new kernel roots and independent exact checks of 1,024 ordinary
prefixes, 644 population identities, 360 clocked unroll/cost comparisons,
and 16 bounded stopping isometries passed. The analytic Gaussian limit
and its mixing premise remain written. With the previously stated
external predecessor positivity, either `mean z_floor(kappa log N)->0`
or `sum A_floor(kappa log N)=o(N sqrt(log N))` is another equivalent
criterion for full Collatz. Neither zero limit is proved; no escape or
additional-cycle exclusion follows.

The [minimum-tail rigidity argument](docs/MINIMUM-TAIL-RIGIDITY.md)
now identifies a sharp limitation of the moment route. For the actual
global minimum `m`, idempotence `m(m(n))=m(n)` implies that
`sup_N mean_(n<=N) m(n)1_(m(n)>H)` is either zero or at least one.
Indeed, any minimum `a>H` contributes `a` at the source cutoff `N=a`.
A uniform linear tail budget below one at a verified floor would prove
full Collatz, with no analytic mixing or external density premise.
Finite-prefix minima give a separately kernel-checked sufficient version;
the required budget over every source cutoff remains unproved.

Uniform integrability of the minimum itself would therefore imply a
finite global bound on minima, hence a finite collection of eventual
cycles. It would not select the cycle through one without checking the
resulting floor. Bounded first moments or a finite moment of a limiting
law are weaker and cannot replace this condition.

The earlier explicitly altered escaping map shows how far sublinear
moment control can fall short. Its finite-population minimum atoms are
at most three times their limiting masses `1/(2^(k+2))`, at minima
`2^(k+2)-1`. Consequently every power below one and even
`m/[log_2(m+1)]^q` for `q>1` has uniformly vanishing tails, although
half the map's starts escape and its predecessor densities have a
reciprocal lower bound. Its unweighted mean minimum through `2^L` is
exactly `L-1+2^(1-L)`. This is a comparison map, not a Collatz
counterexample or a disproof of the desired Collatz estimate.

Nineteen finite kernel roots, exhaustive checks of 256 four-state maps,
8,192 actual Collatz prefixes, and 32,768 comparison-map classifications
passed. Infinite moment and finite-attractor deductions remain written.
The new result narrows which stronger estimate could be sufficient;
it does not establish zero nonconvergent mass or resolve Collatz.

The [minimum-cap transport audit](docs/MINIMUM-CAP-TRANSPORT.md)
retains the odd source's truncation exactly. For finite prefix minima,
`m_(t+1)(2n)=m_t(n)` and
`m_(t+2)(2n+1)=min(2n+1,m_t(3n+2))`. With
`g_H(y)=y 1_(y>H)`, the resulting nonnegative cap loss decreases as
the clock advances. Once zero, it stays zero at every later clock.
Both population parities and this all-future implication are kernel checked.

The cap alone cannot pay the positive progression sampling error or
the error in the fair population recurrence at all finite clocks.
A closed actual-Collatz witness has floor1, tail clock4, cutoff3,
sampling error1 and fair residual1/6, despite zero current and future
cap losses. The kernel verifies the integer computations and arbitrary
finite future cap sums. A larger exact Python witness at floor64,
cutoff65536 and parent clock256 has the same obstruction; all late
minima through source98306 are independently recomputed. Its tail
sum33999 also exceeds the sufficient dyadic half budget32768, rejecting
that particular floor and prescribed clock, not the general criterion.

Twenty-two new kernel roots, 25,800 small and 780 larger exact population
identities, and 294,918 independent late-minimum comparisons passed.
Weighted layer-cake summation of bounded threshold errors loses a factor
of the cutoff; the existing logarithmic comparison alone does not provide
the needed linear estimate. Past-cap accounting, signed cancellation,
eventual bounds and estimates for actual infinite minima remain possible.
The uniform linear-tail budget and full Collatz remain unresolved.

The [linear-boundary analysis](docs/MINIMUM-LINEAR-BOUNDARY.md) now
identifies the cancellation required by a finite-clock minimum argument.
For the auxiliary fair cutoff chain, a three-step binary-length drop gives
a kernel-checked occupation bound `E sigma <=24 bits(N)`. Nevertheless
the expected terminal cutoff is at least `N-12 bits(N)`. For actual
prefix-minimum tail means, the terminal contribution is at least
`3N/8-(9/2)bits(N)-H` at every clock.

At floor4 and cutoff256, this lower bound is51.5. Literal ordinary-step
certificates prove all 256 sources reach the floor within125 steps, so
the population tail is zero at every clock>=128. Exact unrolling therefore
forces signed residual occupation <=-51.5 at every such clock. These
statements, including all later clocks, are kernel checked. Vanishing
probability of clock exhaustion does not justify discarding its linear
terminal contribution.

A further written calculation determines the universal leading term:
the boundary differs from `[3/7+(-3/4)^T/14]N` by at most
`H+1+6 bits(N)`. Elementary finite-parity counting, with rational word
weights17/24 and49/40 and mean contraction29/30, proves
`F_(T(N))(N)=o(N)` whenever `T(N)->infinity`. Hence at any fixed
floor>=3 the signed residual occupation divided by N tends to -3/7.
This leading cancellation is not the missing subunit tail budget.

The same elementary argument gives sublinearity of the global-minimum
mean. Its clockless cutoff boundary therefore vanishes without using
the earlier analytic mixing premise. A quantitative signed residual
bound strong enough to force every minimum below a verified floor is
still missing. Thirty new kernel roots and independent finite replays
passed; the leading law and limiting arguments remain written. Collatz
is unresolved.

The [clockless Green-kernel analysis](docs/MINIMUM-GREEN-KERNEL.md) now
closes the infinite-sum integrability gap. A rational dyadic weight
`V(n)=(29/30)^k(2^k+14n)/15`, with `k=floor(log2 n)`, contracts under
the fair cutoff average by `rho=1704/1711<1`. Elementary parity counting
gives the written bound `0<=G_H(n)<=3V(n)` for the actual global-minimum
tail mean, independently of analytic mixing. Thirty-four new kernel
roots prove the contraction and finite occupation bounds under this
explicit majorant. The written infinite assembly then gives
`G_H(N)=E sum_(j<tau) R_H(N_j)` with an integrable absolute sum and tail
at most `(5133/7)rho^J V(N)` after depth J. The signed truncation error
is nonnegative and at most `3rho^J V(N)`.

A hypothetical least counterexample A has exactly `G_(A-1)(A)=1`,
also kernel checked. Hence its positive residual, divided by V, must
have supremum at least `7/(1711V(A))`. No independent residual bound
contradicting this requirement is proved. The quantitative expansion
still grows with N and does not imply the uniform subunit tail budget.
All 34 roots and independent rational replays passed; Collatz remains
unresolved.

The [adaptive-clock barrier](docs/MINIMUM-CLOCK-BARRIER.md) rules out
obtaining the missing budget by adding a fixed number L of ordinary
steps to the elementary clock `2 floor(log2 N)`. For every fixed floor
H and shift L, the resulting actual prefix-minimum tail mean is
unbounded. At `N=2^(5j+2L)` it is at least `2^(j-1)` once
`H<2^(4j+2L)-1`. A whole residue class supplies the bound: whenever
`2^T<=6^K`, every source `2^K q-1` retains its source as its minimum
through ordinary clock T. These are kernel theorems over all indices,
not extrapolations from finite samples.

Any strict dyadic tail budget must therefore satisfy
`6^(d-1)<2^(T(2^d))` at all sufficiently large d, also kernel checked
in its integer form. The written consequence is
`T(2^d)>(log2 6)(d-1)`; every logarithmic coefficient below `log2 6`
produces a growing tail mean along dyadic cutoffs. That calculation alone
does not exclude coefficients at or above the threshold; the next result
addresses the critical coefficient.

At each fixed cutoff, these finite approximants nevertheless decrease
and eventually equal the actual global-minimum mean, without assuming
Collatz. Uniform smallness cannot be inferred from this settling.
At H64,N1024,T20, four sources alone contribute2556; all four are
kernel checked to reach one later. Thirty new roots and independent
replays passed. The obstruction concerns these finite approximants,
not a disproof of a bound for the actual global residual or of Collatz.

The [critical-clock lift](docs/MINIMUM-CRITICAL-CLOCK-LIFT.md) now forces a
second growing block. A constructive exponent lift gives
`K_j=2(a_j+2^j)`, with `2^(j+1)<=K_j<2^(j+2)` and
`3^(K_j)+7` divisible by `2^(j+3)`. Starting at `N_j=2^(K_j)-1`, the
orbit has K_j odd shortcut steps, three safe ordinary halvings, and
j further odd shortcut steps. The kernel proves
`2^T<=6^(K_j+j) => m_T(N_j)=N_j`. For every fixed floor H<N_j, this
single source makes the tail sum at cutoff N_j at least N_j.

Thus a strict budget requires `2^(T(N_j))>6^(K_j+j)`. Writing
`gamma=log2 6`, the real-logarithm consequence is
`T(N_j)>gamma log2 N_j + gamma log2 log2 N_j - 2 gamma`.
Every fixed additive shift of the leading critical clock fails; a
fully integer version is kernel checked at arbitrarily large cutoffs.
More generally, a log-log correction with coefficient below gamma
still fails, by the written asymptotic comparison. A larger leading
coefficient, the full gamma log-log correction with arbitrary constant,
and estimates for actual global minima remain open. The diagonal bound
is one for the tail mean; no critical-clock unboundedness is claimed.

Twenty-one new roots passed twelve fresh sequential Lean builds. Exact
Python independently replayed 186,810 ordinary prefix steps across 13
selected sources, up to 33,966 bits, and checked modular lifts through
index 1024 without constructing those enormous sources. The sources
16383 and 1073741823 are kernel checked to reach 1 at clocks 159 and 449.
No convergence theorem for the infinite family is asserted.

The [population-majorant proof](docs/MINIMUM-POPULATION-MAJORANT.md)
now removes the written population premise from the finite Green bounds.
Put `r=29/15` and `k=floor(log2 N)`. For every floor H and ordinary
clock T>=2k, the kernel proves `G_H(N)<=F_(H,T)(N)<=2r^k+k/2`.
At N=2^k the upper bound improves to `r^k+k/4`. The argument retains
the actual affine correction: its exact complete-period mean is k/4,
already certified by the binary-image identity. Integer parity weights
85 and 147, normalized by 120 per step, have mass 232^k over every
complete period and dominate the capped slope. No probability model
for an individual orbit is assumed.

These bounds prove `0<=G_H(N)<=3V(N)` universally in the kernel, and
the same majorant holds for all adaptive prefix shifts. The actual
global-residual finite truncation and absolute-tail theorems now have
their population hypothesis discharged. Infinite measure-theoretic
assembly remains written. The least-counterexample diagnostic still
requires an independent upper bound on its positive residual; that
missing estimate has not been supplied. The new upper bound grows with
N and does not prove the strict subunit budget.

All 36 new roots passed 21 fresh sequential Lean builds. Independent
Python compared 1,114,112 prefix minima for all 65,536 positive sources
at every even clock through 32, checked 262,144 population bounds and
68 sharper dyadic bounds, and verified the exact period identities.
Finite residual replays use explicitly identified prefix profiles,
not numerical guesses for unknown global minima. Collatz remains open.

The [minimum-root analysis](docs/MINIMUM-ROOT-SPINE.md) now proves an
exact global cap criterion. Put `m(n)=min_t C^t(n)` and
`Delta(n)=m(Cn)-m(n)`. The kernel telescopes the accumulated caps to
`m(C^T n)-m(n)` and proves that they are bounded in T if and only if
the orbit eventually repeats. This would eliminate divergence if a
universal bound were established, but would still leave nontrivial
cycles to exclude. No such universal bound is proved here.

Starting at `a_0=m(n)`, each successor `a_(k+1)=m(C a_k)` is another
minimum root, attained on the original orbit at a strictly later clock.
Equality of consecutive roots is equivalent to a positive-time return.
For a nonrepeating positive orbit, the kernel proves
`m(n)+4k<=a_k` and `2^k(a_k+1)<=3^k(m(n)+1)`.
The successor roots have residues 7,11,23,31,43,47 modulo 48.
These are forward restrictions on every root; the distinct backward
restrictions for a least counterexample do not automatically propagate.

The population bound also gives
`R_k<=2(29/15)^(k+1)+(k+1)/2` for the number of all minimum roots in
`(2^k,2^(k+1)]`, with a kernel finite budget `sum_(k<K) R_k/2^k<=118`.
A written comparison yields a reciprocal sum at most 119 over all
positive roots, including one, and a power lower bound in the root
index for any nonrepeating orbit. Sparse infinite root sequences remain
compatible with these estimates; there is no upper bound on their
ordinary attainment clocks.

Finite-horizon caps have a different endpoint: their total is
`C^T n-m_T(n)`. The kernel proves that, even from source one, these
totals repeat 0,3,1 while all global cap totals are zero. The moving
finite horizon therefore cannot be substituted for the global sum.

All 52 new roots passed 22 fresh sequential Lean builds. Independent
Python checked all 65,535 sources in 16 dyadic shells through 65,536
at the prescribed shell clocks, with 1,966,082 ordinary steps and
65,535 independent exact-clock comparisons. A separate 4,096-source
convergence replay supplies explicit witnesses for its numerical global
minimum assignments; it is Python evidence, not a new kernel interval
certificate. The actual residual estimate and full Collatz remain open.

The [minimum-root predecessor analysis](docs/MINIMUM-ROOT-PREDECESSORS.md)
adds exact inverse restrictions. A root `b=3^k*q-1` makes
`2^k*q-1` a root as well. A contracting parent of a later root, if
smaller than its preceding root on a nonrepeating orbit, lies outside
that entire orbit. Such a parent can be divisible by three, in which
case its predecessor basin has density zero; extra roots alone do not
supply a useful branch-density increment.

For a least counterexample A and its kth attained root a_k, the kernel
proves `3^(k+1)` does not divide `a_k+1`. If `3^k` divides it, for k>0,
the kernel forces `A=2^k*q-1`, `a_k=3^k*q-1`, and an actual all-odd
block reaching a_k in 2k ordinary steps. The first successor either is
1 modulo 3 or equals `(3A+1)/2`.

This inverse family also has a kernel limitation: if A<2^d and a target
`3^j*q-1` is at least `3^d-1`, its all-odd ancestor `2^j*q-1` is already
at least A. This test therefore becomes ineffective at large targets.
Further ancestry work needs mixed parity words or additional arithmetic.
The earlier root count also does not close the existing branch-density
or masked-energy gaps; its per-orbit growth consequence is weaker than
the older orbit-packing exponent, though it counts a broader set of roots.

All 21 new theorem roots passed 23 fresh sequential builds. Independent
Python checked 33,944 finite transport identities and finite suffix-record
branches for all sources through 8,192, without assigning unknown global
minima. An axiom-free kernel example exhibits an extra parent111 feeding
the finite suffix minimum167 from the orbit of27; 155,167,111 are also
kernel checked to reach1 in85,67,69 steps. The new restrictions do not
exclude all divergent orbits or nontrivial cycles.

The [mixed ancestry analysis](docs/MINIMUM-MIXED-ANCESTRY.md) shows that
one extra even-input shortcut step can overcome the preceding all-odd
height barrier by arbitrarily large factors. Two growing odd blocks
separated by that halving have an exact endpoint, ordinary clock,
prefix minimum and parity count. Binary lifting supplies an unbounded
family of actual source-target paths; every all-odd predecessor of
the constructed large target is above the original source, while the
mixed path reaches it from that source.

The exact optimization over words with at most one even input also
has a simple arithmetic description. Reduce the target by all-odd
inverses as far as possible, to c. A further improvement exists exactly
when c is 4 modulo 9. The kernel proves the constituent arithmetic
and excludes a least counterexample in that residue class; the full
optimization and natural density 1/6 of improved targets are written
assemblies. That density concerns all targets, not their frequency
along an unknown orbit.

All 30 new roots passed 26 fresh sequential builds. Independent Python
compared forward and inverse minima for every target through 65,536,
finding 10,922 strict improvements, and verified the residue criterion
and progression counts. A 56-bit kernel example beats the all-odd
height threshold at clock 119 and is also kernel checked to reach one
at clock 751. The construction supplies no divergent orbit. A least-
counterexample contradiction still requires an actual encountered
target whose mixed predecessor is smaller than that least source;
neither that occurrence bound nor full Collatz is proved.

The [first-target analysis](docs/MINIMUM-FIRST-TARGET.md) now identifies
a limitation of that occurrence route under leastness itself. The new
kernel meeting identity joins `2^(k+1)q-1` to its half-sized source
`2^k*q-1` whenever `3^k*q=3 mod4`. Consequently, an orbit value
at most twice a least counterexample A, with maximal initial odd
shortcut block of length K>=2, must exit that block with exactly one
even shortcut step. A longer even run would produce a positive
coalescing source below A.

Combine this with the existing least-source exclusions. Writing
`A+1=2^K*q` with q odd gives `K>=2`, `3^K*q=3 mod4`, `A!=2 mod3`
and `A!=4 mod9`. A written argument proves that the first ordinary
visit to 20 modulo 27 is `(3^(K+1)q-1)/4`, at clock `2K+3`, and
its smallest predecessor using at most one even shortcut step is
exactly A. The first target therefore recovers A's existing path;
it cannot supply the strict smaller-source contradiction. This general
assembly is written, while its least-source inputs are kernel results.

A parameterized kernel family `n_h=5*2^(6h+3)-1` exhibits the same
first-target equality with unbounded relative target height. Two
members, 39 and 2,559, are kernel checked to converge, so their long
growth and ancestry equality are not counterexamples. The module has
23 audited roots, verified in 27 fresh sequential builds. Independent
Python checks every first-target prefix for sources through 65,536:
60,949 give a smaller predecessor, 4,551 recover the source, and 36
reach one first. No path remains unfinished at the stated cutoff.
The equality cases coincide with the displayed arithmetic conditions
on this finite interval; no universal converse is asserted. A useful
later visit or longer inverse word remains unforced, and Collatz is open.

The [return-ladder analysis](docs/MINIMUM-RETURN-LADDER.md) now treats
all inverse words under a prescribed even-step budget. For odd R>=3,
the source `n_R=8^R-5` follows R growing O O E shortcut blocks, with
ordinary prefix minimum n_R. Its exact visits to 20 modulo 27 before
clock5R occur at `5i+2`, for `1<=i<R`, with targets
`b_i=(3*(9^i*8^(R-i)-5)+1)/2`.

For `0<=r<=i`, the kernel proves that the smallest predecessor of b_i
using at most r even shortcut inputs is exactly
`9^(i-r)*8^(R-i+r)-5`. This minimum is n_R when r=i and is strictly
larger when r<i. An inductive inverse-word relation covers every legal
branch; a negative arithmetic companion bounds the number of inverse
odd operations and controls the additive correction. The attaining
word has r even and 2r+1 odd inputs, at ordinary clock5r+2.

Consequently, at any fixed budget r there are arbitrarily long windows
of consecutive target visits whose best bounded-budget predecessors
are all above the original source. At r=1 this covers all visits after
the first, which recovers the source. For r>=2, the earlier visits
i<r are outside the theorem, as are all larger budgets r>i. The source
varies with the window; no single orbit is proved to grow forever.

All 31 new roots passed 28 fresh sequential builds. Independent forward
and inverse censuses match 327,680 minima for every target through 65,536
and budgets 0 through 4. A separate complete inverse-branch replay checks
the companion invariant; actual family prefixes include 3,075-bit sources.
Four finite sources, including 507 and 32,763, are kernel checked to reach
one. Later visits alone therefore do not supply the missing useful
predecessor theorem, and the full Collatz conjecture remains unresolved.

The [inverse-escape analysis](docs/MINIMUM-INVERSE-ESCAPE.md) crosses
that earlier budget boundary. For odd n and `3^j*q=8n+3`, the kernel
constructs `p=2^j*q-1` with `C^(2j+5)(p)=C^2(n)`, using three even
and j+1 odd shortcut steps. For j>=6 this p is positive and smaller
than n. Therefore a least counterexample cannot equal 273 modulo729.

For the return ladder, `8n_R+3=8^(R+1)-37` is divisible by729 whenever
`R=162h+85`. The kernel gives a smaller predecessor at every b_i with
exactly i+3 even inverse steps and ordinary clock5i+17. It excludes
these n_R as least counterexamples without claiming that every member
converges. The R=85 source and its smaller predecessor both have255bits;
their arrivals at one at clocks2119 and2134 are separately kernel checked.

A new kernel companion theorem applies to arbitrary even counts until
the odd count reaches2i+1. Every smaller predecessor must pass that
boundary. At the boundary, a potential bounds the negative magnitude
by46 when at most i+3 even steps are allowed. A written exhaustive
negative-orbit table and cycle/count argument classify all possible
escapes: the exact minima at budgets i,i+1,i+2 are n_R; at i+3 the
minimum is `min(n_R,2^j*(8^(R+1)-37)/3^j-1)`, where
`j=v3(8^(R+1)-37)`. It is strictly smaller exactly when R=85mod162.
This sharpness assembly is written; it is not included among the
27 kernel roots. The construction supplying the upper bound is kernel.

All27 roots passed29 fresh sequential Lean builds. Independent checks
match7292 inverse minima, traverse76304 complete inverse-tree nodes,
and replay the actual progression family through8031 source bits.
One or two extra even steps therefore cannot help this family, while
three sometimes do. Larger budgets, a useful detour for every possible
least source, the cap/residual bounds, and full Collatz remain open.

The [negative-cycle detour](docs/MINIMUM-NEGATIVE-CYCLE.md) now covers
a different infinite progression. Lifting the negative magnitude-17 cycle
gives positive paths from `2048^k*q-17` to `2187^k*q-17`. If n is odd
and `2187^k*q=3n+18`, one additional even inverse gives a coalescing
predecessor at ordinary clocks `18k+1` and 2. The kernel proves that it
is smaller for k>=17, and larger for k<17 within this particular pattern.
It does not assert optimality among all inverse paths.

Consequently a least counterexample cannot have `3^118 | n+6`.
For `R=3^116*(2h+1)`, parameterized ternary lifting proves that
`N=8^R-5` has such a smaller predecessor at every return-ladder target,
using i+69 even and 2i+119 odd inverse operations and ordinary clock
5i+307. These sources are unbounded. The preceding written classification
still gives minimum N at budget i+3 for this progression; the new strict
improvement at i+69 is kernel. The optimal intermediate budget is open.

The kernel also gives arbitrarily large smaller-source improvement factors
as the source and divisibility condition vary: at k=17(a+1), the predecessor
P satisfies `3^a*(P+17)<=n+6` and `3^a*P<n`. Two concrete residue-class
examples, `3^118-6` and `2^187-17`, are kernel checked to reach one.
They are distinct from the enormous return-ladder progression, whose
smallest source already has `3^117` bits and is treated symbolically.

The new module has 26 audited kernel roots. Independent replay includes
1,024 single-block lifts, 2,063 complete positive detours, and modular
progression checks without materializing those enormous sources.
Universal family convergence, a useful detour on every possible least
orbit, the cap/residual bounds, and full Collatz remain unresolved.

The [inverse-locality analysis](docs/MINIMUM-INVERSE-LOCALITY.md) proves
that no fixed inverse budget suffices at every first residue-20 visit,
even after discarding any finite collection of sources. For r>=1, set
`K=2*(r+10)`, `n=507+16*3^(K-3)*q`, and `b=857+3^K*q`. The first
visit is b at ordinary clock seven, the prefix minimum is n, and the
minimum over **all** inverse words with at most r even inputs is n.
There is no imposed odd-count cutoff.

The kernel proof first bounds the odd count by `o<2*(e+d)` whenever
`b+1<=2^d`. It then transfers the complete bounded inverse tree between
b and `b+3^K*q` for `K>=2*(r+d)`, preserving every guard and the exact
affine displacement. An axiom-free finite avoidance certificate proves
that the only positive predecessor of 857 at most 507 is 507, at clock
seven. The resulting minimum inverse multiplier 16/27 makes this anchor
stable under the transfer. The anchor itself reaches one at clock35.

For the existing return ladder, the same kernel obstruction holds for
`R=3+2*3^K*h`, at the first target b_1. The sources are unbounded.
Thus for every fixed extra budget s and bound B, some odd R has
`N=8^R-5>B` and `M_(1+s)(b_1)=N`. A budget that succeeds at some
suitably chosen **later** visit for each source remains possible; the
new theorem does not exclude that different quantifier.

The module has 26 audited kernel roots. Independent Python checks
complete inverse trees at both ends of the congruence transfer and
actual seven-step prefixes. Enormous return-ladder sources are handled
symbolically in Lean and only modularly in Python. The verifier supports
multiple Lean threads per process while preserving dependency order.
No universal convergence, cap/residual bound, or exclusion of all
nontrivial cycles or divergent orbits has been obtained.

The [whole-window analysis](docs/MINIMUM-LADDER-WINDOW.md) strengthens
that obstruction to **every target in the same growing return-ladder
prefix**. For each fixed extra budget s, put `K=2*(s+3)` and
`R=1+2*3^K*(h+1)`. The kernel proves
`M_(i+s)(b_i)=N=8^R-5` for every `0<=i<R`. The allowed inverse
budget therefore grows with i, yet none of the R-1 actual residue-20
visits before clock5R gives a smaller predecessor within that budget.
Both the source and the number of these visits are unbounded.

A sharper negative-companion invariant gives `m<=5*2^f` at the
odd-count frontier, where f counts extra even operations already spent.
It is attained exactly by a displayed word for every i,f. Every possible
remaining inverse suffix transfers to a positive reference
`a=2^(f+3)-m`. A finite kernel certificate on starts1..6 proves that
its predecessor is at least3 and its multiplier at least`2^(-f)`.
The one arithmetic exception, m=8, cannot occur in the companion tree.
This proves the lower bound for all words, with no search cutoff on
odd operations or visit indices.

The module has16 audited kernel roots, including an axiom-free finite
certificate. Independent replay separates complete companion and inverse
trees, actual positive prefixes, and modular-only checks of larger
exponents. The result rules out a fixed extra budget succeeding at some
target **within this growing prefix**, even after arbitrarily many visits.
It leaves visits after clock5R and source-dependent extra budgets open.
No single source is shown to have infinitely many obstructed visits,
and universal convergence, both counterexample exclusions, and full
Collatz remain unresolved.

The [ladder-exit analysis](docs/MINIMUM-LADDER-EXIT.md) now supplies
smaller coalescing sources after that growing prefix for four of the
eight odd exponent classes modulo 16. If R>=3 and R=7 mod8, then
`P=2^(2R+1)-1<N=8^R-5` and `C^(4R+9)(P)=C^(5R+8)(N)`.
For R=11 mod16 the source is `2^(2R-1)-1`, meeting at clocks
4R+8 and 5R+9; for R=1 mod16 it is `2^(2R+1)-1`, meeting at
4R+11 and 5R+10. All three identities and the resulting exclusions
of N as a least counterexample are kernel proofs.

The inverse paths use only four or five even operations at the later
meeting, with odd counts growing with R. Exact cubic identities show
that P has about two thirds as many binary digits as N. These meetings
are outside residue 20 modulo 27; the argument uses ordinary coalescence
directly. Universal convergence of these N or P is not asserted.

In the whole-window family, choosing h=4a+2 forces R=7 mod8. Thus for
every fixed extra budget s, every visit-count bound and every source
bound, one source has the entire earlier prefix obstruction and also
a smaller predecessor joining eight ordinary steps after its end.
This is a kernel simultaneous statement about the same source. It shows
why the long prefix obstruction does not extend to its whole orbit.

The module has 21 audited kernel roots, including an axiom-free period
certificate. Independent checks distinguish complete positive paths,
larger algebraic coordinates with short tails, and modular-only cases.
The remaining exponent classes, a useful coalescence theorem for every
possible least counterexample, cap/residual estimates and full Collatz
remain unresolved.

The [variable block-exit analysis](docs/MINIMUM-LADDER-BLOCK-EXIT.md)
extends those paths to arbitrary post-ladder odd-block lengths. Write
`3*9^R+5=2^(k+4)*q`, with q positive and odd. If `3^k*q=3 mod4`,
then `P=2^(2R+1)-1<N` joins N at ordinary clocks 4R+2k+9 and
5R+2k+8, using exactly five even inverse operations. For k>=2, this
meeting is the **first residue-20 visit after clock 5R**; the kernel
excludes every intervening ordinary clock. Binary lifting constructs
arbitrarily large sources for every k, so the exact delay 2k+8 of this
first later return is unbounded. No optimal coalescence clock is claimed.

A separate kernel path joins `8^R-5` to `8^(R-1)-5` whenever
R=3 mod16, with `N=8P+35`. Combined with earlier cases and the
basic even-exponent restriction, a possible least source in this
family must have R=1 mod4, k>0, and `3^k*q=1 mod4`. The infinite
progression R=512h+5 satisfies those necessary conditions at k=6.
This is arithmetic compatibility, not evidence of a counterexample;
the R=5 member is already kernel checked to converge.

The module has 25 audited kernel roots, including an axiom-free period
certificate. Complete positive path replays, larger short-tail checks,
and modular-only lift families have separate ranges. A universal useful
return theorem, an intersection theorem for every preceding whole-window
progression, convergence of the infinite families, cap/residual bounds,
and full Collatz remain unresolved.

The [complementary exit](docs/MINIMUM-LADDER-COMPLEMENT.md) now resolves
the preceding R=512h+5 progression as possible least counterexamples.
For odd R>=3, k>=2, and `3^k*q=1 mod4` in the same factorization,
the smaller source `P=6*8^(R-1)-5` joins N at ordinary clocks
5R+2k+4 and 5R+2k+7. The kernel proves `4(P+5)=3(N+5)` and inverse
counts `(R+4,2R+k)`. This even-inverse cost grows with R.

For k>=3, this is the first residue-20 visit after clock 5R. Thus both
exit cases now have useful first later targets whenever k>=3, with
exact delays 2k+7 or 2k+8. A kernel half-period flip constructs
arbitrarily large complementary sources for every k. For R=512h+5,
the new first target is at clock 5R+19.

Combining the complementary path with the earlier exclusions forces
a possible least source `8^R-5`, R>=3, to have **R=9 mod16**, k=1,
and q=3 mod4. Seven of the eight odd exponent classes are therefore
excluded as least counterexamples. This does not prove convergence
of the entire family. For the remaining class, the kernel gives
`C^(5R+9)(N)=b=(9*9^R-17)/128` and `C^(5R+4)(P)=4b-1`, with
b=14 mod27. A merger of these endpoints would exclude N, but that
merger remains an explicit unproved hypothesis. The R=9 member's
309-step convergence is an independent Python check only.

The module has 21 audited kernel roots. Fresh builds and independent
replays distinguish complete positive paths, larger short tails,
modular-only examples, and conditional implications. A useful return
for arbitrary least-counterexample orbits, the cap/residual estimates,
and the full Collatz conjecture remain unresolved.

The [three-source cover](docs/MINIMUM-LADDER-COVER.md) closes the remaining
pure-ladder exponent class. For **every positive R**, the kernel now proves
that `8^R-5` cannot be a least positive counterexample. This is a universal
exclusion for that family, not a proof that every member converges.

The new construction also works for `N=8^R*q-5`, R>=3, q>0, whenever
`9^R*q=73 mod128`. At clock 5R+9, N reaches
`b=(9^(R+1)*q-17)/128`. Three positive sources smaller than N reach
`2b+1`, `b-1`, and `a=(b-5)/9`: respectively
`2^(2R-1)*q-1`, `8^(R-1)*q-5`, and `2*8^(R-2)*q-5`.
The scalar kernel theorem proves that one of those three partners
always coalesces with b. The proof splits on parity and, for odd b,
the two possible exits of its entire odd block; the block length is
unrestricted. No universal merger of b with the older partner 4b-1
is assumed or proved.

For pure q=1, the preceding least-exponent restriction forces the new
residue condition, eliminating every R>=3. Kernel convergence certificates
`C^7(3)=1` and `C^32(59)=1` supply the two smaller positive exponents.
The module has 17 audited kernel roots. Independent replays distinguish
complete positive paths, arbitrary-block examples, larger short tails,
and modular-only weights.

An arbitrary least counterexample has not been forced into these
classes. Convergence of all smaller sources, removal of the weighted
residue condition, the shorter initial-block cases, cap/residual estimates,
and the full positive-integer Collatz conjecture remain unresolved.

The [doubled-ladder extension](docs/MINIMUM-DOUBLE-LADDER.md) now excludes
additional sources `N=2*8^R-5`. Odd R are excluded modulo 3. For even R,
write `R=2^k*s` with k>0 and s positive odd. If `3^k*s=1 mod4`, the kernel
proves that `P=8^R-5` is positive, smaller than N, and satisfies
`C^(5R+2k+7)(P)=C^(5R+2k+8)(N)`. The secondary block length k is unrestricted.

The proof includes the exact identity `9^(2^k*s)=1+2^(k+3)*u`, with
`u=s mod4` and u positive for s>0. The weighted construction applies to
`N=2*8^R*w-5`, `P=8^R*w-5` whenever R,w,k,u are positive,
`9^R*w=1+2^(k+3)*u`, and `3^k*u=1 mod4`. The growing prefixes and two
affine bridges reach adjacent endpoints b and b-1; their existing
variable-length merger gives the exact complete clocks.

All twelve new roots are kernel proofs. Independent verification separates
complete ordinary/shortcut/inverse paths, finite opposite-exit nonmeetings
at the specified clocks, larger coordinate-only tails, and modular-only
exponent checks. A hypothetical least doubled source must still satisfy
`R=2^k*s`, k>0, s positive odd, and `3^k*s=3 mod4`. That remaining exit,
the quadrupled phase `4*8^R-5`, universal family convergence, and full
Collatz remain unresolved.

The [two-partner phase cover](docs/MINIMUM-PHASE-COVER.md) now handles
every scalar endpoint `b=3a+2`: one of a and `2b+1` coalesces with b.
For odd b, a reaches b-1 in one step, so the earlier arbitrary-length
odd-block cover applies. The two even residues have explicit short
meetings. The larger scalar partner is supplied by a smaller original
source in the following two weighted constructions.

For R>=2, w>0, and `X=9^R*w=17 mod256`, the source `N=2*8^R*w-5`
reaches `b=(81X-97)/256` at clock 5R+13. Smaller sources
`2^(2R+1)*w-1` and `3*8^(R-1)*w-5` reach `2b+1` and `(b-2)/3`
at clocks 4R+12 and 5R+7. For `X=473 mod512`, the source
`N=4*8^R*w-5` reaches `b=(243X-251)/512` at clock 5R+16;
`2*8^R*w-5` and `2*8^(R-1)*w-5` reach the two partners at clocks
5R+14 and 5R+11. Both weighted classes are excluded as least.

With w=1, this excludes the doubled exponent class R=26 mod32 and the
quadrupled class R=35 mod64. The former lies in the previously remaining
doubled exit; the latter is the first new exclusion in the quadrupled
phase. Nineteen kernel roots and independent complete paths support
these claims. The verification record distinguishes one fresh module
build from 37 dependency objects reused after exact source, log, and
object-hash authentication. Other exponents, unrestricted weights,
universal family convergence, and the full Collatz conjecture remain open.

The [negative-seventeen transition](docs/MINIMUM-SEVENTEEN-TRANSITION.md)
now carries a quadrupled source through an arbitrary number r of later
negative-seventeen blocks. For R>=14 and positive w,u with
`9^R*w+7=2^(57+11r)*u`, put `a=3^(33+7r)*u`. The source
`N=4*8^R*w-5` reaches `72a-17` at ordinary clock `5R+91+18r`.
Two strictly smaller positive Mersenne sources, `2^(2R+5)*w-1` and
`2^(2R+15)*w-1`, reach `81a-17` and `64a-17`, both at clock
`4R+99+18r`. Three new affine bridges supply this relation.

If a is 13 or 61 modulo 64, one of those sources coalesces with N,
excluding N as least. The second residue uses the existing odd-block
cover at any subsequent block length and either exit. The kernel also
constructs, for every r and every bound B, pure exponents R>B satisfying
either covered exit. Thus exclusions persist through arbitrarily many
negative-seventeen blocks. The nineteen audited roots use only standard
logical axioms; no native reduction or external mathematical premise is
used. Complete weighted replays, larger short tails, and modular-only
pure exponents have separate verification scopes. Other scalar exits,
family convergence, arbitrary least sources, and full Collatz remain open.

The [exit-window separation theorem](docs/MINIMUM-SEVENTEEN-SEPARATION.md)
rules out extending that two-partner construction by merely increasing
a fixed exit-clock bound. For every H and positive a with
`2^(H+12)` dividing `9a+1`, neither `81a-17` nor `64a-17` meets
`72a-17` at any pair of additional ordinary clocks s,t<=H. Such a
is 7 modulo 64. Three closed sets of constants modulo 4096 give
the kernel separation proof.

For every r, H and exponent bound, pure exponents satisfying the
transition and separation conditions exist. For every fixed R>=14 and r,
weights beyond any prescribed bound also satisfy them, with both
partners still positive and smaller than N. Fourteen new roots prove
these statements and certify a concrete separated triple that reaches
one. The theorem does not exclude earlier or later coalescence and
does not supply a divergent orbit. This route requires unbounded later
clocks or additional partners; the full Collatz objective remains open.

The [fourth-source construction](docs/MINIMUM-SEVENTEEN-FOURTH.md)
now supplies new exclusions beyond those separated windows. For r>=5,
the smaller source `S=2^(2R+13)*w-1` reaches `48a-17` at ordinary
clock `4R+100+18r`, and `72a-25` two steps later. If
`9a+1=2^(9+11j)*q`, put `b=3^(6+7j)*q`. The main and fourth
endpoints then reach `4b-17` and `3b-17` after respectively
`16+18j` and `21+18j` further steps. At `b=23 mod64` they merge,
with full N,S clocks `5R+117+18r+18j` and `4R+128+18r+18j`.
Thus N cannot be a least counterexample.

For j>0, the earlier P,Q windows still stay disjoint from N's window
through every pair of additional clocks at most `11j-3`. Eighteen
kernel roots prove the new identities, exclusion and simultaneous
realizations. For every r>=5 and horizon H, suitable pure exponents
exist beyond every bound; at each fixed R>=14, suitable weights also
exist beyond every bound. They meet the fourth source while retaining
the old separation through H. The audit uses 16 Lean threads and
authenticates forty reused dependency objects before a fresh build.
Independent full weighted paths, larger transition tails and modular
pure lifts are recorded separately. The other secondary exit residues,
full family convergence and the full Collatz conjecture remain open.

The [exact halving-phase argument](docs/MINIMUM-SEVENTEEN-PHASE.md)
now proves that adding this fourth source still cannot give a uniform
finite exit window. If `2^(H+13)` divides `9a+1`, all three partners
`81a-17`, `64a-17`, and `48a-17` have windows disjoint from
`72a-17` for every pair of additional clocks at most H. The main and
fourth reference patterns share the negative-seventeen cycle, but
their halving phases differ by three modulo eleven where equality
would require a difference of one. Exact binary exponents distinguish
them even when their ordinary reference residues coincide.

There is also a second obstruction after the next block. For b>=6,
`2^(H+6)` dividing `b-1` separates the windows from `4b-17` and
`3b-17` through H. Their shared negative-five reference cycle has
three halvings; the initial binary exponents differ by two. For every
fixed r>=5 and j, arbitrarily large pure exponents realize this
secondary separation with q positive odd. Weights beyond every bound
also realize it at any fixed R>=14. Thus the delay persists after
the quotient has already been normalized to be odd.

Twenty-two kernel roots establish these phase invariants, binary
inverses, source realizations and fixed-window obstructions. Separate
roots retain arbitrarily long primary separation alongside a later
successful fourth-source merger. A concrete secondary example has
four sources of 297 to 308 bits, all kernel-certified to reach one,
while its secondary windows remain separated through 128 steps.
Independent complete paths and finite windows are distinguished from
modular-only pure lifts and larger tail-only cases. This is no proof
of eventual noncoalescence or divergence. A cover with source-dependent
later clocks, arbitrary least-source exclusion, and full Collatz remain open.

The [negative-five transition](docs/MINIMUM-FIVE-TRANSITION.md) now gives
a later merger inside the normalized secondary obstruction. If
`b=1+2^(3k+4)*v` with v>0, put `d=9^(k+1)*v`. The endpoints
`4b-17` and `3b-17` reach `3d-5` and `2d-5` at ordinary clocks
`9+5k` and `4+5k`. At `d=5 mod16` those endpoints merge. The
full N,S clocks are `5R+120+18r+18j+5k` and
`4R+131+18r+18j+5k`, so the positive smaller S excludes N as least.

Nineteen kernel roots prove these identities and construct suitable
pure exponents beyond every bound for every r,j,k; weights beyond
every bound exist at each fixed initial R. The source exclusion uses
R>=14 and r>=5. All three quotients u,q,v are odd. The new class
has b=1 mod16, disjoint from the earlier successful b=23 mod64 exit.
For k>0 its secondary windows remain separated through `3k-2`;
for j>0 its primary windows remain separated through `11j-4`.
Choosing j=k=H+1 therefore gives both kinds of separation through
any H together with the later merger, at unbounded pure exponents
and fixed-prefix weights.

The fresh kernel audit and independent full weighted paths distinguish
this universal variable-block statement from the finite replay cases,
larger short tails and modular-only pure lifts. The last residue
condition d=5 mod16 is not a cover of all exits. Full family convergence,
arbitrary least-counterexample exclusion, and full Collatz remain open.

The [variable odd-block exit](docs/MINIMUM-FIVE-ODD-EXIT.md) extends
that final merger. If `d=1+2^(l+1)*z`, l>=1, z>0 and
`3^(l+1)*z=1 mod4`, the third endpoints merge at local clocks
`2l+3` for N and `2l+5` for S. The full clocks are
`5R+119+18r+18j+5k+2l` and `4R+130+18r+18j+5k+2l`.
Since S is positive and smaller, N is excluded as least.
Twenty kernel roots prove the profiles, the source comparison,
unbounded realizations and both earlier separated windows.

Both final residues 1 and 3 occur at arbitrarily large pure exponents
and at unbounded weights for each fixed initial R. The opposite exit
has a merger with `3d-4`, but that companion is provably larger than
N throughout the stated family. Writing `3^l*z=4h+1`, the original
third endpoints instead reach `9h+2` and `h` at the same local clock
`2l+4`. This precisely identifies a remaining pair; it does not prove
that pair merges. Exact factorization covers d>1 with d=1 mod4,
and any least source there must take the opposite residue. The
d=3 mod4 case and unrestricted Collatz remain open.

The [immediate predecessor](docs/MINIMUM-FIVE-PREDECESSOR.md) removes
the final odd-block condition from one route: for every positive odd v,
`U=d-2` is positive and `C(U)=3d-5`, the third N endpoint.
Twenty-one kernel roots prove an exact comparison with N. Put s=r+j,
t=R+k. The candidate is smaller exactly in the staircase with maximal
t values 19,18,17,16,15,14 at s ranges 5..6,7..8,9..10,11,12..13,14..15.
These 39 pairs represent 392 parameter quadruples, each admitting
unbounded weights and the least-source exclusion. Both earlier final
residues and d=3 mod4 are allowed. Outside this region, N<U strictly.

Every pure source in these coordinates has R>=36, so this candidate
does not provide a smaller pure source. A separate 683-state kernel
certificate proves that all inverse paths into U with at most fourteen
even-input shortcut steps have predecessor at least U when k>=6.
The actual paths have no assumed odd-count or total-depth bound; the
certificate proves the needed odd-count bound. This obstruction applies
to U, not every inverse branch into 3d-5 or every coalescing source.
Larger inverse budgets, alternative smaller sources and full Collatz
remain open.

The [parameter-dependent inverse bound](docs/MINIMUM-FIVE-INVERSE-CONE.md)
now covers both first inverse branches at `H=(3d-5)/2`. Twenty kernel
roots replace finite enumeration with reference-path invariants for
offsets 2 and 5. If `b+c=3^K*v`, `e<=B` and `2B<K`, every inverse
path lifts to an offset satisfying `o<=2e`. For c=2 this gives
`p+3>=8^B*3^(K-2B)*v`; for c=5 the exact inverse minimum is
`8^B*3^(K-2B)*v-5`, attained by B inverse EOO blocks. The strict
precision condition cannot generally be relaxed: 39 reaches 76 with
e=2,o=5, below the proposed minimum 59 at B=2,K=4,v=1.

At `3d-5`, the exact minimum with even budget k+1 is
`W=3*8^(k+1)*v-5`. At H, both first branches and the empty path
give `p+3>=9*8^k*v` whenever e<=k. The coordinate equations imply
`N+3<9*8^k*v` for R>=26,r>=5 and positive weights, hence every
such predecessor is strictly larger than N. Every pure source has
R>=36, so this obstruction covers the entire pure coordinate family.
H is reached by N at ordinary clock `5R+117+18r+18j+5k`.
The even budget grows without bound across the family, but remains
bounded for each instance. Paths with e>k, later targets, the residual
pair `9h+2,h`, and full Collatz remain unresolved.

The [later even exit](docs/MINIMUM-FIVE-EVEN-EXIT.md) now gives new
unbounded pure and weighted exclusions in the d=3 mod4 branch.
Twenty-two kernel roots prove the paired contractions
`C^(3t)(4^t*z+2)=3^t*z+2` and
`C^(3t)(4^t*z+1)=3^t*z+1`. For
`d=3+2*4^t*z`, t>=1 and positive odd z, factor
`1+3^t*z=2^l*y` with l>=1 and y odd. The favorable condition
`3^(l+1)*y=1 mod4` merges the known smaller S with N at ordinary
clocks `4R+130+18r+18j+5k+3t+2l` and
`5R+119+18r+18j+5k+3t+2l`, respectively. It therefore excludes
N as a least counterexample. These sources have d=3 mod8, separate
from the previous d=1 mod4 odd-exit family.

Both final residues have arbitrarily large pure exponents and
unbounded weights for each fixed R, with arbitrary prescribed
positive t,l. Both earlier windows remain available. A combined
theorem supplies arbitrarily large pure sources with the earlier
inverse obstruction at H and this later smaller-source merger.
The opposite exit gives the residual pair `9h+2,h`. The remaining
even valuation `d=3+4^(t+1)*q`, q positive odd, gives the pair
`u,9u-1`, where `2u=1+3^(t+1)*q`. Odd factorization proves that
these two valuation forms exhaust d>3,d=3 mod4. The residual pairs
remain unresolved; no complete family convergence or full Collatz
proof is claimed.

A separate [profinite ergodicity note](docs/PROFINITE-ERGODICITY.md)
changes direction from family exclusions to the structure of invariant
sets. The shortcut map extends to the profinite integers as a skew
product over the Bernoulli parity shift. Tao's fine-scale mixing makes
the three-adic Syracuse law absolutely continuous, with uniformly
integrable level densities. A written argument then shows that bounded
harmonic functions of the branch chain `y -> y/2`, `y -> (3y+1)/2` are
almost everywhere constant, and that the extended map is ergodic for
Haar measure. Consequently every set of positive integers invariant in
both directions has the same density in every residue class, for every
generalized limit taken along long logarithmic windows; no natural
density inside a class is asserted. This applies to the basin of
one, the nonconvergent set, each coalescence component and each
predecessor set. Total stopping times in the basin are uniformly
distributed modulo every q, jointly with the residue class of the
start. Positive lower natural density of an invariant set passes to
each residue class, so with the external predecessor-density theorem
the conjecture is equivalent to relative upper density one of
convergent starts in a single residue class. A companion proposition
shows that the three-adic law becomes singular when odd steps have
frequency above 0.6091, which covers divergent orbits and every cycle
with minimum at least nine; the
uniform integrability behind the ergodic argument fails there.
The map has exactly one absolutely continuous invariant probability,
and the orbit of Haar-almost every profinite integer is
equidistributed for it. An exact recursion,
`|rho_(n+1)|^2 = |rho_n|^2 + 2 sum_d 4^-d <rho_n, rho_n o theta^d>`
with `theta(x) = 4x+1`, shows without external input that the level
densities of the Syracuse law are unbounded in L2, so the density is
not square integrable and a second-moment argument cannot give the
fine-scale mixing. Twenty-two kernel roots check the exact class
transport and the supporting identities, including the horizon bound:
for `n < 2^s` the iterate `T^s(n)` is below `3^j` and is therefore the
least residue of its three-adic class. What an integer orbit does
after that time depends on the position of three-adic residues on the
real line. The later canonical-residue transfer uses Tao's existing
Proposition 1.14 to keep the marginal continuation parities fair for
linearly many steps past this horizon, with error `n^-A`. It does
not make them independent of the whole preceding word or establish
an estimate conditioned on ascending words.
The stopped-chain law, the stationary law and the second-moment
recursion are confirmed in exact rational arithmetic at small levels;
18,560 finite counting identities, 1,572,840 horizon cases and 131,071
valuation tuples hold on actual integers. The measure theory is
written and depends on Tao's Proposition 1.14, which was not replayed.
Three independent adversarial readings, each of the parts written
since the previous one, found no theorem-level error once their
corrections were incorporated. A review is not a certification. The same theorems hold for `3x-1`, whose three known basins
are each uniformly distributed in the tested range, so no result of
this type can exclude an exceptional component. The conjecture remains
unresolved.

The follow-up [affine-pair analysis](docs/PROFINITE-ERGODICITY.md)
addresses the open collision bound in Proposition 2.5. Nineteen new
kernel roots in [SyracuseCollision.lean](lean/SyracuseCollision.lean)
prove a preserved parity condition that prevents exact arrival at the
identity relation. They also construct, from the fixed target rotation,
reachable relations `v = 2u + 2^(3^n)` that agree modulo `3^(n+1)` with
the resonant relation `v = 2u - 1`. The written pair recurrence gives
their level-n overlap exactly as `(5 E_n - 3 E_(n-1))/4`, where
`E_n = |rho_n|_2^2`, and hence makes these overlaps unbounded. Thus neither
a constant bound over reachable pairs nor a majorant retaining only a
fixed ternary precision can prove the proposed collision estimate.
The entry weights are `3 / 2^(2*3^n+1)`, so this does not disprove the
weighted collision bound itself. A positive function satisfying the
weighted inequalities (2.9) remains to be found; even it would not
settle Collatz. The [separate verification record](results/syracuse-collision/verification.json)
contains exact rational checks and a kernel audit, with no independent
review of the new written propositions.

The next [diagonal-resolvent calculation](docs/PROFINITE-ERGODICITY.md)
sums runs in which both histories choose equal exponents. Its written
bound is at most `v3(2^q-2^p)+5` for unequal slopes, uniformly in the
offset, with a geometric tail for truncation; for equal slopes it is
exactly `v3(c)`. This controls arbitrary run lengths using the tilted
gap law `P(a)=3/4^a`, without an external mixing theorem. For the
specific resonance family reached by two successive unequal pairs
`(b+1,b)` and `(t+1,t)`, the cumulative weight of every equal-exponent
suffix is an explicit convergent series, rigorously below `3/250`.
Fifteen new [kernel arithmetic roots](lean/SyracuseDiagonal.lean)
support the calculation, with [exact independent checks](results/syracuse-diagonal/verification.json).
The full majorant is still missing: the diagonal Green function itself
fails it by the exact finite lower bound `67173/58240 > 1` at the
initial rotation. Arbitrarily interleaved unequal pairs, the uniform
collision estimate, and both types of Collatz counterexample remain
unresolved.

The subsequent unrestricted estimate, Propositions 2.10 and 2.11 in
the same [note](docs/PROFINITE-ERGODICITY.md), reconstructs the
fixed-total word counting method in Naoufal El Jaouhari's
[October 2026 manuscript](https://doi.org/10.5281/zenodo.23377671).
Keeping the linear terms gives the written full-Haar bound
`E_n <= (152*n^2+240*n+88)/81 < 6*n^2` for every `n>=1`, covering
all exponent histories. It uses no mixing input. With Tao's existing
all-orders L1 estimate retained, interpolation proves convergence
of the Syracuse densities in every `Lp`, `1<=p<2`, faster than each
inverse power of the depth. The earlier non-L2 theorem makes this
integrability range exact. This removes Lp membership from the list
of open targets under Tao's input; it does not prove the uniform
increment bound that would replace that input.
Twelve [kernel roots](lean/SyracuseEnergy.lean) check word injectivity,
the finite rank bound and moment algebra. The
[verification record](results/syracuse-energy/verification.json)
also checks 31,179 words and independent rational generating-function
moments. Infinite sums and interpolation are written proofs; the
external manuscript's Lean development was inspected but not rebuilt.
Linear energy growth, uniformly bounded increments, individual
exceptional orbits and full Collatz remain open.

The [canonical-residue transfer](docs/PROFINITE-ERGODICITY.md),
revised Proposition 8.1 and new Proposition 8.3, removes the former
additional Fourier input and strengthens the continuation window.
With `M=2^L`, `N=3^(n-m)` and `r=N mod M`, the joint distance of the
next `L` parities and the coarse ternary address from the product law
is at most `||rho_n-rho_m||_1/2 + r*(M-r)/(M*N)`.
Uniform coarse fibres are arithmetic progressions, and their binary
classes have exactly this rounding error. Tao 1.14 then gives
superpolynomial accuracy throughout `L <= (1-epsilon)*n*log_2(3)`.
More sharply, the marginal distance tends to zero exactly when
`2^L/3^n -> 0`. The converse follows from the all-one word's
concentration cylinder and uses no mixing input.
Fourteen [kernel roots](lean/HorizonTransfer.lean) support the arithmetic,
with [exact checks](results/horizon-transfer/verification.json) of
1,760 progressions and 266 transfer cases. The asymptotic theorem is
written. These are geometric weights on least representatives, not
natural density of integer starts. Given the entire earlier word,
the continuation is deterministic: its joint distance from independent
fair continuation is exactly `1-2^-L`.
Proposition 8.4 adds a counting transfer to ordinary uniform positive
integer starts below `2^s`: for every set B of L-bit continuations,
`P(B) <= s^2*|B|/2^L + O_A(s^-A)` when `L <= c*s`,
`c < log_2(3)/2`. Hence the odd-step frequency in any such linear
block after time s is near one half outside a set of size
`O_A(2^s*s^-A)`. The same conclusion holds at each integer's own
binary horizon. The counting proof groups the first n valuations
by their total t<s; the number of translates exactly cancels their
geometric weight. The verifier checks 16,382 actual integer starts
and 116 exact event-count comparisons. These are written asymptotic
deductions from Tao 1.14; individual exceptional orbits, conditional
ascent and full Collatz remain open.

The subsequent [integer horizon transition](docs/INTEGER-HORIZON-TRANSITION.md)
retains the valuation total instead of dropping it. Its finite marked
transfer is unconditional. Using the project's earlier **written joint
mixing extension**, it upgrades the rare-event bound to total variation
from independent fair continuation, jointly with the earlier odd-step
count, for `L <= c*s`, `c < log_2(3)/2`. This stronger premise is not
being attributed directly to Tao 1.14 or certified by the finite checks.
The horizon inequality gives a matching support obstruction. Together
they give the sharp criterion `(alpha*s-L)/sqrt(s) -> infinity`, with
`alpha=log_2(3)/2`: at `L=alpha*s+z*sqrt(s)`, the limiting distance is
`Phi(z/alpha)`, including one half at the central width. The necessity
and the supercritical limit one need no mixing estimate.
An exact support count also shows why the sum-retaining input cannot
be normalized on ascending-multiplier cohorts: if `3^n>=2^t` and
`1<=m<=t/128`, their conditional ternary smoothing error is at least
`1-2^(-t/64)`. This does not imply a corresponding binary bias.
The [new verifier](results/integer-horizon-transition/verification.json)
checks 511 valuation words by two constructions, 2,469 exact marked
transfer bounds, and 1,118,460 actual start/height cases at four heights.
Earlier kernel arithmetic is authenticated and reused; no new kernel
probability theorem or independent review is claimed. The count law
extends only to times below roughly `1.79248*s`, still short of the
existing endpoint descent certificate near `5*s`. Neither individual
counterexample type is excluded, and the full Collatz goal remains open.

The [conditioned Fourier obstruction](docs/CONDITIONAL-FOURIER-OBSTRUCTION.md)
then tests whether primitive-character decay could bypass the failure
of ternary smoothing. For `n>=16`, `128*k<=n-1`, choose valuation words
of total `t=n+k`, conditioned on every prefix satisfying `2^A_j<=3^j`.
More than `54034/64000` of the fixed-total words meet this condition.
Their normalized ternary character at the primitive frequency `2^t`
has modulus greater than `22558/27017 > 4/5`. This unconditional written
theorem uses a joint-tail bound for weak compositions and the real
affine numerator, with no analytic mixing premise. At `n=128*k+1`
there are more than `(4/5)*129^k` surviving words, all realized by
distinct positive starts with no descent through the prescribed prefix.
These prefixes may subsequently converge; they are not counterexamples.
Nine new kernel roots check supporting arithmetic. Exact certificates
cover 165,124 words and 1,350 translated actual trajectories. A separate
binary census concerns all actual finite survivors, without asserting
an asymptotic law. The result rules out a normalized estimate uniform
over all primitive ternary frequencies and fixed totals on these
histories. It does not disprove decay when conditioning only on survival,
without fixing the total, or rule out a frequency estimate adapted to
binary residues. It does not close either part of the Collatz conjecture.

The [coefficient-stopping certificate](docs/COEFFICIENT-STOPPING.md)
now removes the distinction between actual and coefficient survival
through 19,456 shortcut steps for **every** positive start above one.
At a first coefficient drop, prefix survival bounds the additive
numerator by `3*B <= j*3^j`; a failure of actual descent therefore
forces `x <= j*3^j/(3*(2^t-3^j))`. The maximum integer cutoff through
19,456 is 13,814,799. Seventeen generic kernel roots prove the reduction
and checker soundness; two native finite certificates check the cutoff
and every start from 2 through that bound. The instantiated universal
theorems retain those native dependencies. Independent Python replay
covers 13,814,798 starts and 48,233,504 shortcut steps, with no
coefficient/actual disagreement. The exact binomial tail gives a written
natural-density upper bound below `10^-295` for no descent by that
horizon; a positive density bound cannot exclude an individual orbit.

At an arbitrary horizon `s`, any discrepancy before first descent lies
below the computable cutoff `K_s`. On starts `2 <= x < 2^s`, the uniform
actual-survivor and coefficient-survivor laws consequently differ in
total variation by at most `K_s/|G_s|`. Combining the project's local
written logarithm bound with a rotation count gives the written error
`O(s^(67/10)*2^(-h*s))`, where `h` is binary entropy at `log_3(2)`.
This comparison passes to every future parity block, but supplies no
fairness or independence for that block. No theorem forces every
individual orbit to have a coefficient drop, and Collatz remains open.

The [central-moment barrier](docs/CENTRAL-MOMENT-BARRIER.md) now
settles one limitation of the
[fixed-total collision transfer](docs/POWER-SAVING-DESCENT.md).
For the central mark with n odd gaps and total 2n, let P_n(A) be
the unnormalized probability of hitting an arbitrary set A of odd
targets below twice 3^n, and let delta=|A|/3^n. The existing bound
has exponent 1/2. The new written theorem proves that any uniform
bound P_n(A) <= K_n*delta^eta with 1/2<eta<1 requires
K_n >= C_eta*exp(c_eta*n)/n. Bounded-gap higher moments grow
exponentially; embedding their prefixes in a central-total word
costs exp(-O(m^2/n))/n, which preserves that growth for small
positive m/n. Level-set integration then forces the lower bound.
It already fails with eta=3/5 and K_n=n at n=150,999,040.
The target set at that depth is proved to exist in the written
argument, not enumerated. Ten supporting arithmetic results are
kernel checked, with no native evaluation. Exact finite checks
include 33,097 central words replayed under the actual map and
9,840 bounded-gap words. This rules out a generic improvement of
the transfer exponent; it leaves open bounds using the structure
of actual survivor sets. It does not establish individual descent
or resolve Collatz.

The current [power-saving argument](docs/POWER-SAVING-DESCENT.md)
uses first passages instead of unrestricted fixed-time images.
It reaches a polylogarithmic threshold for almost all starts by
comparing every stage directly with the original source block.
The new [record-minimum refinement](docs/RECORD-MINIMUM-DESCENT.md)
extends the transfer to every allowed horizon and improves the
exceptional count to O(X*(log X)^2*H^(-r)), where
r=2*zeta^2*log_2(e) and 0<zeta<1/log_2(3)-1/2.
Before a first passage, states are distinct; sorting its k odd
inputs above h bounds their exact distortion product by 1+k/(3h).
Summing the geometric sequence of possible odd-count scales gives
a target-density cost at most 2*N^2 for any time limit N, even N>h.
The strictly decreasing stage heights then make the error probabilities
sum as a geometric tail, removing the previous extra factor log X.

Consequently, for every A>0 and C>(A+2)/r, all but
O(X/(log X)^A) starts reach below (log_2 x)^C within O(log x)
shortcut steps. Twenty-one supporting arithmetic roots are kernel
checked, without native evaluation. Independent finite checks include
425,984 actual start/threshold pairs and 15,272,679 shortcut steps,
with tests specifically covering horizons above their thresholds.
The interval counting, probability assembly and asymptotic theorem
remain written and independently unreviewed. At a fixed threshold
the bound eventually exceeds X; it does not force the minimum to
equal one or rule out every individual exceptional orbit.

The [uniform minimum bootstrap](docs/UNIFORM-MINIMUM-BOOTSTRAP.md)
combines that finite-range count with the project's WRITTEN
natural-density passage stability. If its error is O((log Y)^(-c)),
the resulting WRITTEN bound is E(X,H) <= K*X*H^(-rho), uniformly
in both variables, with rho=r*c/(2+c)>0. Choosing the base scale
Y=exp(H^(r/(2+c))) balances the finite-range error against the
summed stability errors. It also gives bounded positive moments
of orbit minima for exponents below rho.

Eleven new supporting rational statements are kernel checked;
7,695 exact recurrence checks, 80 rate balances, 1,360 optimality
comparisons and 1,200 integer-power balances passed. These do not
formalize the analytic passage law. A related external uniform
power-bound source was reviewed at a pinned commit, without
replaying its Lean build. Its explicit recursion and conversion
would give rho=r/81 if adopted; that numerical rate is a separate
conditional calculation. The uniform tail still permits positive
mass at an unknown larger minimum, so p_1=1 and Collatz remain open.

The [fixed-total energy refinement](docs/CENTRAL-BRIDGE-DENSITY.md)
keeps the valuation total in the earlier fibre-rank calculation.
Its exact generating function expresses the coefficient as
`H_n(t)=D_n(t)+2*G_n(t)-V_n(t)`, where G and V are two
negative-binomial probability masses and D is their cumulative
difference. Since D<=1, G<=1 and V>=0, every unnormalized
fixed-total collision energy is at most 3. This WRITTEN finite
counting argument needs no mixing and improves the square-root
transfer coefficient from sqrt(1+2*n/3) to sqrt(3).

For the central total A_n=2*n, conditioning changes any prefix of
length at most n/2 by a likelihood ratio at most four. A binary
sampling coupling bounds its total-variation change by
`8*m^2/(2*n-1)+5*(81/128)^m`. Under the existing WRITTEN joint
fine-scale mixing premise, these comparisons and interpolation
give central-density convergence in every Lp, 1<=p<2, at every
rate n^(-beta) with beta<(2-p)/p. The corresponding arbitrary-target
transfer is `P_n(A)<=C_eta*p_n*delta^eta`, 0<eta<1/2, with a
constant cost after division by the central mark mass p_n.
The first ternary digit has mass `1/3+4/(27*n)+O(n^-2)` on class
one, so the unconditioned all-orders convergence rate cannot be
carried over unchanged. Failure of strong L2 bounds does not
decide the endpoint weak L2 estimate.

Seventeen supporting arithmetic roots are kernel checked, without
native evaluation. Independent exact checks include 262,143 words
over all totals through 18, 171 coefficient identities, 146,253
fibre-rank comparisons, and 1,830,270 central words through depth 12.
The generating-function identification, probability coupling and
analytic conclusions remain written; the two mixing inputs are
not established by these computations. None of these estimates
controls conditioning on survival, forces minimum one, or resolves
Collatz.

The [record-correction refinement](docs/RECORD-CORRECTION-TAIL.md)
uses the structure of actual minima. Read the chronological gaps backward:
every prefix multiplier `L_j=3^j/2^A_j` is at most one at a record.
For independent geometric gaps, kill the multiplier process at its first
value above one. The function `1+sqrt(L)` gives the WRITTEN bound
`E[exp(C_n/24)*1_(record coefficient constraint)]<=2`, where
`C_n=(L_1+...+L_n)/3` is the real additive correction.
The exact contraction budget is `73*35 < 71*36`.

Together with numerator injection, this bounds each unnormalized
fixed-total record density in every finite Lp, uniformly in depth,
and gives target transfer `delta*(2+24*log(2/delta))` without mixing.
Weighted summation over totals gives polynomial Lp bounds of every
order. Tao's existing L1 mixing then gives a restricted limiting
density in every finite Lp. Under the additional WRITTEN joint
premise (J), the central-total record densities converge to that
limit at every rate `n^(-beta)`, `beta<1/p`.

An integer margin test connects the coefficient constraint back to
strict actual records. If the canonical endpoint exceeds `2*n*3^m`
and all reversed prefix multipliers after m are at most one half,
the coefficient record is an actual record. The two excluded events
have rapidly vanishing mass under the stated analytic inputs. Hence
the actual central-record transfer is `C_eta*p_n*delta^eta` for every
`0<eta<1`. The unrestricted square-root obstruction is unchanged;
this improvement relies on retaining the actual record event.

Fifteen supporting kernel roots and independent exact checks passed:
65,535 words through total 16, 524,288 actual suffix identities,
36,134 nonvacuous record-margin tests, and moment recurrences through
depth 128 and total 256. Of the enumerated words, 20,219 satisfy the
coefficient constraint and 20,130 give strict actual records. The
89 differences are retained, not silently identified. Probability,
mixing and limit arguments remain written. Bounds on record endpoints
do not force the next record, sum over arbitrarily late passage times,
or establish individual convergence.

The [next-record waiting law](docs/RECORD-WAITING-LAW.md) now uses
that fine-scale information to control continuation after an actual
record. Within each coarse ternary residue, the uniform fine lift is
an arithmetic progression. Counting it modulo a binary power shows
that a linear block of future parities is asymptotically fair, jointly
with the coarse endpoint address, even after retaining the record
event. The whole earlier word still determines the future, so this
does not supply independence conditional on the full history.

For any actual start y>3^H, kernel arithmetic proves that actual and
coefficient descent agree through H steps. Under an initially odd
fair-parity model, the first coefficient drop tau satisfies
`Pr(tau>8*b)<=(3/4)*(7/9)^b`. Combining the two statements with
the written record-density bounds proves convergence of the entire
next-record waiting distribution, including a possible infinity
atom, at every inverse-power rate in the depth n. The central integer
populations require Tao's input and written premise (J); the separate
independent-gap population requires Tao alone.

Every fixed moment truncated at clock n consequently converges to
the comparison moment. Exact finite counts and the written geometric
tail give `5.98530370437<E[tau]<5.98530370438` shortcut steps for the
comparison mean. Finiteness of the untruncated actual mean is not
proved. A tiny infinity atom is compatible with all these estimates.

The new verification passed 12 kernel roots, 32,768 independent
binary-word checks, and exact model recurrences through clock 1024.
Replay of 1,830,269 central words found 633,211 strict record words;
160 joint continuation-transfer and 40 censored waiting-transfer
inequalities passed. Further checks cover 5,120 large starts and
126,976 prefixes. Nonentry at a finite cutoff is recorded as censored.
The probability limits remain written, and no next record is forced
for every individual exceptional start.

The [joint record-renewal extension](docs/RECORD-RENEWAL.md) uses a
single shared future parity block to control successive records.
If y>3^H, every suffix state satisfies T^s(y)>3^(H-s). The earlier
descent comparison therefore preserves every pairwise order through
H, and hence the complete list of strict shortcut records, including
even record states. These statements and equality of the finite
record-list programs are kernel checked.

In the comparison process, the first waiting law is tau; subsequent
waits are independent with law nu=(delta_1+law(tau))/2. Their mean
is between 3.492651852185 and 3.492651852190. A written cylinder
factorization proves the renewal law. Exact counts through clock
1024 and a written geometric remainder give
`E[(257/256)^tau]<41/40` and
`Pr(first 4*b+1 comparison records take more than 15*b steps)
 <=(41/40)*(999/1000)^b`.

Combining this with the preceding fine-scale bounds controls the
joint law of `4*floor(n/16)+1` actual record waits, together with
the current coarse ternary address, at every inverse-power rate.
The central population retains Tao and written premise (J); the
independent-gap population retains Tao alone. A general written
range covers any number lambda*n with lambda<1/E[nu], approximately
0.2863154. The same joint approximation permits conditioning on
observed record histories of probability at least n^(-B), with
error at most twice the original error divided by that probability.
This does not retain the full original word or supply a fresh block
after the initial linear window. Individual infinity atoms remain
possible under the estimates.

Verification passed 21 new kernel roots, 34,944 complete binary words,
24 joint product laws with 6,425 exact tuple cells, and 2,825,216
pairwise order checks on 1,280 large actual sources. Replay of 125,475
central words supplied 144 joint-transfer checks and 167,052
nonvacuous record-vector agreements. The probability factorization,
infinite remainder and asymptotic statements remain written.

The [stationary odd-record law](docs/RECORD-STATIONARITY.md) gives
a partial answer to the restart question. On an infinite reversed
coefficient-record word, its multipliers tend to zero and have a
unique largest member. Splitting there yields a reversed first-descent
block and a tail with the original record constraint. The resulting
WRITTEN measure identity makes the normalized restricted ternary
law stationary for independent first odd-record affine blocks.

The finite split also gives a renewal recurrence for record masses.
Its written generating-function limit identifies
`q_infinity=1/E[K]=2/(1+E[tau])`, with the rigorous written enclosure
`0.2863153965297<q_infinity<0.2863153965302`. This is a coefficient
record probability, not a probability of Collatz convergence.
Each block gains at least one ternary digit of contraction. Coupling
the same blocks therefore erases any initial residue modulo 3^m
after m blocks, proving uniqueness of the stationary ternary law.

For actual populations, retain the current initial coarse address
and use one shared parity block. With b=floor(n/16), the endpoint
of the 2*b-th subsequent strict ODD record, modulo 3^(2*b), is
independent of that initial address up to every inverse-power error
and has the stationary residue law. This WRITTEN deduction uses
Tao, plus written premise (J) for the central population. Cemetery
marks for absent records remain in the actual law.

The full endpoint distribution has a different behavior. After j
additional odd steps ending at a new record, its support still lies
below 2*3^n. At the extended word depth n+j, its normalized squared
L2 norm is therefore at least 3^j. The TV distance to a fresh
canonical record law tends to one as j grows, under the preceding
density dependencies. Coarse stationarity thus does not supply the
missing control at the shrinking real height.

Verification passed 14 supporting kernel roots, 65,535 words and
20,219 maximum splits, including the total-retaining residue renewal
identity. A finite kernel modulo 27 has exactly identical rows after
three blocks; its truncation error is retained. An independent
depth-256 record recurrence agrees within that explicit error.
Replay covers 125,475 central words, 21 nonempty continued populations
and 63 joint-transfer checks; only two of those finite upper bounds
are below one. Infinite measure identities and the asymptotic
conclusions remain written, and Collatz remains unresolved.

The [joint height transport](docs/RECORD-HEIGHT-TRANSPORT.md) keeps
real height in this comparison. Within each lifted coarse class,
write its progression index as k=r+M*h, where M=2^H. Conditional
on r, a uniform point in the h-th quantile interval gives a real
uniform variable U independent of the future fair parity word.
Its distance from the original normalized height is at most
`(2^H+1)/3^(n-m)`, outside the existing fine-scale and progression
coupling errors. The natural-number quantile inequalities are
kernel checked; the probability coupling is written.

At a subsequent odd record, retain the entire sequence of record
blocks and its multiplier Lambda=3^K/2^A. The exact affine identity
and record-correction bound control
`V=Y_record/(2*3^n*Lambda)` by U, with additional error at most
`H*2^H/(6*3^n)`. Physical normalized height instead approaches
Lambda*U. Binning V into J intervals costs at most twice J+1 times
the height error. For b=floor(n/16), r=m=2*b, H=15*b and J=2^(2*b),
the joint law of initial coarse address, binned V and final coarse
residue approaches the product of the current initial marginal,
uniform bins and the stationary record residue law at every
inverse-power rate. This uses the same Tao input, plus written
premise (J) for the central population.

Exact independence of the physical scale and final residue fails:
the scale (3/4)^r forces all r blocks to equal (2), an event of
probability 4^(-r) with final residue one modulo three. The stationary
residue-two mass is at least 1/8, so the TV distance from independent
scale and residue is at least 4^(-r)/8. This is compatible with
all inverse-power approximation when r grows linearly. Restricting
the new physical height still requires the joint scale/residue
model; a fresh full canonical population and an unlimited sequence
of new parity windows are not obtained.
A separate exact example shows that the first-record maps for
words (2) and (1,4) have images of [0,1) times Z_3 overlapping in
product volume 1/48. Equality of block probability and product
Jacobian alone does not prove disjoint images or a joint density.
The reviewed rational self-affine tile literature is context only.

Verification passed ten supporting kernel roots, 280,041 quantile
parameter cases, 862,848 rational quantile endpoints and 1,440
exact progression/bin laws. Replay covers 1,024 large starts and
4,601 odd records, plus 125,475 central words supplying 189 joint
transport inequalities. Only five actual-population upper bounds
are below one. A further 65,535 words check the unique scale witness
for up to eight records. Missing records are censored, all analytic limits
remain written, and individual convergence remains unresolved.

The [record-scale mixing theorem](docs/RECORD-SCALE-MIXING.md)
quantifies the remaining dependence. If K is the odd count of a
first odd-record block, its first coefficient-drop clock is the
unique h_K with `2^(h_K-1)<3^K<2^h_K`. Its total clock is h_K+G,
where G is an independent geometric variable of mean one, also
independent of the preceding block shape. The centered mark
D=A-2*K is a stopped fair-sign sum. Finite binary stopping trees
satisfy `E[D]=0` and `E[D^2]=E[A]`; the written infinite limit gives
`Var(D)=E[A]<7`.

The geometric clocks smooth integer shifts in A, while an explicit
mixture of the K=1 and K=2 blocks smooths shifts in K. Replacing
the last m block marks by an independent copy, while retaining their
residue, yields a WRITTEN TV bound `18*sqrt(m/(r-m+1))` after r>m
records. It applies to the accumulated scale and to that scale
times an independent uniform real height. Exact shape and fair-bit
recurrences through first-drop clock 512, with a written geometric
remainder, give `Var(K)<29` and strictly negative covariances of
both D and K with the indicator of final residue one modulo three.

Those covariances prevent a faster product approximation. A written
characteristic-function calculation proves that at any fixed
positive ternary depth, the scale/residue and physical-height/residue
TV distances are both of order `r^(-1/2)`. This strengthens the
previous exponentially small dependence witness. The lower rate
is proved analytically using certified covariance signs; it is not
extrapolated from finite numerical data.

For actual populations take b=floor(n/16), r=b records, clock H=8*b,
initial lift depth floor(sqrt(b)), and 2^(8*b) physical-height bins.
The comparison with the correlated model has all inverse-power
errors under the preceding Tao input, plus written (J) for the
central law. The model square-root upper and lower rates therefore
transfer to fixed-depth residues in the actual binned law. At a
final depth of order sqrt(n), the upper error is O(n^(-1/4)); selecting
a physical-height event of probability at least n^(-beta) preserves
coarse residue convergence for beta<1/4. The bins still contain
many integers in every controlled residue class. No fresh canonical
law or arbitrary future parity window is supplied.

Verification passed twelve supporting kernel roots, 323 independent
shape/bit probability matches, 131,070 stopped fair words, 119
negative-binomial translation checks and 65,535 valuation words.
Exact convolutions retain their missing mass and give five positive
full-model dependence lower bounds. Separate physical-height
transfer checks replay 88,533 uniform odd sources and 166,471 odd
records; all 126 inequalities passed, with 18 upper bounds below
one. These finite sources are complete odd intervals, distinct from
the canonical word populations in the written asymptotic theorem.
All infinite probability arguments remain written. Collatz remains
unresolved.

The [descending tilt obstruction](docs/RECORD-TILT-SINGULARITY.md)
shows why retaining clock and odd count cannot supply uniform
fine-digit control over every history. Take independent positive
gaps with probabilities `(5/8)*(3/8)^(a-1)`. Their mean logarithmic
coefficient drift is strictly negative, so the first-record blocks
descend and define a normalized stationary ternary law. Yet this
law is singular. At depth n=8*b, words of total at most 13*b cover
all but `512*alpha^b` of its mass with Haar mass at most `beta^b`,
where `alpha<399/400` and `beta<9/10`. Both estimates are proved
by written geometric-moment and counting arguments, with kernel
constants. No Tao mixing theorem or premise (J) is used.

Numerator injectivity and the record correction give a new bound
on each endpoint atom. Summing over all totals bounds its
unnormalized coefficient-record mass by
`(8/5+8*n/3)*(75/512)^(n/2)`. This makes the discrepancy between
coefficient records and actual canonical integer records
exponentially small. At the explicit word depth n=2^20, the actual
record event has probability greater than 1/1024 and its endpoint
law has TV greater than `1-2^-400` from the uniform lift of its own
coarse law at depth 8192. This is a written finite-parameter
theorem with checked constants, not an enumeration of that
population. The sources carry the specified biased word weights;
they are not uniformly sampled from a fixed integer interval.

For r independent first-record blocks, conditioning on total
clock A and odd count K cancels the word weights. The conditional
tuple law is exactly the same under the fair and biased models.
Stationarity and convexity therefore locate mark fibres with
nearly maximal fine-lift failure in a set of asymptotically full
biased probability. These include the region `5*K>=3*A`, whose
fair probability is at most `(1024/1125)^(2*r/5)`. Thus uniform
normalized mixing over all retained histories is false. The
conclusion does not contradict unnormalized all-orders estimates,
which can absorb exponentially rare events, or establish any
nonconvergent actual orbit.

Verification passed eighteen supporting kernel roots and audited
the reused numerator injection and record-margin roots. Exact
replay covers 65,535 positive words, including 20,130 actual
records, plus 155,763 margin checks, 64 binomial cover identities
and 135 conditional mark fibres with 1,801 residue cells.
Independent block-count convolutions agree in 213 cells.
Singularity, stopping limits and the complete explicit-depth
probability theorem remain written. Typical fair-mark control
and a pointwise route to convergence remain open.

The [fair record-transfer theorem](docs/RECORD-FAIR-TRANSFER.md)
removes mixing assumptions from the coefficient/actual record
comparison. At fixed total t, the mass of one coefficient-record
endpoint is at most `2^(-t)+n/(3*3^n)`. Summing through t=4*n
and bounding the omitted geometric clock tail gives an exponential
bound for small endpoints. The existing affine margin then proves,
with b=floor(n/36), discrepancy at most `2*(n+1)^3*(3/8)^b` in
the fair law and `4*(n+1)^3*(3/8)^b` in the central law, for n>=36.
The normalized fair actual endpoint law is within
`12*(n+1)^3*(3/8)^b` of the stationary record law modulo 3^n.
At n=4608 this is less than `2^-128`, by checked constants and
a written probability argument; that population is not enumerated.
This compares with the stationary law's own finite projection,
without asserting a uniform lift from a coarse address.

The central record probability has a more precise correction.
Let T be the first failure of the reversed coefficient constraint.
At a finite exit j the last gap is one and its total is necessarily
H_j=floor(j*log_2(3)). If b_j counts these exit words, then
u_j=b_j*2^(-H_j) is at most `(35/36)^j`. Expanding the exact
central prefix likelihood gives
`P(E_n | A_n=2*n)=q_infinity+c/n+O(n^(-2))`, where
`c=sum_j u_j*((2*j-H_j)^2+3*(2*j-H_j)-2*j)/4` is positive.
Two independent exact recurrences and geometric remainders enclose
it between 0.6789045671350545 and 0.6789045671350547. They also
sharpen q_infinity to the interval
(0.2863153965300013, 0.2863153965300015).
This is a correction to the record event's probability before
normalization. It does not itself bound the distance between two
endpoint laws after both are conditioned on their record events.

Verification passed nineteen supporting kernel roots and three
reused injection, rank and margin roots. Independent gap and binary
recurrences agree through 2,048 first-exit odd counts, at shortcut
clock 3,246. Direct central counts agree with exit decomposition
for all n<=256. Exact checks include 573 likelihood remainders,
192 finite martingale identities, 65,535 canonical word replays
and 155,763 record margins. No external mixing or local limit
theorem is used. The probability assembly and asymptotic limits
remain written; exceptional individual orbits remain uncontrolled.

The [central residue-response theorem](docs/RECORD-RESIDUE-RESPONSE.md)
extends this to endpoint laws. A negative-binomial peak bound improves
the central/fair prefix TV estimate to `(m+1)/(2*(n-m-1))`.
Combining it with first-exit decomposition and the certified moment
`sum j^2*P(T=j)<13` gives central actual/stationary residue TV
`O((m+1)/n)`, uniformly for every m=o(n). No Tao or joint-mixing
assumption is used. One explicit bound is below 1/8 at n=4608,
m=64; its constants are checked without enumerating that population.
The comparison is with the stationary law's own projection, and
does not assert uniformity of the remaining fine digits.

For each fixed depth m, the normalized actual law has a written
expansion `sigma_m+Gamma_m/n+O_m(n^(-2))` in total variation.
The signed correction is formed from a prefix score and an absolutely
convergent first-exit series. It has total mass zero and is consistent
under projection. At residue one modulo three, its coefficient is
between 0.0324829733946 and 0.0324829733948. Thus the `1/n` rate
survives normalization by the record probability and is sharp.
Modulo nine the leading TV coefficient is about 0.2769967137275.

A [follow-up note](docs/RECORD-RESIDUE-SECOND-ORDER.md) proves, in writing,
that the remainder of this expansion is `O((m^2+1)/n^2)` uniformly for
`m<=n^(1-delta)`. It is therefore `o(1/n)` for every `m=o(n^(1/2))`,
improving the earlier range `m=o(n^(1/4))`. The proof averages an exact
product form of the prefix likelihood over the prefix law instead of taking
its worst case. An independent model referee found no mathematical error.
Its paired Python and Rust verifiers use only integer arithmetic and agree
byte for byte. This refines only the canonical word populations; it does
not reach integer-scale depth or control any individual orbit.

The correction is not just a small change of geometric gap bias.
Let sigma_p be the stationary record law for gaps of weights
`p*(1-p)^(a-1)`. Explicit derivative bounds near p=1/2 and two
residue coordinates show that every sequence p_n approaching 1/2
satisfies `liminf n*TV(actual_central_mod9,sigma_p_n_mod9)>=1/256`.
The prefix-conditioning correction contains a second derivative
with respect to p, which cannot be absorbed by a single bias shift.
A richer conditional law remains possible.

Verification passed twenty-one supporting kernel roots and three
reused roots. Two independent recurrences agree in 18,432 residue
cells through 2,048 exit lengths. Exact central vectors agree in
256 cases; 31 prefix TV bounds, 254 exit-likelihood estimates and
128 general likelihood remainders passed. Canonical replay again
covers 65,535 words, with 20,130 actual records. All infinite tails,
measure derivatives and asymptotic probability statements remain
written. No individual positive orbit is forced to converge.

The question left open by the conditional Fourier obstruction, whether the
binary continuation of coefficient survivors mixes, now has
[an exact reformulation and certified finite answers](docs/SURVIVOR-BINARY-CONTINUATION.md).
For a parity word `w` of length `t` with ones at positions `tau_i`, the
2-adic integer `X_w=-sum_i 2^(tau_i)/3^(i+1)` has parity sequence `w`
followed by zeros. The next `L` parities of the least start of a survivor
class are therefore a fixed bijective image of bits `t` to `t+L-1` of `X_w`,
and fairness of the continuation is equidistribution of the points
`X_w/2^(t+L)` in `[0,1)`. Their Fourier coefficients are sums over lattice
paths whose phases are read from the binary digits of `h*3^(-n)`. They
satisfy a two-term recursion in time and odd count, and by a reciprocity
identity they are Tao-type characteristic functions at the ternary
frequencies `h*2^(-L) mod 3^k`.

A native Rust verifier evaluates the recursion in fixed point with exact
integer error bounds. For `h` in `{1,3,5,7}` and `t=64,...,2048` it
certifies `2^(-t/2-5) < |S_t(h;1)| < 2^(-t/2+14)`. At `t=2048` there are
about `2^1932` survivors, and the coefficient is about `2^-47` times the
inverse square root of that number. Given the Erdos-Turan inequality, the
next parity of survivors of length 400 is fair within `6/16384+2^-33`, each
of the sixteen four-step continuations is within the same bound of `1/16`,
and the number of starts below `2^400` that survive eight further steps is
known to within ten percent. An exact rational evaluation of a splitting
inequality alone certifies decay at rate about `2^(-0.04t)` through
`t=1024`.

The written part explains the mechanism and its limit. Tao's pair splitting
survives survival conditioning, because an odd-indexed site is conditionally
uniform on an interval. A local factor gains where the binary digits
of `h*3^(-n)` change. Runs of equal digits form triangles of slope
`log_2 3`, and the survivor walk moves parallel to them, so survival
conditioning is the critical case of Tao's transversal argument. An
exponential rate at every length needs Diophantine control of digit runs
and is not proved.

One unconditional statement is proved in writing. Splitting a word of
length `t` into a prefix and a suffix of length about `log_2 t` writes the
coefficient as a sum over prefix classes `k'` of suffix sums at the
frequencies `h*3^(-k') mod 2^(l+L)`. Parseval bounds a suffix sum at all
but a few frequencies, there are only polynomially many suffix sets, and
those frequencies are distinct for distinct `k'`. Hence
`sum_{T<=t<2T} |S_t(h;L)|^2` is at most a power of `log T` times
`T^(1-0.95)`, with explicit constants. In mean square over lengths the
parity bias of survivors is therefore at most `T^(-0.95+o(1))`, so the next
step of survivors is asymptotically fair for all lengths outside a set of
density zero. The bound is vacuous below about `t=2^50`, far beyond the
certified computations, and says nothing about an individual length. Even
the conjectured decay could not control more than about
`0.95t` continuation bits, far short of the roughly `19t` steps that the
density heuristic requires, and the coefficients for `3x-1` are complex
conjugates. No individual orbit is controlled.

The beyond-horizon count now has
[a second-moment criterion and exhaustive finite evidence](docs/SURVIVOR-COLLISION-CRITERION.md).
Let `M(t,L)` be the number of starts below `2^t` whose parity word of length
`t+L` is a coefficient survivor. The residue sieve gives only the survivor
count, about `2^(0.95t)`, for every `L`. By Cauchy-Schwarz, `M(t,L)` is at
most the sum over classes of `sqrt(|A|*C)`, where `|A|` is the number of
admissible continuations and `C` is the number of ordered pairs of
survivors of the class whose images after `t` steps agree modulo `2^L`. If
`C` is within a factor `P` of the random value `n^2/2^L+n`, then at
`L=floor(0.95t)` the count is at most `sqrt(P)(3+2 sqrt t) 2^(0.9262t)`.
That would lower the classical exponent for integers with no descent. The
hypothesis is not proved.

The structure behind it is exact. The image of a survivor is its start
rescaled by `3^k/2^t`, up to fewer than `k/3` units. Two words of a class
with longest common prefix `p` collide modulo `2^L` exactly when
`2^(t-p+L)` divides `3^k*delta-q`, where `delta` is the difference of the
starts divided by `2^p` and `q` is the difference of the offsets of the
remaining letters. Equivalently an integer multiple of `3^-k` has `L` equal
binary digits at the depth where the words first differ. Two words that
share a suffix containing all but `log_3 2^(L-1)` of the ones collide only
if their images are equal, so such pairs contribute at most `ceil(k/3)-1`
times the class size, without any digit information. The unconditional
collision bound, class size times `ceil(k/3) ceil(3^k/2^L)`, gives nothing
below the sieve bound when inserted in the criterion. A heuristic
refinement that also uses three-adic residues, in the range where they are
independent of the residue modulo `2^L`, returns exactly the sieve
exponent for every `L`: counting with two-adic and three-adic conditions
separately stops where their moduli multiply to `3^k`.

A native Rust verifier enumerates every survivor of every length from 20
to 36, the last with 527,682,754 words, and computes the collision count
of every class modulo every power of two. The ratio to the random value is
at most `1.2308` over all classes, the maximum occurring in a class of 23
words, and at most `1.0025` in the classes that carry a tenth of the
survivors from length 27 on. The deviations are structural rather than
sampling noise, and close to `3^k` distinct images collide far less often
than random residues. Following every survivor to its exit gives the exact
`M(t,L)`. At length 36 it agrees with the density prediction
`#G_(36+L)/2^L` within `0.11` percent for the tabulated `L` through 96,
and at `L=34` the two numbers are 72,264,023 and 72,265,017. With the
exact collision counts the criterion gives 262,750,387 at `L=23`, half of
the survivor count, against 132,094,330 true survivors. Under the
hypothesis with `P=1` the criterion would give `95.5` bits below the
survivor count at length 4096 and `L=3686`; these rows are conditional.

The hypothesis is not a soft property of the affine branches. Put the
problem in the family `n -> n/2, (3n-D)/2` over odd constants `D`, where
`D=-1` is `3x+1`. The sieve bound is the same for every `D`. For
`D=3^k-2^t`, every survivor word `w` of length `t` with `k` ones is the
parity word, repeated, of the periodic point `c_w`. These points lie below
`t*2^t`, there are at least `binom(t,k)/t` of them, their coefficients
stay above one for ever, and two of them agree modulo `2^L` exactly when
their words share `L` letters. For `D=3^k`, every survivor word `w` of
length `s` with `k` ones takes the start `2^s+c_w` to the fixed point
`3^k` along that word. So for these constants the sieve exponent is
attained and the analogue of the hypothesis fails by an exponential
factor: at `D=3^12`, two thirds of the survivor classes modulo `2^22` have
a least start that survives 4000 further steps. The fibre bound and the
divisibility criterion hold for the constants `3^k-2^t` up to factors of
order `k`, so they cannot imply the hypothesis. A proof for `3x+1` must
use a property of the constant `1` that `3^k-2^t` and `3^k` lack.

Across the family the density prediction is nevertheless the rule. The
mean of the survivor count over all odd constants modulo `2^(t+L)` is
exactly `#G_(t+L)/2^L`, and in four enumerated cases its variance equals
that of independent indicators to within one percent. Two written
theorems keep the mean under control on a much shorter range. If
`2^(gamma*e) #G_(t+L) >= 11*2^(L+gamma*t)` and `e<=t`, the mean over the
odd constants `0<D<2^(L+e)`, of either sign, is at most
`24 #G_(t+L)/2^L`. Without that condition the mean differs from
`#G_(t+L)/2^L` by at most the relative error `87 rho^(1/(1+gamma))`, with
`rho = 10.4*2^(L+gamma*t)/(2^(gamma*e) #G_(t+L))`, so it is asymptotic to
the density prediction once the range exceeds `2^(L/gamma)` by a suitable
power of `t`. The proofs count lattice points `(n,D)` with
`n+xD=0 mod 2^(t+L)` for each survivor residue `x`, and use the sieve
bound to count the survivor classes that are two-adically close to a
fraction of small height. The range lies below `2^t` when
`L<=gamma*t-C*log t`. So for each large `t`, all but a proportion `1/t`
of the constants in that range have at most
`2^((gamma-(1-gamma)c)t+O(log t))` starts below `2^t` that survive
`(1+c)t` steps. These are averages: the exceptional set depends on `t`,
nothing follows for a particular constant, and the constant of the
conjecture remains open.

The collision counts themselves can be compared across constants. The
images under `3x-D` and `3x+D` are reflections of each other, so their
collision counts are equal, and for every odd `D` the count lies within
the factor `|D|` of the count for `3x+1`. So the collision hypothesis is
one statement about all bounded constants, it does not separate `3x+1`
from `3x-1`, and a constant for which it fails by a factor `F` must be at
least `F/P`. For the constants `3^k-2^t` of either sign the collisions
are forced: when `3^k<2^t` the words of length `t-1` give periodic points
of `3x+(2^t-3^k)`, which are not survivors but collide in the same way.
So the bound of the hypothesis in the lowest class, at the largest power
of two not above the class size, implies
`|3^k-2^t| >= 2^(0.0475t)/(6 t^1.11 P)` for all `k` and `t>=9`, and the
hypothesis as stated at `L=floor(0.95t)` implies the same with
`48 t^3.11 P`. That inequality is true and more is known, since
`|3^k-2^t| >= 2^k ||(3/2)^k||`; the proofs use Diophantine approximation
(linear forms in logarithms, Pade approximation, or Ridout's theorem). A
proof of the collision hypothesis would therefore yield an exponential
lower bound for `|3^k-2^t|` by a different kind of argument. This is an
implication, not evidence against the hypothesis.

The evidence stops at length 36, and even the hypothesis would only lower
an exponent. No individual orbit is controlled, and the argument does not
separate `3x+1` from `3x-1`.

The beyond-horizon count `M(t,L)` now has
[a theorem for almost every length](docs/SURVIVOR-COUNT-MOST-LENGTHS.md).
The averaging argument of the continuation note works class by class: on
average over `T<=t<2T`, the Fourier coefficients of the continuation of
single survivor classes are at most `T^(-gamma+o(1))*2^L` in mean square,
with `gamma=0.94995...`. Smoothing the admissible blocks at the scale of
`r` more binary digits costs only the starts that lie within `2^(t-r-1)`
of an end of `[0,2^t)`, and those are determined by a shorter survivor
prefix, so they number at most `2#G_t/#G_(r+1)`. With these two facts the
relative deviation of `M(t,L)` from the density prediction `#G_(t+L)/2^L`
has mean square over the window at most an explicit expression. Hence for
every `c<0.4517` all lengths outside a set with `O(X^(1-kappa))` elements
below `X` satisfy `M(t,L)=(1+O(t^-kappa))#G_(t+L)/2^L` for every
`1<=L<=c log2 t`. For those lengths this is a lower bound of the true
order, `M(t,L)>=(1-o(1))#G_t#G_L/2^L`, where the residue sieve gives only
the upper bound `#G_t`. The constant `0.4517` is where the smoothing cost,
`2^(L+r)` frequencies, balances the boundary loss.

A native Rust verifier computes `M(t,L)` exactly for `16<=t<=36` and
`L<=8` by following every survivor; in all 168 cases the deviation from
the prediction is less than `0.85` times its square root. It checks the
deterministic steps of the proof in exact arithmetic at twelve small
cases, and evaluates the bound of the theorem exactly: for `L=1` and
`T=2^j` it is above one for `j<=42` and below one for every `43<=j<=400`.
An independent model referee re-derived the proofs, together with the
lemmas of the continuation note that they use, checked them by brute force
at small sizes, and found no error or gap; its minor findings are fixed.
Nothing is proved for an individual length, the depth is logarithmic while
the collision criterion needs a depth proportional to `t`, the exponent of
the survivor count is not improved, and the statements hold verbatim for
`3x-1`. They count exponentially many starts and cannot see a cycle or a
divergent trajectory.

Decay at every length, not just on average, needs control of long digit
runs of `h*3^(-n)` along the survivor corridor, and
[that half is now written](docs/DIGIT-RUN-LINEAGES.md), qualitatively. A
run `[a,b]` of `h*3^(-n)` is the congruence `3^n q = h mod 2^(b+1)` with
`|q|<=2^a`. It continues into the next column, with the same top and the
number `q/3`, exactly while `3 | q`; the chains of runs obtained this way
are the triangles of the continuation note. After a chain ends, the next
column alternates and the one after has no four equal consecutive digits.
The elementary bound allows a run of length about `n log2 3` in every
column, enough to silence a fixed proportion of the corridor. The p-adic
subspace theorem, applied to the vector `(3^n q, 3^n q-h)` with the places
`infinity, 2, 3`, shows that for every `epsilon>0` only finitely many runs
are longer than `epsilon(n log2 3 + a)` plus a constant, so for all large
`t` no single chain spans more than `epsilon*t` columns of the corridor.
The bound is ineffective. A second elementary fact, that runs of different
chains overlap in depth by at most `log2 3` times their column distance,
holds but is not needed.

A native Rust verifier checks the elementary lemmas for every run of
`h*3^(-n)` with `h` odd and at most 31, `n<=512` and 1024 digits: 4,194,657
runs, 2,799,031 chains and 145,396,995 overlapping pairs from different
chains. Chain lengths are geometric with ratio one third, and the longest
runs have about twenty digits, as for random digits. The other half is
probabilistic and open: the survivor walk must stay away from the barrier,
have two-step gaps with local probabilities bounded below and geometric
tails at typical states, and not linger near the bottom of a chain, and an
argument must combine these into a gain at each chain end with probability
bounded below. Exact path counts at lengths 60 to 300 are consistent with
the first two properties and show how slowly they set in: at length 300
the walk still comes within two positions of the barrier, somewhere in the
middle third, with probability one third. With all of that the
coefficients would tend to zero at every length, without a rate. The
barrier is an irrational line, so the classical reflection and ballot
arguments do not apply directly. No individual orbit is controlled.

The counting obstacle has since been removed:
[a two-sided ballot theorem](docs/SURVIVOR-BALLOT-BOUNDS.md) holds for the
irrational barrier. For a word with `j` ones and total height
`eta = j log2 3 - s > 0`, call a rotation good if it is a survivor. The
heights at the good rotation points increase, by `eta` over one period,
in steps of at most `log2 3 - 1`, and of exactly that size when the two
points are joined by a one. So every word has at least
`eta/(log2 3 - 1)` good rotations and at most that many good rotations
that end in a one, and counting survivors of length `s+1` that end in a
one gives `m C(s,j)/s <= #G_(s,j) <= m C(s,j)/(j+1)` with
`m = floor(eta/(log2 3 - 1)) + 1`. The two sides differ by less than the
factor `log2 3`; the earlier bounds differed by a factor of order `s`.
Class sizes therefore decay geometrically above any class with absolute
constants, and the survivor count is `C(s,kmin)/s` up to a factor below
97. A native Rust verifier checks the theorem for all 737,511 classes up
to length 2000 and the statements about rotations for every word up to
length 22, and an independent model referee found no error. This is
counting; it controls no orbit.

The ballot theorem is the first result of this lane with a kernel proof.
[`lean/SurvivorBallotBounds.lean`](lean/SurvivorBallotBounds.lean) proves
it for every length in core Lean 4, without logarithms: the height
`k*log2(3) - i` of a prefix is replaced by the natural number
`3^k * 2^(N-i)`, so that comparing heights is comparing natural numbers
and an up-step is multiplication by `3/2`. The file proves the cycle
lemma for every word (at least `m` rotations are survivors, and the
number `n` of those ending in a one has `(3/2)^n <= 3^j/2^s`), the double
counting through the fact that a rotation permutes the words of a class,
the bijection "append a one", and the binomial identity, and concludes
`m*C(s,j) <= s*#G(s,j)` and `(j+1)*#G(s,j) <= m*C(s,j)` for the unique
`m` with `(3/2)^(m-1) < 3^j/2^s < (3/2)^m`. It uses no `sorry` and no
native evaluation. An independent model referee compared the Lean
definitions and statements with the note and with its own brute force
and found that the file proves the bounds as described. The file was
then reorganised around one general statement, the cycle lemma for a
periodic walk in natural-number weights with one up-step ratio `p/q` and
period ratio `Q/P`, and the same bounds now also hold in Lean for the
walk read backwards, which is the case of the general-step theorem that
the decay argument uses. A further referee read that version and found
the general lemma and the backwards-walk bounds correctly described. On
top of them the file now proves the two-sided bounds for the completions
of a survivor path (Lemma 6 of the decay note): reading a completion
from its end with the letters exchanged places the number of completions
between two counts for the walk read backwards. A fourth referee found
that this part proves Lemma 6 as described. Finally the file proves the
zero law of the effective note (Lemma 5 there) in integers: the state
with one more one has at most `7 j0 + 6 q + 25` times as many completions
as its neighbour, by sorting completions by their number of leading
ones, bounding the tail with Lemma 6 and two estimates for binomial
coefficients, and summing a geometric series. A fifth referee found
that this part proves Lemma 5 as described, with its own exact count at
every qualifying state of every class of length at most 90. Last, the
file proves the survivor count of every length within a constant factor:
with `K` the least integer with `2^s < 3^K`,
`C(s,K) <= s*#G_s <= 30*C(s,K)` for all `s >= 1`. That is Corollary 4 of
the ballot note with 30 in place of the 97 of the written proof; it has
been read by a sixth referee, who found that it proves the bounds as
described and recomputed them for every length up to 3000. Corollaries 2
and 3 and the version for arbitrary real steps are not formalised.

The Rust verifier runs Lean on the file. Seven referees each built
hostile Lean files; the first passed all the checks of the time, and
after the digest of the file was pinned the later ones passed its other
checks or its checks of the text. So the check is tied to one file and
is described as such: it accepts only the version
whose digest is written in the verifier, applies checks to the text of
the source, compiles a copy followed by its own commands, compares each
statement (also printed with every implicit argument) with the one on
record, allows only the three standard axioms, and has the kernel
evaluate small counts against its own. The referees' hostile files are
kept in `tests/lean-hostile`, and the tests check that each is rejected.
It is not a defence against an arbitrary hostile Lean file, and what the
formal statements mean rests on reading the definitions.

A second, smaller kernel proof covers the first local law of the survivor
walk used in the decay argument below:
[`lean/SurvivorLocalLaw.lean`](lean/SurvivorLocalLaw.lean) proves that
from any state with `n` letters left, `a` of them ones, at least the
proportion `a/n` of the completions begin with a one. The Lean proof is
an induction on the number of letters for two states at the same time,
`a*N(s,k) <= (z+1)*N(s,k+1)`, in place of the injection of the written
proof. Both Lean files are checked through one shared routine,
`src/lean_kernel.rs`.

With those counts the probabilistic half closes, and
[the survivor coefficients tend to zero at every length](docs/SURVIVOR-DECAY-EVERY-LENGTH.md).
The splitting is new: scan a word from the left, and at each position
either reveal one letter or form a pair with the next one and reveal only
how many ones it has, the choice depending on what has been revealed so
far. A pair `01` or `10` can be written either way without affecting any
survival condition except the one between its two letters, so given
everything revealed the orders of these pairs are independent and the
rest of the word is a uniform survivor completion. The two orders put the
same one at two adjacent depths, and their phases cancel by a factor
`2^(-1/2)` exactly when the walk's point is the bottom of a digit run of
`h*3^(-n)`. The rule "pair at run bottoms, otherwise reveal one letter"
moves the point one position at a time, so from one above a bottom a zero
lands on it, and from deeper inside a run the walk stays in the same chain
of runs or lands on a bottom, because after a chain ends the next column
alternates. A stretch inside one chain lasts at most the length of a run,
which the lineage note bounds by `epsilon*t`. The ballot bounds, applied
also to paths read from their end, give the number of survivor
completions from any state up to constants; hence a zero and a one each
have conditional probability bounded below away from the barrier, and
the walk is near the barrier somewhere in the middle third with
probability of order `1/sqrt(t)`. So the number of gains dominates a
binomial variable with about `1/(4 epsilon)` trials, and the coefficients
of the main classes are `o(#G_(t,k))`. Smoothing as before then gives
`M(t,L) ~ #G_(t+L)/2^L` at every length, for each fixed `L`.

The theorem is ineffective, because the bound on digit runs comes from
the subspace theorem; there is no rate and no explicit threshold, and at
length 300 the walk still leaves the bulk in the middle range with
probability about two thirds. A native Rust verifier checks every
counting step on finite ranges and, from the pairing inequality alone,
certifies `|F_(t,k)(h;1)| <= 2^(-55) #G_(t,k)` at `t=800` for the lowest
class and `h=1,3,5`. An independent model referee checked every step,
verified the pairing inequality from the definition by brute force, and
found no error and no substantive gap. The depth is fixed, not proportional to `t`, so the
exponent of the survivor count is unchanged; the statements hold verbatim
for `3x-1`; and no individual orbit is controlled.

The same argument can be made
[effective](docs/SURVIVOR-DECAY-EFFECTIVE.md). The subspace theorem was
used for one thing, to bound the digit runs of `h*3^(-n)` along the
corridor, and it gives no threshold. Yu's theorem on linear forms in
p-adic logarithms bounds the same runs with explicit constants: the run
with bottom `a` in column `n` is the statement that `3^n*q - h` is
divisible by a high power of two for an integer `|q| <= 2^a`, and Yu's
bound says that its top is below `C_1 * max(a, log2 h, 1) * log n`, with
`C_1 = 1.17e11`, for every run and uniformly in `h`. This is weaker than
the subspace bound when the bottom is large, so the argument has to be
rearranged: a stretch of deep positions stays in one chain of runs with a
common top, so it cannot lower the depth of the scan by more than the
factor `C_1 * log t`; between depth `t/2` and depth `sqrt(t)` every
survivor therefore has at least `log t / (3 log(C_1 log t))` positions
that are a run bottom or next to one. The trials at those positions need
a local law whose constant does not blow up with the class, and the
count of completions gives one: the ratio of the two counts after a zero
equals the expected number of leading ones of a uniform completion, and
the ballot bounds make that at most a polynomial in the class offset.
With an explicit bound for the walk leaving the bulk on the long range,
the coefficients of the main classes are bounded explicitly, uniformly
over odd frequencies up to `2^sqrt(t)` and depths up to `sqrt(t)`;
`E_t(h;L)` is at most `exp(-(log t)^(1/3)/(30 log log t))` for large
`t`; and the count of starts that survive `L` steps past the horizon
matches the density prediction at every length for depths up to about
`(log t)^(1/3)/(210 log log t)`.

These are effective statements and nothing more. The first length at
which the bound for `E_t` is below one has about `1.4e10` decimal
digits, there is no power saving, and no computation can test the
theorems; the native verifier checks the new counting lemmas on finite
ranges only, where the true constants are small (a zero has probability
at least 0.258 where the lemma proves 1/67). The value of `C_1` rests on
Yu's theorem as quoted by Gherga and Siksek; the original was not
consulted. An independent model referee checked every step and found no
error and no substantive gap. The depth is still far from proportional to `t`, the
statements hold verbatim for `3x-1`, and no individual orbit is
controlled.

One consequence can be stated in the classical counting language. The
number of starts below `2^t` whose coefficient has not dropped by time
`t+L` can only fall as `L` grows, so the asymptotic at the small depth
`L_t` bounds it at every larger depth, including the starts whose
coefficient never drops: it is at most
`760 * 2^(-(1-gamma) min(L, L_t))` times the residue-sieve count `#G_t`,
and `#G_t` is between `0.4266` and `80.3` times `2^(gamma t)/t^(3/2)`.
So beyond the horizon the sieve count is not attained at any large
length. The factor tends to zero more slowly than any power of `t`, the
exponent `gamma` is unchanged, and the bound first falls below the sieve
count when `log t` is about `2e18`. A second independent model referee
checked this addition and found it proved.

The exponent `1/3` in that rate was a loss of the argument itself, not
of Yu's theorem: the local law for zeros had a constant that grew with
the survivor class, so that only about `(log t)^(1/3)` classes could be
treated. [A further note](docs/SURVIVOR-DECAY-UNIFORM.md) removes it.
Every word is cut in exactly one way at the minimum of its heights, into
a word that descends to the minimum and a survivor word, and a word is a
completion from a state exactly when the state at its cut is one. This
gives an exact formula: the number of completions is a sum, over the
shapes of the left part, of the number of descending words times a
survivor count. A completion that begins with a one and a completion
that begins with a zero can then be paired through their right parts,
and their left parts are descending words of the same length with one
zero exchanged for a one; the two-sided ballot bounds for the walk read
backwards compare those. So at every state with a one left and height
at least `eta + 2`, in every class, the completions that begin with a
one are at most `456/49` times those that begin with a zero, and a zero
has probability at least `49/505`. With this the same proof gives
`E_t(h;L) <= exp(-log t / (1250 (log log t + 25.5)))` for `log t >= 1e7`,
uniformly for `|h| <= 2^sqrt(t)` and `L <= sqrt(t)`; the count of starts
that survive `L` further steps matches the density prediction at every
length for depths up to `log t / (8700 (log log t + 25.5))`; and the
bound below the sieve count improves in the same way. The first length
at which the bound for `E_t` is below one now has `log t` about `2.8e5`
in place of `3e10`.

The cut formula, for states other than the start, and the new zero law
are proved in Lean in integer form, in the ballot file. The native
verifier checks the cut for every word of length at most 20, the formula
at 762,495 states, and the zero law at 18.8 million states of all
classes of length at most 160, where the largest ratio is 3.22. An
independent model referee found no mathematical error and judged every
result proved by the text. This is still not a power of `t`: the rate is
now set by the number of scales that Yu's theorem gives, about
`log t / (2 log log t)`, and a better rate by this argument needs a
better bound for the digit runs of `h*3^(-n)`. The depth is far from
proportional to `t`, the statements hold verbatim for `3x-1`, and no
individual orbit is controlled.

Two further things were done on 2026-12-01. The form in which the new
zero law is used is now in the Lean file as well: under its two
hypotheses some completion begins with a zero, and the completions that
begin with a zero number at least `49/505` of all
(`zero_probability_uniform`, with `NC_begin_zero` for the count). No
referee has read that addition. And the two Lean files of this lane are
now checked in a second way, modelled on Lean's `comparator`: a
challenge file holds only the definitions and the statements, and a
program compares the compiled proof file with it as kernel terms, so
that notation, instances and printing rules of the proof file cannot
change what is compared. A referee who was asked to break this did. A
file that runs code while it is compiled replaced its own compiled file
by a forged one, and the first version of the comparison passed it,
also against the false statements `1 = 2` and `2 = 3`, because the
kernel believes facts that a compiled file stores inside its terms. The
program now builds every term again before the kernel sees it, which
defeats that file. It remains no defence against a file that runs code
while it is compiled, and the changed version has not been examined by
a referee. Section 6 of [the ballot note](docs/SURVIVOR-BALLOT-BOUNDS.md)
has the details.

## Reproduction

```sh
cargo test --locked
cargo run --release --locked -- --verify-lean
cargo run --release --locked -- --bench 5
# Optional parallel search, reported separately from the single-thread comparison:
cargo run --release --locked -- --threads 8 --verify-lean
cargo run --release --locked --bin residue-sieve -- --depth 26 --verify-lean

lean CollatzContradiction.lean
lean CollatzGrowth.lean
lean CollatzPeriodic.lean
lean CollatzAffine.lean
lean CollatzPacking.lean
lean CollatzRepetition.lean
lean CollatzComplexity.lean
lean CollatzCycleBlocks.lean
lean CollatzEscapeBounds.lean
lean CollatzCycleBudget.lean
lean CollatzCycleExtrema.lean
lean CollatzCycleCriterion.lean
lean CollatzCycleSeparation.lean
# Finite word exclusions and exact rational comparisons:
lean lean/MechanicalDefectFinite.lean
lean lean/MechanicalLogBracket.lean
lean lean/MechanicalDistanceFinite.lean
lean lean/BoundedStandardCycle.lean
lean lean/PackingExponent.lean
lean lean/MechanicalMaskWitness.lean
lean lean/MechanicalMaskArithmetic.lean
lean lean/MaskCatalogBounds.lean
lean lean/MaskTransitionBounds.lean
# The finite prefix theorem imports the parity-collision module:
mkdir -p /tmp/collatz-prefix-lean
lean -o /tmp/collatz-prefix-lean/CollatzRepetition.olean CollatzRepetition.lean
LEAN_PATH=/tmp/collatz-prefix-lean lean lean/PrefixRepetition.lean
# Later density and folded-order modules have explicit imports:
mkdir -p /tmp/collatz-folded-density
lean -o /tmp/collatz-folded-density/MaskTransitionBounds.olean lean/MaskTransitionBounds.lean
LEAN_PATH=/tmp/collatz-folded-density lean lean/MaskDensityBounds.lean
lean -o /tmp/collatz-folded-density/CollatzCycleCriterion.olean CollatzCycleCriterion.lean
LEAN_PATH=/tmp/collatz-folded-density lean lean/FoldedCycleBounds.lean
# Forward closure extends the folded-order result:
LEAN_PATH=/tmp/collatz-folded-density lean -o /tmp/collatz-folded-density/FoldedCycleBounds.olean lean/FoldedCycleBounds.lean
LEAN_PATH=/tmp/collatz-folded-density lean lean/FoldedCycleNine.lean
# Narrow-cycle arithmetic and automatic rank order are standalone:
lean lean/NarrowCycleMasks.lean
lean lean/MaskFoldedOrder.lean
# Explicit logarithm constants and the extended rational cover:
lean lean/ExplicitLogConstants.lean
mkdir -p /tmp/collatz-explicit-log
lean -o /tmp/collatz-explicit-log/MaskResonance.olean lean/MaskResonance.lean
LEAN_PATH=/tmp/collatz-explicit-log lean lean/MaskResonanceExtended.lean
cargo run --release --locked --bin verify-explicit-log-gap -- --cover
# The rank arithmetic imports the local-lift Bezout proof:
mkdir -p /tmp/collatz-mask-rank
lean -o /tmp/collatz-mask-rank/CollatzCycleCriterion.olean CollatzCycleCriterion.lean
LEAN_PATH=/tmp/collatz-mask-rank lean -o /tmp/collatz-mask-rank/CycleLocalLifts.olean lean/CycleLocalLifts.lean
LEAN_PATH=/tmp/collatz-mask-rank lean lean/MaskRankArithmetic.lean
cargo run --release --locked --bin verify-mask-rank-arithmetic
# Exact first-passage comparisons and finite predecessor checks:
cargo run --release --locked --bin verify-predecessor-flow
cargo run --release --locked --bin verify-uniform-predecessor-approximation
cargo run --release --locked --bin verify-density-branch-leakage
cargo run --release --locked --bin verify-density-countermodel
cargo run --release --locked --bin verify-density-time-truncation
cargo run --release --locked --bin verify-clocked-minimum
cargo run --release --locked --bin verify-prefix-coalescence
cargo run --release --locked --bin verify-sparse-collatz-perturbation
cargo run --release --locked --bin verify-weighted-dissipation
cargo run --release --locked --bin verify-coalescence-tail
cargo run --release --locked --bin verify-dyadic-coalescence-defects
cargo run --release --locked --bin verify-grade-weight-moments
cargo run --release --locked --bin verify-escape-weight-refinements
cargo run --release --locked --bin verify-coalescence-energy-caps
cargo run --release --locked --bin verify-ordered-weight-drift
cargo run --release --locked --bin verify-reversal-persistence
cargo run --release --locked --bin verify-count-return-control
cargo run --release --locked --bin verify-annulus-height-coupling
cargo run --release --locked --bin verify-count-return-clock
cargo run --release --locked --bin verify-return-image-bounds
cargo run --release --locked --bin verify-return-correction-moments
cargo run --release --locked --bin verify-return-occupation-density
cargo run --release --locked --bin verify-gradient-orlicz-obstruction
cargo run --release --locked --bin verify-binary-image-energy
cargo run --release --locked --bin verify-annulus-time-budgets
cargo run --release --locked --bin verify-return-affine-budget
cargo run --release --locked --bin verify-two-coordinate-review
cargo run --release --locked --bin verify-active-gap-potential
cargo run --release --locked --bin verify-integer-return-cesaro
cargo run --release --locked --bin verify-harmonic-return-trace
cargo run --release --locked --bin verify-return-slope-tilt
cargo run --release --locked --bin verify-return-slope-occupation
cargo run --release --locked --bin verify-return-ancestral-overlap
cargo run --release --locked --bin verify-lower-return-energy
cargo run --release --locked --bin verify-all-return-lower-energy
cargo run --release --locked --bin verify-lower-return-clock-moments
cargo run --release --locked --bin verify-known-basin-nonfusion-trace
cargo run --release --locked --bin verify-gradient-clock-obstruction
cargo run --release --locked --bin verify-signed-arrival-windows
cargo run --release --locked --bin verify-prearrival-deficit-transfer
cargo run --release --locked --bin verify-deficit-limit-law
cargo run --release --locked --bin verify-deficit-clock-moment
cargo run --release --locked --bin verify-deficit-tail-profile
cargo run --release --locked --bin verify-censored-deficit-clock
cargo run --release --locked --bin verify-censored-progression-transport
cargo run --release --locked --bin verify-clocked-progression-mixing
cargo run --release --locked --bin verify-cutoff-descent
cargo run --release --locked --bin verify-marked-preimage-audit
cargo run --release --locked --bin verify-critical-clock-window
cargo run --release --locked --bin verify-minimum-tail-rigidity
cargo run --release --locked --bin verify-minimum-cap-transport
cargo run --release --locked --bin verify-minimum-linear-boundary
cargo run --release --locked --bin verify-minimum-green-kernel
cargo run --release --locked --bin verify-minimum-clock-barrier
cargo run --release --locked --bin verify-minimum-critical-clock-lift
cargo run --release --locked --bin verify-minimum-population-majorant
cargo run --release --locked --bin verify-minimum-root-spine
cargo run --release --locked --bin verify-minimum-root-predecessors
cargo run --release --locked --bin verify-minimum-mixed-ancestry
cargo run --release --locked --bin verify-minimum-first-target
cargo run --release --locked --bin verify-minimum-return-ladder
cargo run --release --locked --bin verify-minimum-inverse-escape
cargo run --release --locked --bin verify-minimum-negative-cycle
cargo run --release --locked --bin verify-minimum-inverse-locality -- --threads 16
cargo run --release --locked --bin verify-minimum-ladder-window -- --threads 16
cargo run --release --locked --bin verify-minimum-ladder-exit -- --threads 16
cargo run --release --locked --bin verify-minimum-ladder-block-exit -- --threads 16
cargo run --release --locked --bin verify-minimum-ladder-complement -- --threads 16
cargo run --release --locked --bin verify-minimum-ladder-cover -- --threads 16
cargo run --release --locked --bin verify-minimum-double-ladder -- --threads 16
cargo run --release --locked --bin verify-minimum-phase-cover -- --threads 16
cargo run --release --locked --bin verify-minimum-seventeen-transition -- --threads 16
cargo run --release --locked --bin verify-minimum-seventeen-separation -- --threads 16
cargo run --release --locked --bin verify-minimum-seventeen-fourth -- --threads 16
cargo run --release --locked --bin verify-minimum-seventeen-phase -- --threads 16
cargo run --release --locked --bin verify-minimum-five-transition -- --threads 16
cargo run --release --locked --bin verify-minimum-five-odd-exit -- --threads 16
cargo run --release --locked --bin verify-minimum-five-predecessor -- --threads 16
cargo run --release --locked --bin verify-minimum-five-inverse-cone -- --threads 16
cargo run --release --locked --bin verify-minimum-five-even-exit -- --threads 16
cargo run --release --locked --bin verify-profinite-ergodicity -- --threads 16 --limit 16777216 \
  --exact-levels 6 --float-levels 13 --fixed-time 16 --tilted-levels 11
cargo run --release --locked --bin verify-syracuse-collision -- --threads 16
cargo run --release --locked --bin verify-syracuse-diagonal -- --threads 16
cargo run --release --locked --bin verify-syracuse-energy -- --threads 16
cargo run --release --locked --bin verify-horizon-transfer -- --threads 16
cargo run --release --locked --bin verify-integer-horizon-transition
cargo run --release --locked --bin verify-conditional-fourier -- --threads 16
cargo run --release --locked --bin verify-coefficient-stopping -- --threads 16
cargo run --release --locked --bin verify-central-moment-barrier -- --threads 16
cargo run --release --locked --bin verify-power-saving-descent -- --threads 16
cargo run --release --locked --bin verify-first-passage-count --threads 16
cargo run --release --locked --bin verify-record-minimum-transfer -- --threads 16
cargo run --release --locked --bin verify-uniform-minimum-bootstrap -- --threads 16
cargo run --release --locked --bin verify-central-bridge-density -- --threads 16
cargo run --release --locked --bin verify-record-correction-tail -- --threads 16
cargo run --release --locked --bin verify-record-waiting-law -- --threads 16
cargo run --release --locked --bin verify-record-renewal -- --threads 16
cargo run --release --locked --bin verify-record-stationarity -- --threads 16
cargo run --release --locked --bin verify-record-height-transport -- --threads 16
cargo run --release --locked --bin verify-record-scale-mixing -- --threads 16
cargo run --release --locked --bin verify-record-tilt-singularity -- --threads 16
cargo run --release --locked --bin verify-record-fair-transfer -- --threads 16
cargo run --release --locked --bin verify-record-residue-response -- --threads 16
cargo run --release --locked --bin verify-record-residue-second-order
cargo run --release --locked --bin verify-survivor-binary-continuation
cargo run --release --locked --bin verify-survivor-collision-criterion
cargo run --release --locked --bin verify-survivor-count-most-lengths
cargo run --release --locked --bin verify-digit-run-lineages
cargo run --release --locked --bin verify-survivor-ballot-bounds
lean lean/SurvivorBallotBounds.lean
lean lean/SurvivorLocalLaw.lean
cargo test --release --locked --lib lean_kernel
cargo run --release --locked --bin verify-lean-comparison
cargo run --release --locked --bin verify-survivor-decay-every-length
cargo run --release --locked --bin verify-survivor-decay-effective
# Optional: add --cache /tmp/collatz-locality-dev to authenticate and reuse
# dependency objects from the preceding verification record.
# The subset decoder imports the exact mask-arithmetic module:
mkdir -p /tmp/collatz-mask-lean
lean -o /tmp/collatz-mask-lean/MechanicalMaskArithmetic.olean lean/MechanicalMaskArithmetic.lean
LEAN_PATH=/tmp/collatz-mask-lean lean -o /tmp/collatz-mask-lean/MaskSubsetDecoder.olean lean/MaskSubsetDecoder.lean
LEAN_PATH=/tmp/collatz-mask-lean lean lean/MaskSubsetFinite.lean
```

The repository pins Lean 4.33.1. The current proof files and existing generated
certificates passed this release; [verification records](results/lean-4.33.1/README.md)
include exact source hashes, compiler version, commands, and logs. Older result
files retain their original 4.31.0 provenance. The top-level structural files listed above use kernel proofs
without `sorry`, `native_decide`, or added axioms. Their only printed dependencies
are the standard logical axioms `propext`, `Quot.sound`, and, where used,
`Classical.choice`. Runtime benchmarks are measurements, not mathematical proof
certificates. See [RUST-PORT.md](RUST-PORT.md) for the port and performance results.
The first range lemmas and two finite files have a historical
[separate verification record](results/mechanical-one-swap/verification.json).
Those two finite files explicitly use native_decide; their analytic and
combinatorial applications are written proofs, not complete local formalizations.
The stronger distance exclusion, expanded rational bracket, and direct
one-million convergence check have a [current verification record](results/mechanical-distance/verification.json).
The later packing-transfer lemmas and entropy comparisons have
[their own record](results/packing-bootstrap/verification.json); these use
kernel proofs without native evaluation. The same record includes the
concrete mechanical-mask witness, whose finite computations use native_decide.
The later exact mask arithmetic and elementary catalog-cutoff comparisons
have a [separate kernel verification record](results/mask-obstructions/verification.json).
The published logarithm input and its analytic/combinatorial applications
remain written mathematical dependencies.
The complete subset decoder and its two finite all-mask checks have
[a fresh verification record](results/mask-decoder/verification.json), including
the imported source and build hashes. It also records the written logarithmic
packing refinement without claiming that its analytic proof was Lean checked.
The prefix-repetition theorem, local mask repairs, and transition-cutoff
arithmetic have a [new kernel verification record](results/structural-restrictions/verification.json).
That record also identifies the three reviewed written deductions and their
external dependencies; it does not treat their full analytic proofs as Lean checked.
The later density comparisons and folded-order lemmas have a
[separate kernel record](results/folded-density/verification.json), which also
identifies the written entropy, cycle-order, and boundary-count arguments.
The later forward-closure and inversion lemmas have a
[fresh kernel verification record](results/folded-inversions/verification.json)
on Linux with the same pinned Lean release. Its cycle-order and permutation
applications are explicitly recorded as written deductions.
The unrestricted-mask resonance result has
[a separate verification record](results/mask-resonance/verification.json).
Its rational-cover checker and integer inequalities are kernel proved;
finite arithmetic uses native evaluation. The full catalog, logarithm,
and cycle deductions are written, and Eliahou's small-period bound retains
its external computational dependency.
The narrow-cycle arithmetic and automatic rank-order theorem have
[a newer verification record](results/narrow-cycle-masks/verification.json).
It checks the new algebra without native evaluation and distinguishes it
from the written cycle classification and the reused analytic deductions.
The explicit logarithm argument and extended cover have
[a further record](results/explicit-log-gap/verification.json), including an
independent exact replay (made by a Python script at the time and now by
its Rust pair, with the same output). The all-index integral and denominator proof,
the published prime estimates, and the all-period family and span deductions
are explicitly distinguished from the finite Lean checks.

The stronger span bound has [its own verification record](results/mask-span/verification.json).
Its new Lean arithmetic uses kernel proofs only. The independent finite
checks (made by a Python script at the time and now by its Rust pair, with
the same output) include circle-boundary cases and nonintegral rational mask cycles
below span 2.45; these finite examples are distinguished from the written
all-period integer-cycle theorem.

The arbitrary-word local-lift theorem has
[a kernel verification record](results/cycle-local-lifts/verification.json).
It also records independent exact checks of 2,883 small words, four larger
masks, and an explicit nontrivial residue walk that is not an integer cycle.

The mask rank arithmetic has
[a separate kernel verification record](results/mask-rank-arithmetic/verification.json).
Its independent replay checks 42,158 rank coefficients and rejects 30,436
exhaustively enumerated masks in the recorded small critical count pairs.
The complete mechanical reindexing, repeated-word gcd consequence, and
fixed-modulus coverage theorem are identified as written arguments.

## Corrections to the earlier study

The earlier report and Markdown paper have been corrected where they overstated
the scope of results. In particular, generalized undecidability concerns a broader
class of residue-dependent affine maps; it proves neither undecidability of this
specific problem nor impossibility of an elementary proof. Window escapes in the
universal-family catalog remain unresolved. Opposite-parity divergence theorems
do not apply to both-even parameters. The historical PDF has not been regenerated
and does not include these corrections.

The objective remains active: proving the displayed universal descent statement,
or finding a rigorously verified positive-integer counterexample, would settle it.
None of the current artifacts claims either outcome.
