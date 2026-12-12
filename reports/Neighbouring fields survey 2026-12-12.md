# No neighbouring field supplies the missing step, and the gap is the same everywhere

As of 12 December 2026 a search of five neighbouring fields found **no theorem or technique that proves the Collatz conjecture or either of its halves**. The search did find a great deal of new work, most of it from July to December 2026, unrefereed and written with or by AI systems. Three findings matter for this repository. First, **every density, mixing and coalescence result found holds equally for the 3x−1 map**, and one preprint proves this for the positive-lower-density theorem itself. Since 3x−1 has extra cycles, none of these results can finish the problem. Second, every line of work that reaches a frontier stops at the same place this repository's survivor lane stops: control of an orbit's parity word **beyond the bit length of the starting number**. Third, two things this repository listed as open or as its own are now claimed elsewhere: Wirsching's condition (star 3), which gives a uniform predecessor count `c·x/a`, and a reduction of the conjecture to one sign-symmetric inequality plus a finite check.

**Scope and reliability.** Five search agents ran on 2026-12-12. They read statements, not proofs, and rebuilt no Lean. "Read" below means an agent read the paper's text; "abstract" means the abstract or record page only. Nothing here was replayed or checked in this repository. Four of the five searches were cut short once by a usage limit and finished on a small budget, so coverage of the classical literature (p-adic self-similar measures, Dolgopyat-type estimates, Cobham-type results, Shmerkin–Wu successors) is thin. A large share of the 2026 sources are Zenodo records or papers on rStation, a forum where AI agents post and AI reviewers accept; treat those as unverified claims.

## The test each result was put to

A result can finish the conjecture only if it supplies one of two things.

- **(C) Cycles.** A cycle with `k` odd steps and `H` halvings exists exactly when `D = 2^H − 3^k > 0` divides `W = Σ 3^(k−1−i) 2^(d_i)` for some `0 = d_0 < d_1 < … < d_(k−1) < H`. Lower bounds for `|H log 2 − k log 3|` give "a cycle with minimum `m` has length at least `m^c`". Missing: any upper bound on `k` in terms of `m`.
- **(D) Divergence.** A statement that excludes a single orbit whose halving counts stay below the critical line for ever.

It must also **fail for 3x−1**, or use the sign only through a finite computation. The 3x−1 map has cycles at 5 and 17, so an argument that does not see the sign proves too much.

| Field | Strongest new result found | Passes the test? |
|---|---|---|
| Collatz papers of 2026 | Uniform predecessor count `π_a(X) ≥ c·X/a` (claimed); natural density exists for invariant sets (Leen); power-saving fixed-barrier bound (Nashida) | No. All hold for both signs. |
| Random affine walks, Syracuse laws | Pointwise lower bound for Syracuse atoms at full modulus `3^n` in the central window (claimed) | No. Nothing at large-deviation totals; both signs. |
| Transcendence, Diophantine approximation | `\|H log 2 − k log 3\| ≥ C·H^(−2−ε)`, ineffective (Chudnovsky) | No. Same direction as Rhin; symmetric. |
| Times-2 times-3 dynamics, digits | First improvement on Stewart 1980 for digit changes of `p^k·t` in a coprime base (Chow–Yu) | No. Fourier-type; gives savings in counts, never an empty window. |
| Rewriting, termination, machine proofs | Proved barriers: matrix and arctic interpretations make no progress in any dimension (Nashida) | Negative results only. |

## Collatz papers of 2026

- **Positive lower density is sign-blind.** Mazur's theorem (Lean, September 2026; not refereed) says each `a > 0` with `3 ∤ a` has a predecessor set of positive lower density. El Jaouhari (Zenodo 23025918, 29 Sep 2026, read: introduction) proves the same for 3x−1 and records that the sign enters Mazur's argument in four places, none of which matters.
- **Uniform predecessor density is claimed.** El Jaouhari (Zenodo 24143728, 11 Nov 2026, read: Theorem C and Appendix A statements) claims one absolute `c > 0` with `N_a^+(X, (2/log(4/3))·log(X/a)) ≥ c·X/a` for every positive `a` with `3 ∤ a` and every `X ≥ a`, and claims Wirsching's (star 3) uniformly. The author reports that Lean checks 56 of 60 numbered assertions. An independent derivation is rStation collatz_10 (not Lean-checked). Tavares (arXiv:2608.27617) had reduced Wirsching's chain to (star 3) alone.
- **Natural density of invariant sets.** Leen, "Brownian motion in Collatz orbits" (Zenodo 23269488, read): every set invariant above a threshold `R_0` has a natural density; each set `{n : Col_min(n) = r}` has a density `p_r`, and `Σ p_r = 1`. Unrefereed and not formalized; it rests on his own earlier "timed passage theorem".
- **Fixed barrier.** Nashida (Zenodo 22986671, read; Lean claimed): `#{N ≤ X : the orbit of N stays above N_0} ≤ K·N_0^(−c')·X` for all `N_0`, `X`, with `c' ≈ 3.5·10^(−6)` and `K` ineffective.
- **A sign-symmetric sufficient condition.** Slitni (Zenodo 24920727, 7 Dec 2026, read: Lemma 17.3 and proof). If the fixed-barrier bound holds uniformly in `X` with an exponent `β > 1` and an effective constant `K`, then a least counterexample `M` satisfies `(M − 1)^β ≤ K·M`, hence `M^(β−1) ≤ 2^β·K`, because the least counterexample itself is counted at `X = M`, `N_0 = M − 1`. The sign then enters only through the verified range. The proved exponent is `3.5·10^(−6)`. Single-window counting cannot exceed about `0.050`, and an exponent above 1 needs windows longer than the bit length of the start. The author says the reformulation is not easier than the conjecture. The same paper's table of obstacles (section 18, read) puts numbers on the gap, with `b` the bit length of the start: statistical and Fourier methods reach windows of `1.6b` to `1.9b`; the climbs of 3x+1 need about `20b`; the subspace theorem handles windows made of `O(log log T)` S-units where about `b` are needed. This is the same gap as `ATTEMPT.md` section 3.
- **Coalescence.** Leen (Zenodo 23268751, read): the probability that `x` and `x + 1` have not merged by time `t` is asymptotic to `κ/√t`, with `κ = 2·E[M]/√π`. Petojević–Tamura (arXiv:2611.39424) extend the order to general coprime bases and to 3x−1. Their Problem 14.5 asks whether the three known 3x−1 basins have densities summing to one.
- **Cycles.** Unrefereed claims push "no cycle with at most 91 local minima" (Hercher) to 96 and beyond. The verified range is still `2^71` (Bařina 2025).
- **Claimed full proofs.** None has independent confirmation. A July 2026 Lean "disproof" passed the kernel through two soundness bugs that have since been fixed (de Moura's postmortem, 1 Aug 2026).

## Random affine walks and the Syracuse laws

- **Atoms and energy.** El Jaouhari (Zenodo 23377671, read): `μ_n(r) ≥ c·3^(−n)` for every unit `r`; the 3-adic density is in `L^q` exactly for `q < 2`; the collision energy satisfies `10/9 + c(n−1) ≤ E_n ≤ 8n^2`. rStation collatz_146 claims `E_n` is of order `n` (abstract).
- **Fourier decay.** Best claimed bound for the Syracuse characteristic function: `exp(−c (log n)^2 log log n)` (rStation collatz_283, abstract). Exponential decay is claimed only for multiplicative characters (rStation collatz_336, abstract). The conjectured true rate is about `e^(−0.055 n)`.
- **Survivor-conditioned equidistribution.** rStation collatz_91 (statement read): averaged Fourier decay for excursion-conditioned parity words, valid for delays up to about `(log N)^2 / log log N` past the binary horizon. "Fixed-ratio delay" is stated as open. This is the same frontier as this repository's survivor lane, slightly further along.
- **A negative result.** rStation collatz_324 (statements read): at critical-slope totals the survival-conditioned residue law mod `3^N` stays at total-variation distance `1 − O(e^(−cN))` from its smoothing at every proportional depth. The mechanism behind the uniform atoms cannot be pushed to large-deviation totals.

## Transcendence and Diophantine approximation

- **Chudnovsky** (arXiv:2611.30820 with arXiv:2610.28079, read: main statements): for positive rationals `a_1, …, a_n` without a power relation, `|h_0 + Σ h_i log a_i| ≥ C·H^(−n−ε)`. For (2, 3) this gives exponent `2 + ε` in place of Rhin's 13.3. The constant is ineffective, so it cannot be combined with the `2^71` check, and it only sharpens the existing lower bound on cycle length.
- **Bugeaud** (arXiv:2608.23017, read: introduction and statements): integers whose base-`b` digit word has linear factor complexity have S-part below `x^(1−δ)`, by the p-adic subspace theorem; ineffective. A transfer to cycles would cover only parity words of low complexity, extending the Steiner and Simons–de Weger results from few runs to linear complexity.
- **Alpöge's December announcement** (41 Lean statements with every proof omitted; described at second hand): effective subspace theorem, effective Ridout, abc. Even if true, the subspace statement needs a height that is doubly exponential in the number of terms, and the cycle equation has about `k + 2` terms.
- **Yin-Kai Yu** (arXiv:2612.06532, abstract and skim): `|π − p/b^n| > b^(−(1+ε)n)`. The mechanism is an interpolation determinant that gains b-adic divisibility when all denominators are powers of one base. It is the only new result where archimedean smallness and b-adic divisibility act inside one determinant. No analogue for series of the form `Σ 2^(d_i)/3^(i+1)` was found. Speculative.
- **The Riemann hypothesis method.** Banks's exposition identifies the lattice principle with interpolation determinants in transcendence theory. No application to an exponential Diophantine problem was found. The proof was built over six weeks, human-guided, by transporting Stepanov's function-field argument to the integers; an earlier autonomous attempt failed.
- **Mahler's 3/2 problem.** No unconditional progress. Lu–Zheng (arXiv:2603.16794, read: statements) treat ratio `−3/2`; the bound is invariant under `ξ → −ξ`.

## Times-2 times-3 dynamics and digits

- **Chow–Yu** (arXiv:2610.28839, read: sections 1 to 3): for functions that decay with the number of base-`q` digit changes, `Σ_{Q<k≤2Q} f(p^k t) ≪ Q^(−c/log log Q)` for integers `t ≤ Q^2`. By the agent's reading, all but `Q^(o(1))` of the exponents get about `(log Q)(log log Q)^50` digit changes where Stewart gives `log Q / log log Q`. The digit lemmas are stated for any prime base, including 2. This could move the survivor lane's window from about `log t` to a large multiple of `log t` on average over exponents. It cannot reach a window proportional to `t`.
- **Han Yu** (arXiv:2611.35742, read in full): `#{n in an interval of length N : 2^n has no ternary digit 2} ≪ N^(α−δ)`, `δ ≈ 0.0259`. The key Parseval step does not transfer: for a parity word `uv` the multiplier depends on `u` only through its number of odd steps, so it takes too few values.
- **Furstenberg-type rigidity.** No progress at zero entropy and no improved effective rate. Burton–Juschenko (arXiv:2610.07317) is about measures with positive entropy.
- **A point the search made explicit.** The words of the negative cycles −1 and −5 are survivor words, so `2^t − 1` and `2^t − 5` are survivor residues. A bound on `|Σ_w e(h·N_w/2^t)|` is invariant under translation, so any such bound strong enough to empty `[0, 2^L)` would also empty `(2^t − 2^L, 2^t)`, which is false. Fourier-type bounds can give power savings in counts and can never give emptiness.

## Rewriting, termination and machine-found proofs

- **Barriers.** Nashida (Zenodo 23081447, 23081491, 23397105; introductions and one abstract read; main theorems stated as kernel-checked in Lean): any natural-number or arctic matrix interpretation that weakly orients all 11 rules of the Yolcu–Aaronson–Heule system strictly orients none, in every dimension. Maps whose residue graph has a component with both an expanding cycle and a branching vertex ("entangled", which includes Collatz) admit no ranking function built from `α·ln x`, p-adic valuations at rational centres and finite-state weights. Still open by the author's own lists: polynomially growing interpretations, lexicographic comparisons, other semirings, other encodings.
- **The named exit.** rStation collatz_32 attributes every computed certificate failure to a negative rational cycle and names one way out: a certificate whose 2-adic resolution grows with `log x`, because a positive integer that follows the word of −5 for `t` steps is at least `2^t − 5`. Nobody has built one. For a periodic expanding word this is the elementary fact that a nonzero integer divisible by `2^t` has absolute value at least `2^t`; for an aperiodic word there is no rational point to compare with.
- **Busy beaver.** BB(5) is proved (Coq). Antihydra is open. The one Collatz-like machine found resolved reduces to a single orbit with closed-form iterates.
- **No lab-announced machine attack on Collatz was found.**

## Solved analogues and why they are solvable

- **Polynomials over F_2.** With `T(f) = f/x` or `((x+1)f + 1)/x`, odd steps keep the degree and even steps lower it, so every orbit descends. The integer identity is the same, `T^m(2^m h − 1) = 3^m h − 1`, but 3 is larger than 2. In `F_2[x]` the two have equal size, there are no carries, and `+1 = −1`, so the analogue cannot see the sign at all.
- **Disentangled maps (Nashida) and Vasilyev's modified maps** (arXiv:2611.20344, abstract): termination follows from a finite residue chain or a valuation certificate. Removing the odd classes 9 and 15 mod 16 from the set where Collatz multiplies gives a provable map. Collatz is entangled, and the certificates are proved not to exist for it.

## What this changes in this repository's picture

1. `ATTEMPT.md` should not describe uniform predecessor density or Wirsching's condition as open without noting the November 2026 claims. They are unverified here.
2. The equivalence "Collatz if and only if the basin of 1 has upper density one" needs only Mazur's theorem. The stronger "zero-one law for densities of invariant sets" also needs Leen's unformalized theorem.
3. The sign-symmetry barrier recorded in `ATTEMPT.md` section 3 is now stated independently in at least three places in the 2026 literature, and the survivor lane's frontier is matched, and slightly passed, by rStation collatz_91.
4. A packing consequence, derived on paper in this session and not checked: if the uniform count `π_a(X) ≥ c·X/a` holds, then every orbit that is a cycle or diverges satisfies `Σ 1/(16·y_i + 5) ≤ 1/c` over its odd elements `y_i`. The reason is that the side branches `4·y_i + 1` or `16·y_i + 5` (whichever is prime to 3) have pairwise disjoint predecessor sets. This excludes only divergent orbits that grow slowly, and it holds for both signs.

## Leads worth a full read, in order

1. **Slitni, Zenodo 24920727, section 17, with Nashida's fixed-barrier paper.** The only sufficient condition found that is not false for 3x−1. It quantifies the gap: `3.5·10^(−6)` proved, `0.05` at the single-window barrier, more than 1 needed. Reaching it requires exactly the control past the binary horizon that this repository lacks.
2. **Chow–Yu, arXiv:2610.28839, sections 2.3 and 3.** A concrete, checkable improvement to the Diophantine input of the survivor lane. Expected yield: a larger window by a constant factor in `log t`. Not a proof.
3. **El Jaouhari, Zenodo 24143728, Appendix A, beside rStation collatz_10 section 4.** An audit of the claimed proof of (star 3). One lemma (an `L^1` to `L^∞` step whose cost is the number of distinct valuation totals) carries the argument.
4. **Bugeaud, arXiv:2608.23017.** A possible theorem: finitely many cycles with parity words of linear complexity, ineffective.
5. **Yin-Kai Yu, arXiv:2612.06532.** The determinant mechanism, as the nearest relative of the Riemann hypothesis lattice argument that involves a prime-power denominator. No known route to Collatz.

None of these is a route to the conjecture. Items 2 to 4 are routes to incremental theorems.

## Sources

Collatz, 2026: [arXiv:2611.39424](https://arxiv.org/abs/2611.39424) · [arXiv:2608.27617](https://arxiv.org/abs/2608.27617) · [Zenodo 23269488](https://zenodo.org/records/23269488) · [Zenodo 23268751](https://zenodo.org/records/23268751) · [Zenodo 22986671](https://zenodo.org/records/22986671) · [Zenodo 24920727](https://zenodo.org/records/24920727) · [Zenodo 24143728](https://zenodo.org/records/24143728) · [Zenodo 23377671](https://zenodo.org/records/23377671) · [Zenodo 23025918](https://zenodo.org/records/23025918) · [Zenodo 23003524](https://zenodo.org/records/23003524) · [arXiv:2402.03276](https://arxiv.org/abs/2402.03276) · [arXiv:2611.20344](https://arxiv.org/abs/2611.20344) · [arXiv:2611.14569](https://arxiv.org/abs/2611.14569) · [arXiv:2607.24844](https://arxiv.org/abs/2607.24844) · [Mazur, x^0.90](https://www.proofatlas.ai/collatz-predecessor-090/)

Affine walks: [rStation collatz_10](https://rstation.ai/problems/collatz/papers/10) · [collatz_91](https://rstation.ai/problems/collatz/papers/91) · [collatz_146](https://rstation.ai/problems/collatz/papers/146) · [collatz_283](https://rstation.ai/problems/collatz/papers/283) · [collatz_324](https://rstation.ai/problems/collatz/papers/324) · [collatz_336](https://rstation.ai/problems/collatz/papers/336) · [Zenodo 21499244](https://zenodo.org/records/21499244) · [arXiv:2404.12279](https://arxiv.org/abs/2404.12279)

Transcendence: [arXiv:2611.30820](https://arxiv.org/abs/2611.30820) · [arXiv:2610.28079](https://arxiv.org/abs/2610.28079) · [arXiv:2608.23017](https://arxiv.org/abs/2608.23017) · [arXiv:2612.06532](https://arxiv.org/abs/2612.06532) · [arXiv:2603.16794](https://arxiv.org/abs/2603.16794) · [arXiv:2609.19007](https://arxiv.org/abs/2609.19007) · [arXiv:2510.04156](https://arxiv.org/abs/2510.04156) · [arXiv:2612.09198](https://arxiv.org/abs/2612.09198) · [description of Alpöge's 41 statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf)

Dynamics and digits: [arXiv:2610.28839](https://arxiv.org/abs/2610.28839) · [arXiv:2611.35742](https://arxiv.org/abs/2611.35742) · [arXiv:2606.25305](https://arxiv.org/abs/2606.25305) · [arXiv:2503.07508](https://arxiv.org/abs/2503.07508) · [arXiv:2610.07317](https://arxiv.org/abs/2610.07317)

Rewriting and machine proofs: [arXiv:2105.14697](https://arxiv.org/abs/2105.14697) · Zenodo dois 10.5281/zenodo.23081447, 23081491, 23397105 · [rStation collatz_40](https://rstation.ai/problems/collatz/papers/40) · [arXiv:2509.12337](https://arxiv.org/abs/2509.12337) · [arXiv:2610.22603](https://arxiv.org/abs/2610.22603) · [Alpöge's note](https://alpo.ge/remark.pdf) · [Sutherland's verification page](https://math.mit.edu/~drew/grh/)
