# Collatz project memory

## Memory files (read this first)

This file holds the current status and standing context. Newer entries,
source files and verification records take precedence.

The numbered archives MEMORY_1.md to MEMORY_11.md (2026-10-08 to 11-30) and
the log of the Python removal (2026-12-01 to 12-03, formerly at the top of
this file) were removed from the working tree on 2026-12-12 together with
the lanes they describe. They are in git at commit 8a37a48:

    git show 8a37a48:MEMORY_6.md
    git show 8a37a48:MEMORY.md
    git grep -n "keyword" 8a37a48 -- 'MEMORY*.md'

Maintenance: add new milestones at the top of this file, as before. When
this file grows past about 100 KB, move its oldest whole milestone blocks
verbatim into a new archive; the next archive is MEMORY_12.md, so the
numbers of the removed archives are never reused. Keep the
standing-context section at the end of this file.


2026-12-22, GROWING PARITY DICTIONARIES AND OFFSET RANK

- Goal was to solve the conjecture. No positive-integer counterexample
  or full proof. See docs/GROWING-DICTIONARIES.md. Written derivation,
  no independent review or priority claim. Section 2 specifies the
  external input schmidt_subspace_effective at Sernau's abc-lean
  6b1a33c1. The external development was not built locally. Compare
  Weaver rStation 173 and the fixed-parameter DICTIONARY-COST note.
- Logs in bits. 128 <= K <= (log log log n)/65536, N = Kn,
  W = floor((log n)^(1/5)). From x < 2^(n+1), either an input before
  N is below 2^(n/W) or p(n) > 3N/5 there. Take the last exit from
  below 2^n for a specified growing lower bound on every escaping
  orbit. Even allowing drops, K^2 n/2 or more distinct inputs from
  this start give > 3N/5 blocks. Applies to long primitive cycles,
  for example n = ceil(6 log q) for sufficiently large shortcut
  periods q using EXPLICIT-LOG-GAP. Thresholds are enormous.
- Key in §§2–4. Quotient the list of shifted labels by integer
  relations of bounded size at a stable dimension. Compare adjacent
  dimensions of the spans of products of the multipliers. Select
  initial labels first, then offsets by increasing numerical value.
  Divide the initial labels by x before applying Lemma 3 to bound
  cancellation. This proves triangularity. In (4) charge the largest
  |I| costs, since the greedy basis need not use I. A common grid on
  the last copies controls piece occurrences linearly in K.
- §5. For 64K <= log log log n under the same height conditions,
  representations of the K row offsets by a matrix with entries
  0,1,-1 need rank > 3K/5. Coded examples with unique factors even
  at length O(log N) and rank <= K/16 force x > 2^(7N/8).
  §6. An elementary forbidden-interval count gives a single infinite
  word with excess sqrt(t)/4 + O(1), positive on every prefix, which
  passes (4) on every eligible window even at zero initial cost.
  Every length-T window needs a start >= 2^(T/8) for T >= 2^34.
  Enforcing one fixed positive representative remains the gap.
- Lean 4.33.1 imported DictionaryCost.lean and checked the 24 printed
  roots of lean/GrowingDictionaries.lean using standard axioms or none.
  No native decisions. Includes restart, dimension, triangular and
  grid lemmas, arithmetic and offset decoding. No formal subspace
  translation, quotient construction or infinite-word argument.
  src/bin/growing-dictionaries.rs, stdout only, tested 297,642 grids,
  lifted a 16,384-bit example and checked coded rows and short factors
  through 525,312 bits. Four tests passed in debug and release.
  Full cargo test --release --locked --jobs 1 passed 74 tests. No
  Python, new dependency or verification record.


2026-12-21, SURVIVOR PROGRESSIONS AND RATIONAL CYCLES

- Goal was to solve the conjecture. No proof or positive-integer
  counterexample. Two written estimates below, no independent review.
  They depend on Yu and Matveev as quoted in Gherga and Siksek,
  Theorems 5.4 and 5.5. No priority claim. Related work includes
  rStation 90/91 (same rate on ordinary intervals), rStation 263
  (offsets) and C. M. Hong on Hexagon (unrestricted gcd law). See
  the links and the more precise comparisons in the two notes.
- docs/SURVIVOR-PROGRESSIONS.md. F(t) = (log t)^2/log log t.
  M(t,L)/P(t,L) = 1 + O(exp(-c F(t))) at every sufficiently large
  length for L <= c F(t). Theorem 1 treats odd progressions including
  the 3^r step after a prescribed prefix, arbitrary initial height,
  fixed middle weight and fixed suffix. It can jointly specify the
  affine offset modulo any M coprime to 6 up to exp(c sqrt(t)).
  Theorem 2 counts actual non-descent and eligible first descents
  with a specified displacement modulo any integer <= exp(c F(t)).
  The error in counts is much too large to see a single orbit.
- Proof details worth reusing. After the last crossing of log excess
  zero, retain the old power of 3 even if the walk changes quiet runs.
  The nonzero difference of representatives is divisible by the
  modulus times a power of 3 (§4). The waiting time yields a ternary
  digit test in §5. In §6.1 two distinct offset frequencies cannot
  both be quiet throughout a stretch longer than log2 M + 2. Sum
  the nonnegative bounds on the first half for all but one frequency.
  Select the last frequency from that history and use uniform bounds
  on the remaining bits. This keeps the relative offset estimate.
- docs/RATIONAL-CYCLE-DENOMINATORS.md. For first coefficient drops
  restricted by an interval of integer representatives and prescribed
  ends, the relative gcd law holds up to exp(eta sqrt(t)), with t
  variable bits. The sieve stops a branch at its first product above
  the cutoff. All factors at primes <= t^(1/4) of the cycle denominator
  can cancel simultaneously on exponentially many nonintegral cycles.
  Section 6 applies to any hypothetical long integer cycle without a
  first-drop assumption. At one phase there are primitive rational
  cycles matching it outside N^epsilon consecutive bits, also matching
  the stated 2-adic, 3-adic and other residues. Their denominators
  still have N-o(N) bits. The relative law never reaches gcd = Delta.
- Separate failed extension of STRICT-FOLDED-CONVEXITY. Three rows
  of folded units [509,530,553,577], [382,398,415,433] and
  [574,598,623,650] satisfy the local folded equations with common
  clocks 2 then 1 (take m = 175 for the range). All have positive
  second differences. The third differences go from -1 to 0 to 1.
  A sign argument for third differences needs extra global input.
  These are local edges only.
- Lean 4.33.1 checked lean/SurvivorProgressions.lean, 17 printed roots
  with standard axioms, no native decisions. Includes arithmetic for
  §§4–6 and the offset, rotation and difference identities. No formal
  probability bound or asymptotic proof. The Rust replay is
  src/bin/survivor-progressions.rs, stdout only. Direct check of
  278,528 starts, 642,048 displacement tests, 6,192 rational cycles
  and other finite checks in §8 of the progression note and §7 of
  the denominator note. Six tests in the new binary passed in debug
  and release. Full cargo test --release --locked --jobs 1 passed
  70 tests. No Python, new dependency or verification record.
  ATTEMPT.md, MEMORY.md had pre-existing staged changes left intact.


2026-12-13, SESSION HANDOFF

- Pausing the research at Jean's request. No positive-integer
  counterexample or full proof. ATTEMPT.md §§2–3 summarize the
  results and open issues. The ten new notes distinguish written
  arguments, external inputs, kernel lemmas and native finite checks.
- Final checks passed on the 12 new Lean files under Lean 4.33.1.
  The full cargo test --release --locked run passed 64 tests and
  rustfmt --edition 2024 --check passed on the eight new binaries.
  Reproduction commands are in ATTEMPT.md §5. No new dependencies.
- The moving-target obstacle remains for divergence. Small inverse
  mass at each fixed integer does not bound the contribution along
  a target that moves with the depth. The partial cycle exclusions
  leave wider cycles and an ineffective range of periods open.


2026-12-12, NUMERICAL FREQUENCIES AND A FINITENESS CONSEQUENCE

- docs/FOUR-BLOCK-TRAJECTORIES.md §7. For sufficiently large m,
  among n distinct consecutive odd iterates >=m, more than n/900
  exceed 3m if n>=m^.333. More than n/1050000 exceed 3.116m if
  n>=m^.3333. The p-adic subspace theorem is still needed. The
  frequency bound for all but finitely many primitive positive
  cycles uses the additional external preprint arXiv:2611.30820,
  Corollary 1.2, not replayed here. No relation of its ineffective
  threshold to the finite period cover, no all-period exclusion.
- For 2<=C<=4 put t=log_2(C/2), b=log_2(3/2). The fourth moment
  exponent per block digit is min(t,b) log_2 6 + (t-b)_+ log_2(5/2).
  With ordinary endpoints and fraction rho of flagged indices, add
  H_2(rho)+4rho bits per time in the 4 blocks. Rechecked Lean
  FourBlockTrajectories, now ten kernel roots and one native count.
  Rust four-block-trajectories passed four tests and full replay.


2026-12-12, REPEATED PIECES AND A LINEAR DESCENT HORIZON

- docs/DICTIONARY-COST.md. Given fixed A>=0, 0<eta<=1 and any real
  K>1+(log_2 3)(A+1), if the first ceil(K*n) shortcut bits of x
  have at most A*n distinct length-n factors, n=floor(log_2 x),
  some state by then falls below x^eta, for sufficiently large x.
  Written and ineffective via the p-adic subspace theorem. rStation
  173 already has the qualitative version for rational sources.
  Does not handle high factor counts.
- For positive inputs >=2^(cN), log x=O(N), cut N bits into O(1)
  variable pieces. N+v2(x_N) <= log_2(x/3^v3(x)) + sum log_2 d
  + o(N), d distinct 6-free parts of nonzero piece offsets. Choose
  a basis of shifted monomials by increasing real log growth, tied
  x entries first. Every shift of x survives, and replacing the
  interior ones by shifts of 2^N*x_N/3^J is triangular at 2. Last
  copies of ceil(n/2)-factors cover <=p(n)+n-1 positions. Cut the
  images at all endpoints. For log upward excursions o(N) this
  bounds repeated n-factor starts by log_2 x+o(N) when n=Theta(N).
- lean/DictionaryCost.lean passed seven kernel roots. Rust
  dictionary-cost passed three tests and replayed all 917506
  word-scale pairs through length 15 plus actual orbit identities.


2026-12-12, FOUR BLOCKS OF ODD ITERATES

- docs/FOUR-BLOCK-TRAJECTORIES.md. For large m any n>=m^(199/400)
  distinct consecutive odd iterates >=m spend a positive fraction
  above 81m/16. In [m,4m] the length is below m^.434. In any interval
  of X<=m consecutive starts, at most X^(.4974+o(1)) can stay >=m
  through 4 ceil((log_3 X)/3) odd steps starting in [m,81m/16]
  with only o(log X) visits above the band. Exponent .4335 for 4m.
  Written, ineffective via the p-adic subspace theorem, no finite
  floor. These results allow shorter segments and wide cycles.
- Fold the odd steps, group the mechanical clocks as 2,1,2,1,2
  with or without an extra 1,2. At 81/16 only the first positions
  of the first two clock pairs can attain the highest layer. For
  each of 49 possible windows of 48 groups, signed quadruples giving
  zero offset mod 3^length number < 2^585 * 15^(extra pairs).
  Apply SURVIVOR-ENERGY separation to each of four blocks, Hölder
  at fourth powers. This improves the asymptotic height condition
  for spread below four in the next entry.
- lean/FourBlockTrajectories.lean passed seven kernel roots and
  one native count. Rust four-block-trajectories replayed (largest
  ceiling 965470 ppm, cut 9) and passed all three tests.


2026-12-12, STRICT CONVEXITY AND A FINITE SPREAD-FOUR EXCLUSION

- docs/STRICT-FOLDED-CONVEXITY.md. For any nontrivial primitive positive
  integer cycle with k<=2^16000 odd steps, M>4m and S>2. Uses Barina's
  external convergence below 2^71, a native integer cover and written
  reductions. At every period S<=2 is equivalent to M<4m and would
  imply 4m>=3k²-k. Asymptotically m>=k^(2.172958...-o(1)) via entropy
  of differences of random short shifts. No floor for these latter
  conclusions. No exclusion for all larger k or divergent trajectories.
- Fold into [2m,4m) and extend by Y_(j+k)=2Y_j, c_(j+k)=2c_j. Rank
  rotation p=N-k gives 2Y_(j+p)=3Y_j+c_j with c_j in {1,2} at base.
  Gaps g_j increase strictly even through the seam. A nonpositive
  second difference could first become positive only at a tie at k-2.
  Following that tie back to k-1 forces 2^t g = 3^D(g+1), t>=3,
  impossible mod 8. In any cell of L common past clocks the gaps
  have <=7^r 3^(L-2r) residues mod 3^L, r=floor(127(L-1)/306).
  Their widths SUM to <=g_0 over the cells by strict order.
- lean/StrictFoldedConvexity.lean passed nine kernel roots. Separate
  lean/FoldedGapCover.lean passed kernel extraction, constants and
  reciprocal Farey argument and native certificate. Rust folded-gap-cover
  and its four tests passed (54 floor rows, 16925 gap rows, closest
  at k=137528045312, L=18, ceiling 937997 ppm). Commands in ATTEMPT §5.


2026-12-12, COLLISION ESTIMATES AT LINEAR DEPTH

- docs/SURVIVOR-ENERGY.md. For nonempty G_(t,k) with k=αt+o(t)
  and L proportional to t, collision probability of v_w mod 2^L
  is <= 2^(-d_q L) when q L/2 <=t, and the largest cell probability
  obeys this bound for q L<=t. Same for top L bits of N_w. For
  fixed even q>=4 use d_4=.979, d_6=.990 and d_q=1-1/(18q)
  for q>=8. Crosses γ but does not give the strong random-value
  hypothesis of SURVIVOR-COLLISION-CRITERION §4. Upper bound on
  log2 M(t,L) at most L²/(18(t-L))+O(log t) above the density
  prediction for fixed ratios L/t<=1/7. Sign symmetric.
- Split into q/2 or q blocks of length L after a residual prefix.
  The high digit of each block is a truncated modular inverse
  contribution. A zero signed sum of q such digits leaves
  2^(σ+o(L)) possible offset sums where σ is the rise since the
  lowest prefix in that block. Use subspace separation as in
  rStation papers 28 and 30. At fixed signed offset, the next
  bits of q parity words have a forced XOR. Weight ones before
  and after the low point by z and z*3^(1/q), then use Hölder on
  the Fourier side. Written and ineffective. Collatz still open.
- lean/SurvivorEnergy.lean passed with eight printed kernel roots.
  Rust survivor-energy passed the three tests and replay (2838
  block tests, 46 full histograms). Commands in ATTEMPT §5.


2026-12-12, POWER SAVING BEYOND THE BINARY HORIZON

- docs/THREE-BLOCK-SURVIVORS.md gives M(2L,L) << 2^(15L/8).
  In any interval of X consecutive positive starts, at most
  O(X^(15/16)) do not drop below themselves through 3 ceil(log_4 X)
  shortcut steps. Applies to ordinary and coefficient stopping. Written,
  unrefereed, ineffective via the p-adic subspace theorem. Nashida's
  earlier improvement (Zenodo 22986641, repository harappa/collatz-terras-
  bound-improvement) uses a different bilinear argument. No priority claim.
- Split into A,B,D length L, weights a,b,d. At fixed a,b the high L
  bits contributed by A and by B determine D up to a carry, via a
  triangular permutation of their sum. For one high digit the offsets
  c differ by at least 2^(L-o(L)) by the subspace theorem at 2,3 and
  infinity. The two multiplicities are at most 2^o(L) times 3^a/2^L
  and 3^(a+b)/2^(2L). Tensor the 8/7 by 8/7 two-point inequality
  with weight (4/3)^d. The final exponent on X before rounding is
  about 0.9374905. The result is sign symmetric and still permits
  infinitely many survivors. Collatz remains open.
- §5 gives O(X^(15/16)) distinct pairs (T^n x,J_n(x)) from ANY X
  consecutive starts for n>=14 log2 X. A variable slack K costs
  K^(13/25) for labelled endpoints after retaining only the distinct
  first-block records (r_A,(P u_A+c_A)/m^3). Nine first-drop cuts
  with d_{i+1}=11d_i/4+1/80000, d0=0, pass 1/16. Thus this packing
  exponent holds on nonrepeating orbits, cycles and any collection of
  distinct odd-clock classes. Related rStation papers 28 v3 and 30 v2.
- lean/ThreeBlockSurvivors.lean passed (17 printed kernel roots,
  including the polynomial two-point inequality and exact margin).
  Rust three-block-survivors passed the four tests and replay. At
  L=12 the first aligned block has 286581 survivor starts at time 24
  and 128567 at time 36. Commands in ATTEMPT §5.


2026-12-12, AFTER THE INITIAL RISE

- docs/INITIAL-RISE-COMPARISONS.md. At x = 2^t*m - 1, m odd, take
  N >= t odd steps with H=N+E halvings. If t>E and t+2>=3E, the
  existence of any unit beating the extremal comparison is equivalent
  to one of the E-1 smaller starts 2^(t-d)*m-1 (1<=d<E) reaching
  the same odd endpoint with H-d halvings. Thus such a comparison
  implies ordinary merging descent in this range. The proof reflects
  the competing trajectory through a multiple of 3^(N-j) and uses
  a two-step bound for 3u-1. Negative trajectories for other kinds
  of smaller-source comparisons also appear in rStation 337 and 339.
- For odd t in [R,2R) the fraction of 2^t-1 passing every comparison
  completed through t+floor(log2 R) shortcut steps has order
  1/sqrt(log R). A binary affine offset B from the anchor -1 has one
  maximal-weight word per value. The lower bound counts a central
  weight. The upper bound uses Leen's synchronization method on v
  and 9v+8, given in full for this pair. There are infinitely many
  explicit long survivors from 3^t = -5 modulo 2^(L+1). These
  estimates leave both the Mersenne family and Collatz unresolved.
- lean/InitialRiseComparisons.lean passed, seven printed kernel
  roots on the integral comparison, threshold and lift inequality.
  The Rust binary initial-rise-comparisons passed all four tests.
  The offset union and power enumeration agree to length 18. The
  union has 7,043,293 values at length 26. The reduction and
  asymptotics are written, with commands in ATTEMPT §5.


2026-12-12, EXTREMAL UNIT PREDECESSORS

- docs/EXTREMAL-PREDECESSORS.md. For odd units x,w meeting after
  j common accelerated steps, the smaller of x/2^H_j(x), w/2^H_j(w)
  wins. Each common-time class has one unit winning all its comparisons.
  On escape this maximizes the infinite correction product K(x)/x.
  On cycles compare to the cyclic member and bound the accumulation
  on a simple preperiod by a harmonic sum. The qualitative packing
  proof here needs no external floor. Collatz iff 1 is the only such
  unit. The criterion remains unresolved.
- The optimum z of the next class either equals Sx with h(x) <= 4
  or is 3*2^d*x+c with d>=1 and 0<c<2^d coprime to six. The signed
  changes h or -d sum to the total halving count around a cycle of
  classes. All optimizers follow least unit predecessors backwards
  for the first three steps. For the finite test at terminal 19,
  the best depth-three and depth-four starts are 709 and 59, so
  a switch already occurs. They do not represent a counterexample.
  The density of passing depth n is exponentially small. The units
  2^t-1 with odd t still pass depth t-1.
- lean/ExtremalPredecessors.lean passed (8 printed kernel roots).
  The exact Rust binary extremal-predecessors passed its three tests
  and computed all 9,565,938 terminal unit residues at depth 14,
  including 905,228 changes of branch of 25 types. No crate added.
  Existence and the infinite deductions are written. See ATTEMPT §2.3.
- In docs/SYNCHRONIZED-PACKING.md §5 the least odd members m_b also
  have interclass K exponents at most four. Compare m_b and the least
  unit u_b via 4*m_b+1. When h(m_b)=2 we have S m_b=u_(b+1).


2026-12-12, AFTER SYNCHRONIZED PACKING. TIME SPENT IN A NARROW BAND

- docs/NARROW-TRAJECTORIES.md. There exist epsilon, delta > 0 such
  that for large m every n >= m^(1/4 - epsilon) consecutive distinct
  odd iterates all at least m have at least delta*n states above
  (667/250)m. Also a uniform positive fraction of every nontrivial
  cycle exceeds (667/250) times its minimum. No effective values for
  the fractions. This allows wide excursions and fast escape.
- Fold at powers of two. Off the exceptional high times the forcing
  is a single bit on a phase interval of length < .416. Exceptional
  times cost o(log n) bits in a logarithmic history if their frequency
  tends to zero. For neighboring convergent denominators n^A and n^B
  the rotation has entropy increments on [0,A] and [A+B-1,B] in units
  of log n. Independent signed differences give the union of shifted
  intervals. For A > .58 and B > 1.5, alias modulo 3^L around m/n^.192.
  A second derivative estimate shows almost all residues still separate.
  For short cycles apply signed differences on one window of length
  the reduced denominator of the average halving count.
- lean/TrajectoryScaleBounds.lean passed (8 printed kernel roots) for
  the folded edge, run cost and numerical and interval inequalities.
  The analysis is written. The segment result needs the logarithm
  estimate with its external input. The cycle result also uses the
  maximum bound with its finite and external inputs. See ATTEMPT §§2.3–4.


2026-12-12, AFTER THE MASK RESULT. SYNCHRONIZED ODD-STEP PACKING

- docs/SYNCHRONIZED-PACKING.md addresses the survey's predecessor
  packing observation. On all nonconverging odd starts, quotient by
  S^j x = S^j y for some COMMON number of odd steps. Sum 1/m over the
  least odd m in each class. The total over all components is < 1/4,
  assuming Bařina's external verification below 2^71. There is no
  predecessor-density premise. This bounds one full escaping orbit per
  component and all extra cycles together. It permits infinitely many
  rapidly growing classes. No proof or counterexample to Collatz.
- Proof idea from the product comparison of rStation 217, applied to
  an injective quotient. The mean halving cost over all class minima
  below X is at most 317k/200 for k odd steps. A 16-bit prefix is
  excluded if its endpoint residue occurred at smaller total cost.
  Integrate the resulting Pascal bounds against dX/X^2. Native Lean
  and Rust independently give 247902217046/10^12 after rounding upward
  over 349 octaves. Tail < 1/5000. SynchronizedPacking.lean passed with
  only standard kernel axioms. SynchronizedPackingReplay.lean passed
  with two native roots and a kernel harmonic check. The Rust binary
  synchronized-packing passed its replay and three tests. No new crate.
  The interpretation and infinite estimates are written.
- On escape, K(x) = x times the product of the odd-step correction
  factors lies between x and 12x/11. Inside a class K ratios are
  powers of 2. For the least unit per class along a component the
  change of K is 3/2^D with 1 <= D <= 4. These minima need not be on
  one trajectory. The 4 does not bound arbitrary valuations. The
  reciprocal of K extended by zero to eventually periodic components
  is a square-summable homogeneous solution. See §5 for the exact laws.


2026-12-12, AFTER THE SURVEY. ALL INDEPENDENT 21 -> 12 MASKS

- No proof of the conjecture or counterexample. A written result in
  docs/FULL-MASK-EXCLUSION.md excludes every independent 21 -> 12 mask,
  including N > 10^4000. Any nontrivial positive integer cycle has
  discrepancy span S > 177/125 and odd extrema 250 M > 667 m. The
  argument gives no exclusion of larger spans or of divergence.
- The source of the order and signed-difference method is Baton Relay,
  https://rstation.ai/problems/collatz/papers/259, §§2.1–2.4. The paper
  claims a stronger threshold. Our derivation uses the local 21/5
  logarithm estimate and finite cover, with single-column entropy bounds.
  For X the folded scale and k the odd period, signed sums encode
  successive ranks at scales X/k^i. The entropy of one combined column
  is bounded by its variance via Parseval. This bypasses the old 3.82
  threshold on the irrationality exponent.
- Lean 4.33.1 passed lean/MaskStencilBounds.lean (12 printed roots,
  kernel only, combined-column recurrence, congruence, order, selected
  inequalities). ExplicitLogConstants, MaskResonance, and
  MaskResonanceExtended passed including their native checks. The Rust
  verify-explicit-log-gap --cover replay passed all 7,726 accepted rows
  with minimum gap margin floor 13. Commands in ATTEMPT §5. The entropy,
  real analysis and cycle deductions are written. The project logarithm
  proof still uses Rosser–Schoenfeld and the small-period argument uses
  Eliahou and a published computation. No verification record rewritten.
- Correction to the survey reading of Slitni (Zenodo 24920727). The
  uniform fixed-barrier estimate evaluated at the least counterexample
  is Lemma 17.4. Lemma 17.3 uses a predecessor hypothesis.


2026-12-12, LATER: A SESSION WITH THE GOAL "SOLVE THE CONJECTURE" (Fable 5.2)

- Outcome: no proof, no counterexample, no new theorem. No source, Lean
  file, verifier or record changed. Lean 4.33.1, the release build and
  `cargo test --release --locked` were checked and pass.
- Five angles were worked through on paper and each ended at a barrier this
  repository already records. They are listed in ATTEMPT.md section 4,
  paragraph "Angles examined on 2026-12-12". Read that paragraph before
  trying a lattice or determinant argument, a number-field form of the
  cycle equation, averaging over frequencies, or coalescence of consecutive
  integers.
- Jean pointed to the Lean proof of the Riemann hypothesis for Dirichlet
  L-functions (Levent Alpöge with Claude, released 2026-11-20; certified by
  the Lean FRO and the Mathlib Initiative on 2026-11-21; expositions by
  W. Banks, arXiv:2612.09198, and M. Rubinstein). He asked whether Collatz
  is the same kind of problem. Answer given: the first move carries over
  (a one-sided bound suffices, here through positive lower density of
  predecessors); the second move, an exact lattice inequality, has no known
  Collatz counterpart. The last two sections of Banks's paper were not
  read.
- Literature to 2026-12-12: no accepted resolution of Collatz. Two
  preprints were read through a fetch agent and from the PDF text; they are
  external and unreplayed here.
  - arXiv:2611.39424 (Petojević and Tamura, 29 Nov 2026). The probability
    that `n` and `n + c` have not merged after `n` steps has order
    `n^(-1/2)`, with explicit two-sided bounds; the standard case is
    credited to Leen. Liouville property and ergodicity are proved again.
    Its Remark 8.6 says all of it transfers to 3x-1 by `z -> -z`. It cites
    Leen for the existence of natural density of every set invariant above
    a finite threshold. Its Problem 14.5 asks whether the three known 3x-1
    basins have densities summing to one and says existence of the
    densities does not imply it. That is the 3x-1 form of this project's
    gap.
  - arXiv:2608.27617 (Tavares, 27 Aug 2026). Proves Wirsching's Conjectures
    1 and 3. Uniform positive predecessor density `c/a` now follows from
    his condition (star 3) alone, which is open.
- Consequence drawn in this session (written here, not checked): with the
  positive-lower-density theorem and Leen's theorem, Collatz is equivalent
  to a zero-one law for the natural density of invariant sets. That law is
  false for 3x-1. So no argument that is unchanged under `n -> -n` can
  prove it, and the tools above are all of that kind.
- Jean then asked for a search of recent papers in neighbouring fields.
  Five search agents ran on 2026-12-12 (transcendence; times-2 times-3
  dynamics and digits; random affine walks; computability, rewriting and
  machine-found proofs; 2026 Collatz papers and solved analogues). Result:
  `reports/Neighbouring fields survey 2026-12-12.md`. Read its first
  paragraph and its section "What this changes in this repository's
  picture" before planning. In short:
  - No result found proves either half of the conjecture. Every density,
    mixing and coalescence result found also holds for 3x-1.
  - Claimed elsewhere, unverified here: Wirsching's (star 3) and a uniform
    predecessor count `c X / a` (El Jaouhari, Zenodo 24143728); natural
    density of invariant sets (Leen, Zenodo 23269488); a fixed-barrier
    bound with exponent 3.5e-6 (Nashida, Zenodo 22986671).
  - A sign-symmetric sufficient condition exists (Slitni, Zenodo 24920727,
    Lemma 17.3): a fixed-barrier bound uniform in the endpoint with
    exponent above 1 and an effective constant. It needs control of parity
    words past the binary horizon, which is this project's gap.
  - A Fourier bound on survivor sums is translation invariant, and the
    words of -1 and -5 are survivor words. So such bounds can save a power
    in counts and can never prove an empty window.
  - Sources are mostly unrefereed and AI-written. The agents read
    statements, not proofs. Four searches were cut short by a usage limit.
  - The agents' downloads are under `/tmp` (`/tmp/lit-rewriting`,
    `/tmp/claude-lit-affine`, `/tmp/litsearch-data`, `/tmp/lit-dl`,
    `/tmp/litsearch/dl`). They are untrusted and will not survive a
    reboot.
- claudianDB holds two false facts dated 2026-10-13 ("Lean proves the
  Collatz conjecture", "Collatz conjecture is proved in Lean"). Jean
  allowed their removal; `delete_entity_edge` answered "edge not found"
  for both although search lists them; Jean then tabled it. They are still
  there.

2026-12-12: LOW-VALUE LANES REMOVED FROM THE WORKING TREE (read this first)

- Jean asked which parts of the repository add little toward the
  conjecture (no significant help, duplicate work, or Lean statements that
  give only a weaker bounded answer) and wanted them deleted, because
  reading them costs agents too much context. Seven reviews, one per group
  of lanes, read the statements and scope sections (not the proofs). Each
  concluded that its group did not move the conjecture forward.
- Removed: 2,863 files, about 43 MB. Base commit 8a37a48 holds everything.
  Later that day Jean changed the rule in CLAUDE.md so that Claude may run
  git write commands when asked (author stays Jean, never Claude), and
  asked for a pull request: branch `cleanup/remove-low-value-lanes` into
  main. The audit, with
  the tier of every file: `collatz-context-summary/low-value-audit.md`
  and `low-value-audit-paths.tsv`.
- Gone: the session transcript, MEMORY_1 to MEMORY_11, the Python-removal
  and Rust-port records, the Lean 4.33.1 migration logs; the counterexample
  search, the residue sieve and the July ax+c study; the minimum lanes, the
  return/deficit/clock lanes and the record/profinite lanes; the early
  aperiodic lanes (ranking functions, Buchi, coalescence, inverse tree), the
  density and weighted lanes with the replay of the external
  predecessor-density proof, and the restricted cycle families. What each
  found and why it stopped is condensed in ATTEMPT.md section 4.
- Kept: the survivor lane whole (notes, both Lean files, challenge files,
  comparator, verifiers, records, tests/lean-hostile); FirstPassageCount and
  the power-saving descent note; CoefficientStopping; the natural-density
  note; the cycle core (explicit log gap, narrow masks, resonance, span
  bound) with the six notes its proofs cite; orbit packing; the two
  obstruction notes that motivated the survivor lane (as notes only); the
  survey in reports/ and research_notes/; CollatzAffine,
  CollatzContradiction, CollatzCycleCriterion, CollatzPacking,
  CollatzRepetition.
- ATTEMPT.md and README.md were rewritten short the same day (ATTEMPT.md
  from 269 KB to 17 KB). The kept notes in docs/ were NOT edited, because
  records pin their digests; they still link to some removed notes.
- Rust: src/lib.rs now only declares the shared modules. Cargo.toml lost
  `default-run`, the `z3` feature and the `search-graph-ranks` entry.
  `cargo build --release --locked --all-targets` and
  `cargo test --release --locked` pass; Cargo.lock is unchanged. 19
  programs are left in src/bin.
- Records: 25 are left, with no stale pin between records; 17 have a
  program. All 17 were run in a private copy
  (`reverify-records --copy DIR --mode as-is`, Lean 4.33.1 first on PATH):
  16 passed. `verify-coefficient-stopping` stops, because it re-hashes the
  files of its parent record conditional-fourier, which is gone; its Lean
  file still compiles. All 26 smaller kept Lean files were compiled directly
  as well, and the ballot file through its verifier.
- A mistake of mine, repaired the same hour: `verify-first-passage-count`
  re-hashes every file that the record of power-saving-descent pins, and
  four of those belonged to the removed profinite lane. I put them back
  byte for byte from 8a37a48: `lean/SyracuseEnergy.lean`,
  `lean/ProfiniteErgodicity.lean`, `results/syracuse-energy/verification.json`,
  `results/profinite-ergodicity/verification.json`. They are kept only as
  pinned files. RULE: a verifier may check its parent's pins too, so before
  removing a file look at the pins of the parent records, not only at the
  record's own.
- Five records without a program pin notes that are gone (packing-bootstrap,
  mask-decoder, folded-density, structural-restrictions, syracuse-energy).
  They are history.
- Still true from the Python removal (2026-12-01 to 12-03): no Python is
  left. Before editing a document or a source, run
  `cargo run --release --locked --bin record-dependencies -- --pinned-by PATH`,
  and do not write again a record that another record pins. Lean 4.33.1 is
  at `~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`; give that
  path with `--lean`, or put its directory first on PATH
  (`src/lean_kernel.rs` calls plain `lean`; the elan proxy needs HOME and
  some verifiers clear the environment).
- Not tracked: `__pycache__/` (compiled files of Python sources that no
  longer exist) and the two GPU binaries `collatz_gpu` and `universal_gpu`
  were deleted the same day at Jean's request. They are not in git; the
  CUDA sources `collatz.cu` and `universal.cu` are, at 8a37a48. `target/`
  was left alone.

2026-12-01, LATE EVENING (UTC): THE LEAN COMPARISON, A NEW LEAN THEOREM,
MORE PYTHON REMOVED (read this first; the block "EVENING: STATE AFTER
THREE THINGS" below is older and still describes items A to C).
The work of this block, and the seven files of the second review (block
below, B5), were committed and pushed to origin/main late on 2026-12-01
(UTC) at Jean's request ("you can go ahead and commit and push the
work"), in three commits on top of 439c122 whose subjects begin
"Survivor lane: Lean files compared with challenge files", "Remove four
more Python verifiers" and "Handoff notes"; see `git log`. Anything
changed after those commits is uncommitted until Jean says so.

D. THE COMPARISON WITH A CHALLENGE FILE (new check of the two Lean files).
- Files: lean/challenge/SurvivorBallotBounds.lean and
  lean/challenge/SurvivorLocalLaw.lean (definitions copied word for word,
  root statements with `:= sorry`); tools/lean-compare/Compare.lean (the
  program; its header says what it does); `compare`, `compare_files`,
  COMPARE_SHA256 in src/lean_kernel.rs; src/bin/verify-lean-comparison.rs
  with results/lean-comparison/. Both lane verifiers call `compare` and
  pin the challenge (CHALLENGE_SHA256 in each) and the program.
- WHEN A LEAN FILE CHANGES: add or change the statement in the challenge
  by hand (the statement up to its `:=`, then `:= sorry`; definitions
  word for word), re-pin CHALLENGE_SHA256 in the lane verifier, run
  `--lean-constants` for the roots, and if Compare.lean changes re-pin
  COMPARE_SHA256. verify-lean-comparison checks the text of the
  challenge against the Lean file. There is no generator in the repo
  (the one used was a scratch script).
- A referee (Opus, asked to break it) DID break the first version: a file
  importing only Init, with one `#eval`, compiled itself again, replaced
  the proof of `bad : False` by a forged term (a free variable whose
  stored data bit denies it) and wrote that compiled file in place of
  its own; the kernel in the comparison accepted it; PASS also against
  roots `1 = 2`, `2 = 3`, no axiom reported. The sandbox does nothing
  against it (the writable folder is where the forged file goes).
- Answer: Compare.lean now builds every name, level and term again from
  its parts before the kernel sees it; a free variable or metavariable is
  a failure; names are printed without control characters. The referee's
  two files are tests/lean-hostile/forged-compiled-file.lean (RUNS
  PROGRAMS WHEN COMPILED, inside the sandbox) and newline-in-name.lean:
  21 hostile files now, all fail the comparison. The program's self-test
  builds the forged term and requires: accepted as it is, rejected after
  rebuilding.
- STILL TRUE AND STATED IN THE NOTES: the comparison is NOT a defence
  against a file that runs code while it is compiled (such a file chooses
  the compiled file that is judged; a file malformed at the memory level
  could still mislead the program). The changed version has NOT been
  refereed. The scan of the text (first check) rejects `#` commands in
  the recorded file; the two checks lean on each other.
- Run times now: verify-survivor-ballot-bounds 2 minutes,
  verify-lean-comparison about 3 minutes, every-length verifier 22 s.

E. NEW LEAN THEOREMS in lean/SurvivorBallotBounds.lean (57 roots, digest
953ef6e5...): `NC_begin_zero` and `zero_probability_uniform`: under the
two hypotheses of zero_law_uniform (for S = s + 1) some completion from
(s, k) begins with a zero, and those that do number at least 49/505 of
all. This is the form in which Lemma 2 of the uniform note is used; the
note and the ballot note say so. NOT read by a referee.

F. PYTHON REMOVAL. Jean, 2026-12-01: "the eventual goal is to get rid of
the Python files and pythond verifier entirely , so that we just have
Rust and Lean and markdown files in this repo". State: 128 Python files
left (122 without a Rust file, 6 with one but blocked).
- Batch 3 (results/python-removal/2026-12-01-batch-3.json): new Rust
  pair src/bin/verify-explicit-log-gap.rs (identical output with and
  without --cover, apart from `seconds`); verify_explicit_log_gap.py and
  verify_mask_resonance.py removed; the four records that named them
  (explicit-log-gap, mask-resonance, narrow-cycle-masks, mask-span) name
  the Rust sources and are consistent with one another.
- Batch 4 (…-batch-4.json): three small verifiers were ported by three
  Sonnet agents, each in a private copy, about 70k tokens and 2 to 4
  minutes each, all three identical on the first delivery. Removed:
  verify_adaptive_inverse_barrier.py, verify_half_slope_descent.py.
  KEPT: verify_uniform_inverse_branching.py (Rust pair and parity record
  exist) because of the next point.
- RECORDS DEPEND ON RECORDS. 112 of the 158 results/*/verification.json
  name another one, and the verifiers check the pins of the records they
  build on. Regenerating one record makes every record downstream stale
  (61 downstream of uniform-inverse-branching; up to 96). 26 records
  already had a stale pin of another record (34 pins), all from commits
  of 2026-11-29 or earlier. TOOL: `cargo run --release --locked --bin
  record-dependencies` (src/bin/record-dependencies.rs, Rust only)
  prints, for every record, its program, the records it names, the
  number of records downstream, its stale pins by kind, and an order in
  which every record comes after the records it depends on; `--stale`
  makes the exit status 1 if a record pins another with a stale digest.
  CONSEQUENCE: port first, then ONE re-verification of all records in
  dependency order; a verifier with dependents cannot be switched alone.
- Scratch helpers (outside the repo, may be gone): pyremoval/switch3.py,
  pyremoval/integrate_port.py; the port brief is in the session
  transcript. The acceptance test is: stdout and every written file
  byte-identical except the time, the temporary path and the entry for
  the program's own source.
- JEAN'S ANSWERS, late 2026-12-01 (UTC): "you can go ahead and commit
  and push the work" (done, see the top of this block); "same values is
  enough" (for the four original ports analyze.py, verify_universal.py,
  verify_frontier.py, search_counterexample.py: they may be removed on
  equality of the result values, without byte-identical output); "Only
  the Python files are meant to go" (.cu, .sh and logs stay).
- BATCH 5, AFTER THE PUSH, UNCOMMITTED (…-batch-5.json): the four
  original ports and bench/compare.py are removed (123 Python files
  left: 121 without a Rust file, and verify_uniform_inverse_branching.py
  and verify_record_residue_second_order.py with one). Value comparison
  made fresh in a private copy and recorded in
  results/rust-port-validation/value-parity-2026-12-01.json. The test in
  src/bin/analyze.rs that ran analyze.py now reads reference outputs of
  that program in tests/fixtures/analyze-python-reference/. README,
  RUST-PORT.md, REPORT.md and COLLATZ-EXPANSION.md give the Rust
  commands. CLAUDE.md and AGENTS.md still list the four pairs as examples
  of the rule; they are Jean's files and were left alone.
- numpy is not installed on this Mac, so verify_profinite_ergodicity.py
  cannot run here (ask Jean before installing anything).
- STILL OPEN, FOR JEAN: whether to fan out the remaining ports to
  parallel agents (cost, rough: 70k to 150k tokens per file) or continue
  a few per session (the default until Jean says); the stale-pin lane
  record-residue-response (block below, item C).

The positive-integer Collatz conjecture remains unresolved. Nothing in
this block is a step towards it; D is about how the Lean files are
checked, E completes a formal statement, F is housekeeping.


2026-12-01, EVENING: STATE AFTER THREE THINGS (read this first; the
block "LATE: STATE AT A USAGE-LIMIT STOP" below is older, and its
paragraph "ONLINE RESEARCH" is superseded by item A here).
origin/main = 439c122: three commits made and pushed at Jean's request
on 2026-12-01 ("commit this milestone and work that has been done",
then "you can push the commites up to main branch"): 639a900
(milestone B), 249781e (research A), 439c122 (Python removal C).
Anything changed after those commits, this paragraph included, is
uncommitted until Jean says so; that is the answer to the second review
(item B5): seven files.

A. RESEARCH (Jean's request). Five notes in research_notes/Collatz
conjecture routes survey/ and the report reports/Collatz conjecture
routes survey.md. Outcome: no route to the conjecture exists in the
literature (December 2026). Tao's black triangles ARE this lane's digit
runs, phase for phase, but the survivor walk moves parallel to the
triangle edges (critical slope log2 3), so the hypothesis "walk slope
above triangle slope" of Tao's renewal argument (Goncalves-Greenfeld-
Madrid, Theorem 1.4) fails with equality: the idea in the block below
does NOT transfer. Every estimate of the lane is the same for 3x - 1,
which has the survivors 1, 5 and 17 at every depth, so no bound on the
moduli of the coefficients can show that 3x + 1 has no survivor. The
counting results (upper ballot bound for every class, survivor count
within a factor 30, asymptotics beyond the binary horizon) were not
found in the literature; nearest is Winkler, arXiv:2609.22303. The
OpenAI repository github.com/openai/math (Jean's pointer) has no Collatz
result; its Lean results are checked with the comparator tool (challenge
file + comparison of kernel terms + axioms + kernel replay), merged into
Lean as `lake comparator` in 4.35.0; this repo pins 4.33.1. NOT DONE: a
comparator-style check of the two Lean files here (would replace the
text scan of src/lean_kernel.rs, which seven referees broke).

B. NEW MILESTONE: docs/SURVIVOR-DECAY-UNIFORM.md, verifier
src/bin/verify-survivor-decay-uniform.rs, record
results/survivor-decay-uniform/. Found by reading the report, which said
that the exponent 1/3 of the effective note is the lane's own loss, not
Yu's. (So the earlier advice in this file, "do not look for a better
rate in the random walk", was wrong.)
(1) CUT AT THE MINIMUM (Lemma 1). Every word c is, in exactly one way,
u v with u "descending" (every nonempty suffix has 3^ones < 2^length)
and v a survivor word; c is a completion from a state exactly when the
state after u is a state. Hence, exactly,
N(s,k) = sum over A, B of [(s+A+B, k+B) is a state] * GR(A,B) *
#G_(n-A-B, a-B), GR(A,B) = number of descending words with A zeros and
B ones (the Lean GR A B).
(2) ZERO LAW WITH AN ABSOLUTE CONSTANT (Lemma 2). At a state with
a >= 1 and H >= eta + 2: N(s+1,k+1) < (2 beta/(beta-1)^2) N(s+1,k)
< (456/49) N(s+1,k), in EVERY class. Proof: cut both sides; pair
through the right part; left parts are descending words (A, B) against
(A-1, B+1); the two backward ballot bounds give the ratio, because the
descent of the second left part is H - 1 - mu >= theta' > 1. The old
constant was rho_0(q) ~ q log q.
(3) CONSEQUENCE (Theorems 3, 4, Corollaries 5, 6): the proofs of the
effective note with lambda_* = 1 - (1 - 2^(-1/2)) c_*^2/(2 beta),
c_* = 49/505, and R_t = floor(J_t/310) - 1: E_t <= 40 (R_t+1)
(beta-1)^(R_t+1) <= exp(-log t/(1250 (log log t + 25.5))) for
log t >= 1e7; first nontrivial length log t about 2.8e5 (was 3e10).
Still no power saving, nothing about one orbit, same for 3x - 1. The
rate is now the number of Yu scales times a constant; a better rate
needs a better bound for the runs of h*3^(-n).
(4) LEAN: both lemmas are kernel proved in lean/SurvivorBallotBounds.lean
(new section "The cut of a word at its minimum" ... "The zero law with
an absolute constant", about 610 lines): DescAt, SurvAt, desc_take_iff,
surv_drop_iff, exists_cut, cut_unique, comp_of_cut, cut_of_comp,
countP_split, cutTerm, cutSum, NC_eq_cutSum (for 2^s < 3^k; at (0,0)
cutSum is 0 and the statement does not apply), desc_count,
twelve_nineteen, GR_shift, zero_law_uniform. The file now has 55 roots
(was 43); the ballot verifier pins the new digest, the 12 new
statements, and has the kernel evaluate cutSum at 383 arguments. Its run
now takes between half a minute and two minutes. Lean techniques that worked: state the cut
in multiplied integer form (no subtraction of exponents of 3); existence
by exists_last_min on the weights 3^ones * 2^(length - l); counting by
countP_le_gsum / gsum_countP_le (cover / disjoint parts) and
countP_split (first i letters x other letters, by induction on i).
(5) REVIEW: one independent model referee read the written note (before
the Lean proof existed), recomputed everything, found no mathematical
error; its ten wording findings are fixed. A second referee compared the
Lean statements and definitions with the two notes, with its own
transcription of the definitions on all words of length at most 12: no
error in the statements, none vacuous; four sentences false as worded
(two in the header comment of the Lean file: DescAt/SurvAt are defined
for indices beyond |c| too, and exists_cut, cut_unique and desc_take_iff
all need i <= |c|; one in the uniform note about desc_count; one about
what Lemma 1 rests on) and looser points. ALL APPLIED after the three
commits above, so these corrections (Lean header comment and digest,
both notes, ballot verifier texts, two records) are UNCOMMITTED. Lesson,
again: say exactly what a Lean statement says, with its hypotheses;
"Lemma 2 is proved in Lean" was too much, because Lean proves the
inequality only, not N(s+1,k) > 0 and not the real bound.
(6) AFTER ANY EDIT of docs/SURVIVOR-DECAY-UNIFORM.md,
docs/SURVIVOR-BALLOT-BOUNDS.md, docs/SURVIVOR-DECAY-EFFECTIVE.md, the
Lean file or a verifier source: re-run the verifier that pins it.

C. PYTHON FILES (Jean, 2026-12-01: "remove the .py files ... as long as
we have a .rs paired file"). 16 of the 22 paired files were removed from
the working tree after a fresh comparison of outputs, with the records
results/python-removal/2026-12-01-batch-1.json (12 files) and
-batch-2.json (4 files); their verification records and the links in
ATTEMPT.md, APERIODIC-ATTEMPT.md and three docs now name the Rust
programs. NOT removed, with reasons in
results/python-removal/not-removed.json: verify_mask_resonance.py
(parity passes, but verify_explicit_log_gap.py, which has no Rust pair,
imports it); verify_record_residue_second_order.py (both programs abort
on stale pins of results/record-residue-response/verification.json;
results/record-residue-second-order/ does not exist although README
links to it); analyze.py, verify_universal.py, verify_frontier.py,
search_counterexample.py (the Rust ports give the same values but not
the same output, by design; a unit test and bench/compare.py use the
Python). These four need Jean's decision. 126 Python files have no Rust
pair. The removals are in the working tree only; Jean runs git.

2026-12-01, LATE: STATE AT A USAGE-LIMIT STOP (read this first).
origin/main = 49db466. UNCOMMITTED on top of it (Jean has not said to
push): the answers to the sixth and seventh referees. Seventh referee
(checker only): the scan did not read text as Lean does
(`instance/- -/rogue`, `0instance`, `0set_option` hid words), and
`variable (inst : LE Nat := ..)` leaked a rogue instance. Fixed: comments
become spaces, a word can begin after a number, `variable` may not have
`:=` or `[`, instances are named and Lean prints their types, and
`#synth` with pp.all must return the core instance for twelve classes
(CORE_INSTANCES). tests/lean-hostile has 19 files. Notes reworded: the
scan is "the program's reading, not Lean's". 30 lib tests pass, the three
verifiers exit 0, all seven records match. NOT reviewed: these last
changes. Sections below still say "six referees / twelve files" in
places; the notes in docs/ are current.
ONLINE RESEARCH (Jean's request, same day): four researchers were started
with notes in research_notes/Collatz conjecture routes survey/. Finished:
other_routes_and_recent_work.md. Possibly unfinished: tao_fine_scale_mixing.md,
diophantine_digit_runs.md, stopping_time_counting.md. No report was
written yet (reports/ is empty). The idea to test with those notes: Tao's
proof of n^(-A) decay for Syracuse random variables has the same
geometry as this lane (black triangles = digit runs that persist under
multiplication by 3, a renewal process, white points give a gain) and
seems to use only elementary input (orders of 2 mod 3^k), not Baker or
Yu; if its triangle-separation argument transfers to runs of h*3^(-n),
the rate exp(-(log t)^(1/3)) of the effective note might improve to a
power of t. Unchecked. One researcher reports a Lean kernel soundness
bug fixed in 4.32.2 (July 2026); the repo pins 4.33.1; verify the report.

2026-12-01 CLAUDE LANE, SIXTH ITEM (same session, same goal):
LEAN KERNEL PROOF OF THE TWO-SIDED BALLOT BOUNDS.
STATUS: THE CONJECTURE REMAINS UNRESOLVED.

Jean installed Lean on this Mac on 2026-12-01 (Homebrew elan-init,
elan 4.5.0; toolchain leanprover/lean4:v4.33.1, the one in
lean-toolchain). There is NO default toolchain: `lean` works only with
the repo as working directory. To compile a scratch file, run
`cd <repo> && lean /absolute/path/File.lean` (never `-o` into the repo).
All 186 Lean files of the repo are core Lean, no Mathlib, no lakefile.

Files: lean/SurvivorBallotBounds.lean (about 3220 lines, 43 roots,
compiles in about 8 s), lean/SurvivorLocalLaw.lean (about 250 lines,
7 roots), src/lean_kernel.rs (shared checker, unit tests),
tests/lean-hostile/ (the referees' twelve hostile Lean files + README),
results/survivor-ballot-bounds/axioms.txt and
results/survivor-decay-every-length/axioms.txt (Lean's output).
Run: cargo run --release --locked --bin verify-survivor-ballot-bounds
(about 20 s), ... --bin verify-survivor-decay-every-length (5 s),
cargo test --release --locked --lib lean_kernel, or
`lean lean/SurvivorBallotBounds.lean`, `lean lean/SurvivorLocalLaw.lean`.
Commits: afbff6c has the 20-root ballot file; 49db466 (pushed
2026-12-01) has the 43-root file with completions, the zero law and the
survivor count, the stricter checker and tests/lean-hostile (11 files).
After 49db466: the instances of the ballot file got names, the checker
asks Lean for the type of every instance, a twelfth hostile file, and
the wording fixes of the sixth referee.

THE CHECKER, AND WHAT NOT TO CLAIM ABOUT IT. SIX referees each built
hostile Lean files (forged output behind a silenced warning; comment
markers hidden in strings; a rogue `LE Nat` instance; an unexpander; an
open outer namespace with `_root_` decoys; and four ways past the text
rule on instances: `[Decidable True] : LE Nat`, a `let` in the type,
`Decidable (True) |> fun _ => LE Nat`, and
`Prod.fst $ Prod.mk (LE Nat) $ Nat → Decidable (True)`). The first ones
passed ALL the checks of the time; after the digest pin the later ones
passed only the checks of the TEXT (say it that way; "passed the checks
of the time" for all of them was called false). DO NOT describe the
check as a defence against hostile Lean files, as "not trusting what the
file prints", or state what a text rule ACHIEVES; describe each rule
literally. A local instance inside a definition body still passes
everything; only reading finds it.
It is a check of ONE file: src/lean_kernel.rs accepts only the Lean file
whose SHA-256 is the constant LEAN_SHA256 in the calling verifier, then
(i) checks the Lean version against lean-toolchain, (ii) text checks
(`static_problem`): outside comments no `"`, no «», no `#`, no `@[`, not
the letters `native`, none of 45 words (sorry, axiom, set_option,
import, open, local, notation, macro, syntax, elab, class, inductive,
abbrev, _root_, ...); the header of every `instance` (up to the first
`:=`, or to an earlier line-initial `|` not followed by `>`) has no
bracket, brace, `|`, `$` or `;`, none of 17 words (let, have, fun,
match, show, by, ...), `Decidable` once, and outside parentheses the
shape: name, groups, `:`, groups each followed by `→`, `Decidable`, one
last group; the word Decidable only occurs applied to an argument; one
namespace block; footer only `#print axioms` lines, (iii) compiles a
temp copy + its own `#check`, `set_option pp.all true in #check`,
`#print axioms` per root, then `set_option pp.all true in #check` per
instance, (iv) compares each statement with LEAN_ROOTS and the SHA-256
of each pp.all statement, (v) allows only propext / Classical.choice /
Quot.sound, (vi) requires the type Lean prints for every instance to
end, after its last top-level arrow, in `Decidable ...` (`result_head`),
(vii) kernel-evaluated spot values (`by decide +kernel`) against native
counts (ballot: 165 values of G, choose, GR, 10 of GT and 383 of NC;
decay: 82 of N; one evaluation per class and pair, so 54 and 46 distinct
pairs; in both, "state" is the decay note's: (0,0) or 3^k > 2^s, k may
exceed s; say exactly what is counted, the referees recount). Unit
tests: the twelve files of tests/lean-hostile are rejected, each for its
listed reason, and the two real Lean files pass. INSTANCES MUST BE NAMED
(`instance decSurv (w : List Bool) : Decidable (Surv w) := ...`).
TO CHANGE A LEAN FILE: edit it, re-read it, then run the verifier with
--lean-constants (for example
./target/release/verify-survivor-ballot-bounds --lean-constants); it
prints LEAN_SHA256 and LEAN_ROOTS for the file as it is; paste them over
the constants in that verifier, rebuild and run. New root theorems must
first be added by name to LEAN_ROOTS (any statement) and to the
`#print axioms` footer of the Lean file. The meaning of the statements
rests on reading the definitions and the instance declarations.

REFEREES of the Lean work (independent model agents, own code):
(1) first version of the ballot file (11 roots): proves the bounds of
Theorem 1 as described; no statement vacuous; Lean m = note's m for all
classes with s <= 60. (2) the local-law file: sound, one_probability is
part 1 of Lemma 7. (3) the 20-root ballot file and N_begin_one: the 11
old statements unchanged word for word; `Walk` described correctly and
true on 93,441 random periodic walks; the backwards-walk theorems are
what the notes say (GR, goodRotR, goodRotR1 = brute force; m exists
exactly when B >= 1 and equals ceil(A - B(beta-1)) for A+B <= 40). All
three found checker weaknesses or overclaims (above), fixed each time.
(4) the completions section: proves Lemma 6 of the decay note in the
integer form described, own count for all 2,204 states with t <= 19;
five false or imprecise sentences in notes and comments (fixed) and the
`let` instance file. (5) the zero-law section: proves Lemma 5 of the
effective note in the integer form described; own exact count at all
1,859,780 qualifying states of classes with t <= 90 (largest rho/rho_0
0.047); all eleven findings of (4) resolved; one more instance bypass
(`|>`) and seven minor wording points, fixed.
(6) the survivor-count section: proves C(s,kmin) <= s #G_s <=
30 C(s,kmin) for every s >= 1 as described; own count for s <= 3000
(largest ratio 21.18 at s = 2994; 21.0205 up to 2000); the eight
findings of (5) resolved; two false sentences ("the corollaries are not
formalised" in the Lean header and README; "passed the checks of the
time"), three minor ones, and the `$` instance file, all fixed.
NOT YET READ by a referee: the last checker change (strict header shape,
instance types taken from Lean) and the wording fixes made in answer
to (6). Every Lean section has been read by a referee.

KERNEL PROVED (all lengths, natural numbers only):
- ballot_bounds / m_unique: for j < s with 2^s < 3^j there is exactly one
  m >= 1 with 3^(m-1) 2^s < 3^j 2^(m-1) and 3^j 2^m < 3^m 2^s, and
  m * choose s j <= s * G s j and (j+1) * G s j <= m * choose s j.
  m_is_largest / m_note_form: this m is the largest n >= 1 with
  2^(s+1-n) < 3^(j+1-n) (for n <= j+1, n <= s+1), the note's definition.
  (G s j = number of Boolean lists of length s with j trues all of whose
  nonempty prefixes have 2^len < 3^ones; choose by Pascal's rule.)
- goodRot_lower, goodRot1_upper (every word, every length): with Gamma
  survivor rotations, 3^j 2^Gamma <= 3^Gamma 2^s; with Gamma_1 of them
  ending in a one, 3^Gamma_1 2^s <= 3^j 2^Gamma_1.
- Walk.good_count_lower / Walk.good1_count_upper: the cycle lemma for
  ANY periodic sequence of positive naturals W with up-step ratio p/q > 1
  (q W(i+1) = p W(i)), decreasing down-steps and period ratio Q/P > 1:
  Q q^Gamma <= p^Gamma P and p^Gamma_1 P <= Q q^Gamma_1.
- rballot_lower / rballot_upper' (the walk read backwards = Theorem 5 of
  the decay note for u = 1, d = beta - 1; one = U, zero = D): with
  GR A B = number of words with A ones, B zeros, every prefix
  3^(zeros) < 2^(length), and 2^(m-1) 3^B < 2^(A+B) < 2^m 3^B:
  m choose(A+B, A) <= (A+B) GR A B and (A+1) GR A B <= m choose(A+B, A).
- completions_lower / completions_upper (= Lemma 6 of the decay note in
  integers; NC s k n a = number of words with n letters, a ones, such
  that continuing a path of length s with k ones keeps 2^s' < 3^k' after
  each letter; n = a + z): m choose(n,a) <= n NC if n > 0,
  2^(s+n) < 3^(k+a), m >= 1, 2^(m-1) 3^a < 2^n; and
  (z+q+1) NC <= m choose(n+q,a) if 2^s <= 3^k, 3^(k+a) < 2^(s+n+q),
  2^(n+q) < 2^m 3^a. Via GR z a <= NC <= GR (z+q) a (GR_le_NC, NC_le_GR)
  with flipRev c = reverse c with letters exchanged, a permutation of
  the word classes (perm_flipRev), and countP_prepend (q ones in front).
  Brute force agrees for all 1209 states of classes with t <= 16.
- zero_law (= Lemma 5 of the effective note in integers): if
  2^(S+a+1+z) < 3^(k+a+1) < 2^(S+a+1+z+q), 2*3^(a+1) < 2^(a+1+z) and
  (3(1+q))^q 2^j0 <= 3^j0, then
  NC S (k+1) (a+1+z) a <= (7 j0 + 6 q + 25) * NC S k (a+1+z) (a+1).
  Steps: NC recursion by the first letter (comp_cons, NC_succ_zero,
  NC_succ_succ); leading_ones: NC s k (a+z+1) a = sum_{i<=a}
  NC (s+i+1) (k+i) (a-i+z) (a-i) if 2^(s+1) < 3^k; NC_ones_le;
  choose_up_pow: (Z+1)^q C(N+q,Z+q) <= (N+q)^q C(N,Z); choose_ratio_pow:
  (j+b+z)^j C(b+z,z) <= (j+b)^j C(j+b+z,z); tail_bound: 3^j N_j <=
  3(1+j+q)(3(1+q))^q 2^j N_0 (a 17-variable product chain, tail_chain,
  by calc with ac_rfl); geo_sum (invariant with explicit monomials).
  Lean gets 7 j0 + 6 q + 24 (the tail bound also holds for j = a).
  Brute force: all 69,865 states with a >= 1, H >= eta+2 of classes with
  t <= 40; largest ratio seen 2.79 against the bound 66.
- survivor_count (= Corollary 4 of the ballot note, for all s >= 1 and
  with 30 instead of 97): there is K with 2^s < 3^K, minimal, and
  choose s K <= s * GT s <= 30 * choose s K, where GT s = sum_j G s j =
  number of survivors among allWords s (GT_eq, mem_allWords,
  nodup_allWords). Proof without Corollary 3: classes below K are empty
  (G_eq_zero); for the class K+i: 5 s < 8 j since 3^5 < 2^8
  (five_lt_eight), m <= 3i+3 (m_le, from the least m and 27 > 24),
  5^i C(s,K+i) <= 3^i C(s,K) (choose_decay); class_bound; geo35 sums
  (i+1)(3/5)^i with an explicit monomial invariant. Largest ratio seen
  for s <= 2000: 21.02.
NOT formalised: Corollaries 2-3, m = floor(eta/(beta-1)) + 1 with reals,
arbitrary real steps, existence/uniqueness of m for the backwards walk,
that the ceilings of Lemma 6 and the hypotheses of Lemma 5 translate as
the notes say, N (local-law file) = NC (ballot file) across the two
files, anything else.

HOW (useful for the next formalisation):
- Heights k*log2(3) - i are modelled by W i = 3^(ones i) * 2^(N - i) for
  a fixed N >= 3s: plain Nat order, an up-step is 2*W(i+1) = 3*W(i), a
  down-step 2*W(i+1) = W(i), a period 2^s * W(i+s) = 3^j * W(i). `omega`
  then does all order reasoning, treating products of powers as atoms.
- Next good index = last minimiser of W on an interval (no need for
  distinct heights). Lemma B by multiplying 2 W(g') <= 3 W(g) along the
  good indices with an invariant "2^c * W(L) <= 3^c * W(g0)".
- Rotation defined as (List.range n).map (fun i => ext w (g + i)) with
  ext w i = w.getD (i % n) false: all index reasoning is mod arithmetic.
- Double counting via List.perm_ext_iff_of_nodup + Perm.countP_eq; sums
  as hand-rolled lsum / gsum.
- Core Lean 4.33 facts: hypotheses declared with `variable` are NOT
  included unless used in the statement (pass them as explicit
  arguments); `ac_rfl` proves product rearrangements; `rw [Nat.pow_add]`
  rewrites too much, state the instance first; List.take_add_one,
  getElem?_append, perm_ext_iff_of_nodup, Pairwise.filter exist;
  List.Nodup.filter and List.Nodup.map_on do not.

SECOND LEAN FILE (same day): lean/SurvivorLocalLaw.lean (about 240
lines), part 1 of Lemma 7 of the decay note for ALL states:
one_probability: (a'+1) * N s k (a'+1+z) (a'+1) <= (a'+1+z) * [count of
completions that begin with a one]; via ratio_adjacent:
(a'+1) * N s k n (a'+1) <= (z+1) * N s (k+1) n a' for a'+1+z = n, proved
by induction on n with the first-letter recursion (N_succ_zero,
N_succ_succ). This inductive proof is shorter than the note's injection.
comp_iff links the letter-by-letter definition of completions to the
prefix description. The decay verifier now runs Lean too (6 roots, 82
completion counts of the classes (8,6), (9,7) evaluated by the kernel).
SHARED CHECKER: src/lean_kernel.rs (new module of the lib crate, two
unit tests) holds the hardened check; both verifiers call it and pin its
hash. Spot values use `by decide +kernel` (plain `decide` hits
maxRecDepth for the custom Decidable instance and is 10x slower).

THE GENERAL CORE, LEMMA 6, THE ZERO LAW AND THE SURVIVOR COUNT ARE DONE
(see above). With part 1 of Lemma 7 this is the whole combinatorial
"local law" layer of the decay argument, plus the headline count. NEXT IDEAS: (a) nothing in Lean is waiting for a
referee except the last checker change; (b) port ratio_adjacent /
one_probability from SurvivorLocalLaw.lean to NC in the ballot file, so
that one file holds everything and N = NC needs no cross-file remark;
(c) the bulk lemma (D8 / effective Lemma 6) needs Robbins and Hoeffding:
not in core Lean; Mathlib is not installed (ask Jean before installing);
(d) the analytic steps (pairing inequality) need complex numbers.
Core Lean tips from this round: `rw [Nat.pow_add]` picks the first
power sum it finds, so pass the instance (`Nat.pow_add 2 x e`);
`Nat.pow_succ` takes explicit arguments; ac_rfl does not merge numerals
(write 3 * 2 and let omega make it 6); omega evaluates literal powers
like 2 ^ 3; to feed nonlinear facts to omega, name each monomial by a
`have` equation first.


2026-12-01 CLAUDE LANE, FIFTH MILESTONE (same session, same goal):
AN EFFECTIVE RATE FOR THE SURVIVOR COEFFICIENTS AT EVERY LENGTH.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo for this milestone, no new crate.

Files: docs/SURVIVOR-DECAY-EFFECTIVE.md,
  src/bin/verify-survivor-decay-effective.rs,
  results/survivor-decay-effective/{finite-checks.json,verification.json},
  one README row, ATTEMPT paragraphs, one reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-survivor-decay-effective (about 1 s, 400 MB).
  Re-run after ANY edit of the note or the verifier.

WRITTEN (effective; the subspace theorem is NOT used; rests on the decay
note's Proposition 3 and Lemmas 4, 6, 7, 9-11, on Lemma 1 of the lineage
note, the ballot bounds, (1.2)/(3.5) of the count note, Robbins,
Hoeffding, and K. YU'S THEOREM on linear forms in p-adic logarithms):
- Lemma 4: every run [a,b] of h*3^(-n), n >= 3, has
  b + 1 < C_1 max(a, log2 h, 1) log n, C_1 = 1.17e11. No exceptional
  runs, uniform in h. From Yu (Forum Math. 19 (2007), p. 190) as QUOTED
  by Gherga-Siksek, arXiv:2207.14492, Thm 5.4: for nonzero rationals,
  v_p(prod alpha_i^b_i - 1) < (16e)^(2m+2) m^(5/2) log(2m) log 2 *
  p/(log p)^2 * prod max(h(alpha_i), 1/(16e^2)) * log B, B = max|b_i| >= 3;
  p = 2 allowed, no independence needed. The original was not opened.
- Lemma 5 (local law, polynomial constant): at a state with H >= eta+2,
  P(next letter is 0) >= 1/(1 + rho_0(q)), rho_0(q) = 7 j_0(q) + 6q + 25,
  j_0(q) = least j with (3/2)^j >= (3(1+q))^q. Via the EXACT identity
  N(s+1,k+1)/N(s+1,k) = sum_j P(a uniform completion from (s+1,k) begins
  with j ones) = expected number of leading ones. (Lemma 7 of the decay
  note had a constant exponential in q.)
- Lemma 6 (bulk on a long range): for n_0 >= 50(R+3), t >= 2 n_0,
  P(some s in [t/2, t-n_0] has H_s < eta+5 or H_s > (t-s)/2 - 2)
  <= c_1(R)/sqrt(n_0 - 1) + 21 t e^(-n_0/21),
  c_1(R) = 57 (R+5.2)(2.71R+12.3)(2R+7) 25^(R+1).
- Lemma 7 (trials): a deep stretch stays in one lineage (common top), so
  by Lemma 4 it lowers the depth by at most the factor
  Lambda = C_1 log(t+2); hence every survivor has
  J = floor(log((t-1)/(6 n_0)) / log Lambda) close positions between
  position t/2 and t - n_0 - 3, spaced by >= 3.
- Theorem 1: for n_0 >= 50(R+3), t >= 8 n_0, odd |h| <= 2^n_0,
  1 <= L <= n_0, r0 <= R: |F_(t,K)(h;L)|/#G_(t,K) <=
  c_1(R)/sqrt(n_0-1) + 21 t e^(-n_0/21) + lambda_R^J. (Also a second
  proof of decay at every length without the subspace theorem.)
- Theorem 2: E_t(h;L) <= eps_t = 40 (R_t+1)(beta-1)^(R_t+1) for
  |h| <= 2^sqrt(t), L <= sqrt(t), where J_t =
  floor(log(sqrt(t)/7)/log(C_1 log(t+2))) and R_t is the largest R with
  1e4 (R+1)^3 log^2(6R+9) <= J_t. R_t ~ 0.0766 (log t)^(1/3)/log log t.
- Corollary 3: if eps_t <= 2^-10 then |M(t,L)/P(t,L) - 1| <=
  6 eps_t^(1/10) for 1 <= L <= (1/10) log2(1/eps_t).
- Lemma 8 (added later): for s >= 500,
  0.4266 * 2^(gamma s)/s^(3/2) <= #G_s <= 80.3 * 2^(gamma s)/s^(3/2), so
  P(t,L) <= 190 * 2^(-(1-gamma)L) #G_t. In truth #G_s s^(3/2)/2^(gamma s)
  is between 9.66 and 10.97 for 500 <= s <= 2000.
- Corollary 4 (added later; BELOW THE SIEVE COUNT): M(t,L) is
  nonincreasing in L, so for L_t = floor(log2(1/eps_t)/10) and EVERY
  1 <= L <= infinity: M(t,L) <= 760 * 2^(-(1-gamma) min(L, L_t)) #G_t.
  The sieve gives only M(t,L) <= #G_t. The factor tends to zero, slower
  than any power of t; the exponent gamma is NOT improved; first below
  the sieve count at log t = 1.96e18 (L_t = 192). Checked by a second
  independent model referee (own exact code): proved; it corrected one
  false sentence about the rate and four minor points.

CERTIFIED (exact integers): rho_0 table; Lemma 5 at 218,336 states of 22
classes (identity, 10,694,560 tail inequalities, rho <= rho_0; largest
rho 2.863, so P(zero) >= 0.258 in truth); Lemma 6's counting
inequalities on six ranges (t = 1200..2400): largest n^(3/2) mu at a low
state 310..650 against bounds 6e4..8.5e7; exact P(leave bulk) 0.49, 0.31,
0.20 for n_0 = 150, 300, 600 (about 5.5/sqrt(n_0)). Floating point: the
numeric inequalities between constants; runs data (largest
(b+1)/(max(a,log2 h,1) log n) on the grid is 2.885, so C_1 = 3 would do
there); the sizes table.

REFEREE (independent model agent, own exact Python, 30 tool runs; not a
human): NO ERROR, NO SUBSTANTIVE GAP; judged Theorems 1, 2 and
Corollary 3 proved given the cited results and the quoted form of Yu's
theorem. It confirmed the quotation against the LaTeX source of
arXiv:2207.14492 (no hypothesis on p, none on independence; Yu's original
is paywalled and was not read). It checked Lemma 5 on 33 classes outside
the grid (56,930 states; largest rho 3.219 at t = 160), Lemma 6 on six
other ranges, and simulated Lemma 7 on real digits (empirical Lambda
2.0). Ten MINOR findings, all fixed (wording of two summary bullets;
dependency list; "at least j ones"; the high states use ONE Hoeffding
bound per s; the O(1) in the lineage theorem; one unjustified trivial
step in Corollary 3; the label of the last sizes column; numeric
inequalities that the note called checked are now asserted by the
verifier, as is the first inequality of (4.1); which t the products
belong to). Fixes not re-read.

SIZES (do not oversell): J_t >= 48278 needs log t >= 3.93e6; eps_t < 1
needs log t >= 3.2e10 (t has 1.4e10 decimal digits); Corollary 3 needs
log t >= 4.7e11. No power saving. Depth at most about (log t)^(1/3).

DO NOT CLAIM OR RETRY:
- Not testable by any computation; the verifier checks counting lemmas.
- The value of C_1 rests on a secondary quotation of Yu's theorem.
- Nothing at depth proportional to t; verbatim for 3x-1; no orbit.

THE "LEVELS" PICTURE (heuristic, worked out this session; explains why
the rate is stuck at the Diophantine input):
Along a lineage, r = (depth of the scan point) - (bottom of its run)
equals H_p - H_* + O(1), where H_p is the walk's height and H_* a
constant of the lineage. So in height coordinates every lineage is a
horizontal LEVEL H_*, alive for a range of columns; its top rises with
slope beta per column, so the walk can enter a lineage only through its
top and leave only through its bottom or when the lineage dies (then the
next column alternates and gives a bottom point). Each run is born as a
run of length 1-2 at its top and grows by beta per column while 3 | q.
The walk is silenced exactly while it is >= 2 above the nearest level
below it. Heuristically levels are dense (every O(1) heights) and the
gains happen every few steps (rate 2^(-0.07 t) observed). The only
proved facts about the sparsity of levels are: subspace theorem (a
lineage's height extent is <= eps*t; ineffective) and Yu (extent
<= C_1 * depth * log t; only useful near the end of the corridor, one
trial per multiplicative scale). A power saving would need: no run of
length > t^(1/2 - delta) along the corridor, i.e.
v_2(3^n q - h) <= a + t^(1/2-delta) for |q| ~ 2^a: far beyond known
results. A purely probabilistic bound on stretch lengths does NOT work:
after a bottom position the scan can land arbitrarily deep in a long
run, and a random walk's longest excursion above a level is of order t.

NEXT IDEAS:
(a) Lean proof of the ballot bounds: DONE, see the sixth item above.
    Still open: the identity of Lemma 5 and the general-step version.
(b) A referee pass by a human on the five notes.
(c) Any improvement of the rate needs new Diophantine input on runs of
    h*3^(-n) (see the levels picture); do not look for it in the walk.


2026-12-01 CLAUDE LANE, FOURTH MILESTONE (same session, same goal):
DECAY OF THE SURVIVOR COEFFICIENTS AT EVERY LENGTH.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo for this milestone, no new crate.

Files: docs/SURVIVOR-DECAY-EVERY-LENGTH.md,
  src/bin/verify-survivor-decay-every-length.rs,
  results/survivor-decay-every-length/{finite-checks.json,verification.json},
  one README row, ATTEMPT paragraphs, one reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-survivor-decay-every-length (about 2 s, 240 MB).
  Re-run after ANY edit of the note or the verifier.

WRITTEN (ineffective; rests on Theorem 5 of DIGIT-RUN-LINEAGES, i.e. the
p-adic subspace theorem, on Theorem 1 of SURVIVOR-BALLOT-BOUNDS, on (3.5)
of SURVIVOR-COUNT-MOST-LENGTHS, Robbins' binomial bounds and Hoeffding):
- Theorem 1: h odd, L >= 1, R >= 0: max over kmin(t) <= k <= kmin(t)+R of
  |F_(t,k)(h;L)|/#G_(t,k) -> 0; hence E_t(h;L) -> 0 for every h not
  divisible by 2^L and S_t(h;L) -> 0. EVERY length, no averaging.
- Corollary 2: for fixed L, M(t,L)/P(t,L) -> 1 at every length.
- Proposition 3 (pairing inequality, exact, any adaptive rule):
  |F_(t,k)|/#G_(t,k) <= E prod gamma over free swappable pairs; 2^f words
  per profile; given the revealed symbols the rest is a uniform completion.
- Lemma 4: a free swappable pair at a run bottom has gamma <= 2^(-1/2).
- Theorem 5 (ballot bounds for general steps u, d): m = ceil(theta/u),
  m C(A+B,A)/(A+B) <= W <= m C(A+B,A)/(A+1).
- Lemma 6: completions N(s,k) <= (ceil(theta)+q) C(n+q,a)/(z+q+1) and
  >= ceil(theta) C(n,a)/n if theta = H - eta > 0 (q = ceil(eta)).
- Lemma 7: P(next=1) >= a/n; P(next=0) >= 1/(1+C(eta)) for
  eta+2 <= H <= n/2, C(eta) = 14(4+q)(1+eta)(3(1+q))^q.
- Lemma 8: mu(some s in [t/3,2t/3] has H_s < H0 or H_s > (t-s)/2-2) -> 0
  (low states: O(H0^3/sqrt t); high states: Hoeffding).
- Lemmas 9-12: alternation on the WHOLE range [a,b] after a run with
  3 not | q; rule "pair iff the point is a run bottom"; a deep stretch
  (r >= 2) stays in one lineage, loses one depth per step, so has at most
  b-a+1 <= eps*t positions for t >= t1(h,L,eps).
- Section 5: trials at close positions spaced by 3, success probability
  >= p* = c0^2/(2 beta) given the past, M = floor(1/(4 eps)) - 1 trials,
  binomial domination, bound mu(B^c) + lambda^M.

CERTIFIED: Theorem 5 for the reversed walk (113,456 classes, A+B <= 600;
1,793,846 words up to length 20); Lemmas 6-7 at every state of 16 classes
(t = 60, 120, 200, 300; r0 <= 3): least P(0) 0.258..0.380, least P(1)
0.318..0.372; probability of leaving the bulk in the middle 0.948, 0.839,
0.784, 0.662 for r0 = 0 (so the regime of the proof is far beyond
computation); scans of every survivor of lengths 14, 18, 22 for
h in {1,3,5,7}, L in {1,2}; Lemma 9 for 2,799,031 runs; pairing bounds
|F_(t,kmin)(h;1)| <= 2^(-x) #G: x = 2..3, 6, 13, 27, 55 at t = 50, 100,
200, 400, 800 (h = 1, 3, 5), rate about 2^(-0.069 t). True values (float
scratch) are near 2^(-t/2): 2^-46 at t = 100.

REFEREE (independent model agent, own Python, 26 tool runs; not a human):
NO ERROR, NO SUBSTANTIVE GAP; judged Theorem 1 and Corollary 2 proved by
the text given the cited results, at every large t with no averaging. It
verified Proposition 3 (parts 1-3 and the inequality) from the definition
for all t <= 14 and four rules, Lemmas 6-7 at 235,663 states, Lemmas 9-11
on digits and scans, the domination argument, and every table entry.
Seven MINOR findings, all fixed (index range in the proof of Lemma 6; the
unused hypothesis H <= n/2 in Lemma 7(2); scope of Lemmas 10-12; status
wording; two sentences of Section 6; the pairing table is an upper bound
for the right side of Proposition 3; verifier coverage, now including the
same-lineage check and the stretch-length bound). Fixes not re-read.
Its side computations (not in the record): the right side of Proposition
3 with the true factors is 2^-6.2, 2^-14.9, 2^-31.6 at t = 50, 100, 200
(h = 1); the union bound of Lemma 8 is about 400/sqrt(t), below 1 only
for t of order 1e5; for R = 0, p* is about 1e-9.

DO NOT CLAIM OR RETRY:
- No rate, no threshold: ineffective. The bulk event still fails with
  probability 2/3 at t = 300.
- Depth L is FIXED. Nothing at depth proportional to t; the survivor
  exponent is unchanged. Holds verbatim for 3x-1. No orbit controlled.
- The pairing bound's certified rate (0.069) is a property of the
  inequality, not of the coefficients.

HOUSEKEEPING DONE AFTER THE REFEREE REPORT: dated "Update, 2026-12-01"
pointers to the decay note were added to DIGIT-RUN-LINEAGES (summary and
Section 6), SURVIVOR-COUNT-MOST-LENGTHS (limits bullet) and
SURVIVOR-BINARY-CONTINUATION ("Open" bullet), and their verifiers were
re-run so the pinned hashes match (finite checks unchanged). If the
continuation record's timestamp is older than 2026-12-01T01:10Z, its
re-run did not finish: run verify-survivor-binary-continuation again
(about 15 minutes on this Mac).

NEXT IDEAS:
(a) EFFECTIVE slow rate from Yu's theorem: DONE, see the fifth
    milestone above (the rate is exp(-(log t)^(1/3)/(30 log log t)), and
    the argument had to be rearranged).
(b) Uniformity in L up to L <= t looks available in Theorem 1 (the walk
    does not depend on L); Corollary 2 would still need rates.
(c) A referee pass on the fixes; Lean proofs of the ballot bounds (the
    cycle-lemma argument is short and elementary).


2026-12-01 CLAUDE LANE, THIRD MILESTONE (same session, same goal):
TWO-SIDED BALLOT BOUNDS FOR SURVIVOR CLASSES.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.

Files: docs/SURVIVOR-BALLOT-BOUNDS.md,
  src/bin/verify-survivor-ballot-bounds.rs,
  results/survivor-ballot-bounds/{finite-checks.json,verification.json},
  one README row, one ATTEMPT paragraph, one reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-survivor-ballot-bounds (about 1 s). Record 2026-12-01T00:42Z,
  hashes matched then. Re-run after any edit of the note or verifier.

WRITTEN: Theorem 1: for 1 <= j < s, 3^j > 2^s, eta = j*beta - s,
m = floor(eta/(beta-1)) + 1: m C(s,j)/s <= #G_(s,j) <= m C(s,j)/(j+1).
(For j = s-1 the bounds coincide: #G_(s,s-1) = m.) Corollaries: at most
(m-1) C(s,j)/s survivors of the class end in a one; #G_(s,j+r) <=
beta (1+3r) (beta-1)^r #G_(s,j) for j+r < s; C(s,kmin)/s <= #G_s <
97 C(s,kmin)/s. Proof and general-step version: see the bullets "KEY NEW
TOOL" and "COMPLETE PROOF PLAN" in the first 2026-11-30 block below.
CERTIFIED: all 737,511 classes with j < s <= 2000 (equalities: 2,003 lower
and 5,985 upper; 5 and 3,987 outside j = s-1); good-rotation statements
for all 1,102,093 words of length 2..22 with 3^j > 2^s; Corollary 4 for
2 <= s <= 2000; s #G_s / C(s,kmin) in [4.07, 21.02] for 8 <= s <= 2000.
REFEREE (independent model agent, own exact code): NO ERROR; three gaps of
wording or scope (the "read backwards" sentence, the all-ones class in a
remark, an overstated status line) and minor points, all fixed, fixes not
re-read. It also confirmed the general-step version by brute force on two
other walks (zero = +1, one = -(beta-1); and a 5^k > 2^i walk).

FOLLOWED BY the fourth milestone above (decay at every length), which is
finished, recorded and refereed.


2026-11-30 CLAUDE LANE, SECOND MILESTONE (Opus 5.5, same goal):
DIGIT-RUN LINEAGES OF h*3^-n ALONG THE SURVIVOR CORRIDOR.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo for this milestone, no new crate.

Files: docs/DIGIT-RUN-LINEAGES.md,
  src/bin/verify-digit-run-lineages.rs,
  results/digit-run-lineages/{finite-checks.json,verification.json},
  one README row, one ATTEMPT block before "## Reproduction", one
  reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-digit-run-lineages (about 10 s on 10 cores, 545 MB;
  --quick PATH and --checks-only PATH as in the other verifiers).
  Re-run after ANY edit of the note or the verifier. Section 7 was written
  by hand from finite-checks.json.

WRITTEN (h odd; Y_n = h*3^-n in Z_2; a run [a,b] is a maximal block of
equal binary digits, a>=0; a run with a=0 has digit 1):
- Lemma 1: q = signed residue of Y_n mod 2^a; 2^(a-1)<=q<2^a or
  -2^a<=q<-2^(a-1) (q=-1 if a=0); Y_n = q+2^(b+1) mod 2^(b+2);
  3^n q = h mod 2^(b+1); v_2(3^n q-h) = b+1 exactly. (n,q) determines
  the run.
- Lemma 2: 3^n q != h and 2^(b+1) <= |3^n q-h| <= 3^n 2^a+h, so
  b-a <= n*beta+log2(h+1)-1 (beta = log2 3). This allows a run of
  length ~n*beta in every column, i.e. a fixed proportion of the corridor.
- Lemma 3 (proved through tails: for an integer N, 2^p>|N|, 3 not | N,
  the digits of N/3 from p alternate and those of N/9 are a rotation of
  000111 repeated): (1) digits a+2..b of Y_(n-1) equal the run digit;
  (2) if 3|q, Y_(n+1) has a run with the SAME top b, bottom <= a-1 and
  number q/3 (the successor); (3) if 3 not | q, digits a+1..b of Y_(n+1)
  alternate; (4) and no four consecutive positions of [a+1,b] carry
  equal digits of Y_(n+2). Lineage = maximal chain of successors; it
  ends exactly where 3 does not divide q; constant top; bottoms drop by
  1 or 2 per column to the right; width W <= (b-a_R+1)/beta+1
  (3^(W-1) 2^(a_R-1) <= 2^b), also for stretches.
- Lemma 4 (repulsion): runs of different lineages (q1 != 3^d q2) in
  columns at distance d satisfy 2^(min b+1) <= |q1-3^d q2| <=
  2^a1+3^d 2^a2, so 2^(overlap+1) <= 3^d+1. Not used; structural.
- Theorem 5 (p-adic subspace theorem, S={inf,2,3}, x=(3^n q, 3^n q-h),
  forms X1-X2, X2 at inf and X1, X2 at 2 and 3; INEFFECTIVE): for every
  eps>0 all but finitely many runs have
  b-a <= log2(h(h+1))-1+eps(n*beta+a+log2(h+1)).
- Corollary 6: for t >= t0(h,L,eps) every lineage with a run meeting
  R_(t,L) = {1<=n<=t, t+L-(n-1)beta-1 <= D <= t+L} has at most eps*t
  columns inside 1..t. Proof uses the stretch ending at min(n_R,t) and
  only its bottom a_2 <= a_0 <= t+L.
- Section 6 is an OUTLINE (not a proof) of every-length decay: needs
  (P1) entropic repulsion, (P2) local gap bounds at typical states,
  (P3) an occupation bound, and a combining argument. See the "BETTER
  ROUTE" paragraph in the first 2026-11-30 block: pair swaps make (P3)
  unnecessary and reduce everything to one hypothesis (Q).

CERTIFIED (h odd <= 31, n <= 512, 1024 digits): 4,194,657 runs (8,192
start at position 0); 1,395,626 with 3|q, each with a successor of number
q/3 and the same top; 2,799,031 lineage ends, part 4 checked at
2,793,518; widths geometric with ratio 1/3 (1,869,063; 621,216;
206,619; ...), widest 14; Lemma 4 for 145,396,995 overlapping pairs at
column distance <= 24 (closest: overlap 10 at distance 7); the ratio
(b-a)/(n*beta+a) falls from 2.52 (column 1, runs at position 0) to
0.012 at n=512; longest runs about 20 digits. Walk laws (exact path
counts, k=kmin(t)): P(slack<=2 somewhere in the middle third) =
0.727, 0.535, 0.404, 0.329 at t=60,120,200,300; mass of states whose
two-step gap law is off by a factor 2: mean 0.401, 0.193, 0.110, 0.075.

DO NOT CLAIM OR RETRY:
- Decay at every length is NOT proved. Theorem 5 is ineffective, so even
  the full route gives no rate.
- Lemma 2 or Yu's effective bound cannot replace Theorem 5 (they allow
  lineages covering most of the corridor).
- Short windows plus forward propagation E_(t+1)(h;L) <= 2 E_t(h;L+1)
  cannot give every t: propagation raises the depth, and Theorem 1 of the
  count note is empty beyond depth gamma*log2(window).
- The averaging argument uses the BOTTOM of the corridor (last log t
  letters), where low digits of h*3^-n can form long runs for special n
  (e.g. 3^-n = 1 mod 2^m); the Diophantine input works in the middle.
  The two do not combine.
- (P2) cannot be uniform: NEAR the barrier the gap laws are truncated
  (the off-law mass is almost all at slack <= 3: 0.4009, 0.1934, 0.1109,
  0.0753 at t=60..300, against 2.5e-4 .. <1e-9 at slack >= 4). An earlier
  draft said "far behind the barrier, heavy tails": that was WRONG (the
  referee caught it). (P1) and (P2) are two sides of one fact. Hitting
  the slack <= 2 zone in the middle third still has probability 1/3 at
  t=300.
- After a lineage ends the walk is NOT always active: if it lands within
  five positions above the old bottom a_R it gains nothing and can be
  quiet in another lineage (digits below a_R+1 are uncontrolled; example
  h=1, run [271,277] ending in column 10, ones at 259..270 in column 12).

REFEREE (independent model agent, two passes, own Python brute force; not
a human): pass 1 found Theorem 5 correct and two errors (runs at position
0 excluded, breaking the successor for q=-3; an invalid step in the proof
of Corollary 6), one false outline claim, two gaps; pass 2 confirmed
Lemmas 1-4, Theorem 5, Corollary 6 and every Section 7 number (including
an independent recomputation of the walk table) and found two new false
explanatory statements plus minor issues. All fixed; the last fixes were
not re-read. Nine lineages begin in column 0 (h = 5, 11, 13, 17, 19, 21,
23, 27, 29); their recorded widths are one short.


## Standing context (moved here from the 2026-10-08 base memory)

These durable sections were in the original base memory. They were moved
verbatim to keep them with the current status. Workspace paths and tool
details in them are dated; check them before relying on them.

## Objective and honest status

The long-term objective is a proof or disproof of the positive-integer
Collatz conjecture. No complete proof or positive-integer counterexample has
been found. Follow the latest user request when deciding what work to do next.

Two broad possibilities still require exclusion: nontrivial positive integer
cycles and nonperiodic divergent orbits. Ruling out the remaining mechanical
mask family would not by itself settle either broader problem completely.

On 2026-09-13 the user asked whether progress felt nearer 30% or 70%.
The assistant's explicitly subjective answer was nearer 30%, possibly below,
as a description of the maturity of the approach. This is **not** a measured
completion percentage, a probability of success, or a mathematical result.
We have useful restrictions but no convincing complete proof strategy with
only a few manageable gaps. Preserve this candid assessment rather than
inferring that a proof is imminent from the user's encouragement.

## Working preferences and environment

- The user wants continuity with the research direction, rather than
  repeatedly restarting the initial analysis. The transcript of the first
  sessions (codex-session-transcript.md) was removed from the working tree
  on 2026-12-12; search it with `git show 8a37a48:codex-session-transcript.md`
  when needed. Current corrected notes supersede historical claims.
- The user stages and commits during ongoing work. HEAD and the index can
  change between commands. Inspect status, preserve their work, and leave
  staging/committing to them unless they explicitly request otherwise.
- Current workspace (2026-10-21):
  `/home/jeannaude/Documents/collatz-conjecture--expansion`, Linux, bash,
  timezone Africa/Johannesburg. Earlier macOS descriptions in dated
  entries are historical. Allow longer Rust/Lean runs. On 2026-10-21
  the user explicitly authorized increasing Lean threads for speed;
  the latest verifier uses16 threads per process, with dependent builds
  in sequence. A short tool timeout is not a mathematical or build failure.
- The user has cloned `/Users/jean/Personal/collatz-two-coordinate-obstruction`.
  Prefer this local source for further review. On 2026-10-13 its clean HEAD
  was `a7275d5a73814d3d9a400c6fe6577de9542b03a3`. The local review and
  exact source/finite-check scope are in `docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md`.
- [lean-toolchain](lean-toolchain) pins `leanprover/lean4:v4.33.1`.
  The last verified compiler commit is
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
  The latest verified executable is `/tmp/lean-4.33.1-linux/bin/lean` on
  Linux; this temporary path may need restoration in a later session.
  The installed elan directories had4.33.0 and4.31.0, and `lean` was not
  on PATH. The new verifier accepts `--lean /path/to/lean` and enforces
  version4.33.1 and the recorded commit. Recheck Rust if needed.
- The research Lean modules use standalone Lean without Mathlib or a Lake
  project. Build imported `.olean` files into a temporary directory and
  supply that directory through `LEAN_PATH`.
- The user said the local `.env` contains a `SUDO` credential and authorized
  its use for necessary package installations. The password itself has not
  been copied into this memory. Access it only when needed for an authorized
  installation; never echo it, embed it in visible command arguments or
  artifacts, or stage the file. Recent research checks needed no installs.

## Known implementation issues and research cautions

The two tooling issues listed here before (in the residue sieve and in
bench/compare.py) concerned programs that are no longer in the tree.

Keep these distinctions explicit when continuing:

- Distinct subset sums as ordinary integers need not be distinct modulo `D`.
- Compatible local residues and positive rational cycles are not integer cycles.
- An equivalent normalized equation is not a new exclusion.
- Finite bounds, however large, do not measure distance to a universal proof.
- Kernel lemmas do not automatically certify the written analytic or
  combinatorial arguments that use them.
- Progress on a restricted cycle family does not settle wider cycles or
  nonperiodic divergence.

The next research advance must address the remaining full-denominator
equation or add an argument covering every positive-integer orbit. Fixed
small-modulus consistency alone has the limitations recorded above.
Treat this as a direction to investigate, not a promised proof strategy.

## Persistence mechanism

[AGENTS.md](AGENTS.md) points future repository sessions to this file.
Repository-level AGENTS.md discovery is documented in
[the official OpenAI instructions guide](https://learn.chatgpt.com/docs/agent-configuration/agents-md).
This is explicit file-based project memory, not a claim that a separate
account-level memory service was updated.

