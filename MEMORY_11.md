# Collatz project memory — archive part 11 (2026-11-30)

Archived verbatim from MEMORY.md on 2026-12-02, when that file reached
about 100 KB. Contents: the block that was then its oldest, the first
2026-11-30 block of the Claude lane (Opus 5.5, user goal "solve the
conjecture"): the survivor count for most lengths, finished and refereed.
Original MEMORY.md lines 1162-1410 (as the file was on 2026-12-02).

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_10.md](MEMORY_10.md). Newer part: [MEMORY.md](MEMORY.md) (current).

2026-11-30 CLAUDE LANE (Opus 5.5, user goal "solve the conjecture"):
SURVIVOR COUNT FOR MOST LENGTHS, FINISHED AND REFEREED.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.

MACHINE: the repo is now on a Mac (macOS 26.6, arm64, 10 cores, 16 GB).
Rust 1.100.1 via Homebrew (installed 2026-11-30). EVERY cargo command
needs `export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk`
(the default 27.0 SDK has .tbd stubs the CLT linker rejects). Lean/elan
NOT installed; Jean prefers to run installs himself: give him the
commands (`brew install elan-init`, then
`elan toolchain install leanprover/lean4:v4.33.1`).

The previous session had left docs/SURVIVOR-COUNT-MOST-LENGTHS.md and
src/bin/verify-survivor-count-most-lengths.rs committed but unrun, with
Section 5 a placeholder and no README/ATTEMPT/MEMORY entry. Done now:
- verifier extended: bound for L=1 checked below one at T=2^j for EVERY
  43<=j<=400 and >=1 for 4<=j<=42 (previously only the least j).
- record results/survivor-count-most-lengths/{finite-checks.json,
  verification.json} written (about 3 s, 36 MB on this Mac).
- Section 5 filled from the record (scratch script, not in repo): exact
  M(t,L), 16<=t<=36, L<=8; max (M-P)^2/P = 0.708027 at (21,8), so
  |M-P| < 0.8415 sqrt(P) in all 168 cases. NOT smaller than random:
  at (17,1) the deviation is about one binomial s.d. Eight lengths give
  M(t,1)=P exactly (kmin(t+1)=kmin(t)). Window 16..31 mean squares <=
  2^-18, 2^-17, 2^-16 (L=1,2,3), <= 2^-14 (L<=8).
- independent model referee (Opus, 38 tool runs, brute force t<=20):
  NO ERROR, NO GAP in Sections 1-4, 6, nor in continuation-note Lemmas
  1, 2, 3, 9 and the proof of Theorem 10, nor in the Section 7.4 lower
  bound #G_s >= 2^(gamma s)/(4 s^2). Seven MINOR findings, all fixed:
  T^(-0.95) -> T^(-gamma) (gamma=0.94995 < 0.95; also in the continuation
  note summary and README row), O(X^(1-kappa)), the unstated step "only
  k'<=t'<2T carry mass" (both notes), Lemma 6 now names ONE boundary set
  B_(t,r) for all f, the 2^43 claim is only for L=1 at T=2^j, Section 6
  wording (each k' serves <=2(J+1) lengths; E_t within 0.03..6 times
  classes/#G_t in the referee's float runs).
- continuation note re-verified after its edits (see record timestamp).
- README row, ATTEMPT block before "## Reproduction", reproduction line.

STRATEGIC NOTES (reasoning this session, not new theorems):
- Under external PLD (Mazur, replayed), no divergent orbit <=> the set of
  starts with unbounded orbits has lower density 0, and Collatz <=> p_1=1.
  But PLD's constant is astronomically small (c_a ~ 3^-(132 r C), r >=
  16^(2^80)), so explicit-constant comparisons are hopeless, and
  SPARSE-COLLATZ-PERTURBATION shows a sparse change of C keeps PLD and the
  inverse structure yet has a divergent orbit: density arguments alone
  cannot exclude divergence.
- Digit runs of h*3^-n (the obstruction to decay at every length): a run
  [a,b] in column n gives 3^n q = h mod 2^(b+1), |q|<=2^a. Hence
  (elementary) b-a <= n*log2(3)+log2(h)+1; (elementary REPULSION) runs of
  different lineages (q1 != 3^(n2-n1) q2) in columns n1<=n2 overlap in
  depth by at most (n2-n1)log2(3); (p-adic subspace theorem, ineffective)
  all but finitely many runs have b-a <= eps(n log2 3 + a) + log2 h + eps.
  Scratch check (not in repo): repulsion held for ~3.7e8 pairs, h in
  {1,3,5,7,11}, n<=200, 360 digits, never within 1 of the bound.
- A qualitative "S_t(h;L) -> 0 at EVERY t" proof outline exists (Ridout
  bounds lineage widths by eps*t; at each lineage exit the walk gains with
  probability >= c; jumps out of quiet runs gain ~1/G; the run-distance r
  is a driftless walk inside a lineage, so jump exits from level r cost
  ~ r rho^r). The renewal/conditioning details are NOT written; hardest
  part: uniform gap probabilities need the walk away from the barrier.
- BETTER ROUTE FOR THE PROBABILISTIC HALF (worked out 2026-11-30, NOT
  written in any note, NOT refereed; write it next):
  Pair swaps. Condition on the unordered content c_j in {0,1,2} of the
  letter pairs (2j,2j+1). A pair with content 1 can be 01 or 10; the
  choice changes k_i only at i=2j+1, so given the contents the swaps are
  independent, and 01 is allowed iff 3^(k_2j) > 2^(2j+1) (height > 1).
  Hence EXACTLY |F_(t,k)|/#G_(t,k) <= E_mu prod over free swappable j of
  gamma_j, gamma_j = |omega(n,D)+omega(n,D+1)|/2 with n = k_2j+1,
  D = t+L-2j-1, and gamma_j <= 1/sqrt2 iff digits D, D-1 of Y_n differ,
  i.e. the point (n,D) is the BOTTOM of a run of column n.
  The walk (n_j,D_j) moves by depth -2 and column +c_j in {0,1,2}:
  bounded steps, so it cannot jump over a run boundary and (P3) of the
  lineage note is NOT needed. Inside a lineage r = D - bottom changes by
  -2 + (drop of the bottom over c_j columns, 1 or 2 per column; never
  three 2s in a row); from r>=3 the next r>=1; the walk spends at most
  about (W*beta+2W)/2 = 1.8W steps in a lineage of width W; it leaves
  only via the right side (next column alternates: every position there
  is a run bottom) or within 2 of the bottom. So every walk has, per
  1.8*eps*t+O(1) steps, a "favourable" time from which a specific pattern
  of <= 4 contents produces a gain. Needed hypothesis (Q): at bulk
  states (height in [s0, t^(2/3)]) each content 0,1,2 has conditional
  probability >= c, and the walk is in the bulk on the middle third with
  probability -> 1. With (Q) and Corollary 6 of the lineage note the
  number of gains dominates a binomial with ~1/(10 eps) trials, giving
  S_t(h;L) -> 0 at EVERY t (qualitative).
  About (Q): with N(k,s) = number of survivor completions from k ones at
  time s, P(next=1 | s,k) >= (remaining ones)/(remaining length) EXACTLY
  by the injection "change a one of the completion to a zero" (valid:
  counts only go up). The reverse (P(next=0) >= c) is the hard half:
  rho(s,k) = N(k+1,s)/N(k,s) must be bounded ABOVE; injections that
  change a zero to a one are (run length)-to-one or need the path to
  stay above beta for a macroscopic time, i.e. (P1)-type information.
  Exact facts found: from a state of height >= m+1 the next m letters
  are EXCHANGEABLE; rho(s,k) = rho(s+1,k)(1+rho(s+1,k+1))/(1+rho(s+1,k)).
  The survivor measure is the Vervaat-type re-rooting of the free bridge
  at a good rotation index (cycle lemma), so (P1) would follow from a
  two-sided ballot bound #G_(s,k) <= C(eta+1) binom(s,k)/s; the upper
  bound is NOT proved (good rotation indices can cluster because
  a*beta-b can be small; worst case uses the irrationality measure).
- REFINEMENT OF THE BETTER ROUTE (same day, also unwritten, unrefereed;
  the pair-swap inequality itself was brute-force checked in scratch for
  all 648 classes with t<=16, L<=3, h in {1,3,5,7}: holds, and factors
  are <= 0.690 < 1/sqrt2 wherever the two digits differ):
  (a) ADAPTIVE pairing: the rule that decides, at time s, whether to pair
  (s,s+1) or to leave letter s unpaired may depend on the swap-invariant
  past (contents of earlier pairs, earlier unpaired letters). The product
  structure survives. An unpaired letter 0 moves the walk one position
  down in the same column, so from r <= R0 above a run bottom the walk
  reaches the bottom with probability >= c^R0, then gains with
  probability >= c. Hence: the walk is either "close" (r <= R0, R0 = 3
  suffices) or "deep" inside ONE lineage; leaving the deep zone through
  the bottom passes the close zone (r changes by at most -2), and through
  the right side lands in the alternating column or the no-four-equal
  column, where every position of [a_R+1,b] is within 2 of a bottom. No
  "fourth exit", no (P3). (The referee's fourth exit of the lineage note
  exists only for the fixed even/odd splitting.) To use r = 3 at a
  lineage end one wants alternation on [a,b], not only [a+1,b]: true for
  odd h (|q| < 2^a for a >= 1, and -1/3 alternates from position 0); the
  note states [a+1,b] only.
  (b) So every-length decay <= Corollary 6 + (Q'): at bulk states the next
  letter is 0 with conditional probability >= c, and the walk is in the
  bulk on the middle third with probability -> 1. P(next=1) >= c is the
  proved injection bound.
  (c) EXACT IDENTITY for the hard half: for a state (s,k) of positive
  height, N(k+1,s)/N(k,s) = E[R], R = length of the initial run of ones
  of a uniform completion from (s,k). Proof: "change the first zero of a
  completion from (s,k+1) to a one" maps onto the completions from (s,k)
  that start with a one, and the fibre of v has exactly R(v) elements
  (u_i = 1^i 0 1^(R-1-i) rest, all valid). In the free model both sides
  are a/(z+1). Consequently P(next=0 | s,k) = 1/(1+E_(s+1,k)[R]) and
  E[R] = sum_r prod_(i<r) P(next=1 | s+1+i, k+i): the bound at (s,k)
  follows from the same bound at the LATER, HIGHER states on the
  diagonal. A backward induction from the end fails naively because near
  time t the local laws degenerate. Other attempts that gave only
  trivial identities: pair-counting with exchangeability, early-window
  surgery. A two-sided ballot bound for slope log2(3)-1 (Takacs-type,
  irrational slope) or the local limit theorems for conditioned walks
  would give it; neither is done.
- KEY NEW TOOL (found 2026-12-01, scratch-verified, NOT yet in a note):
  TWO-SIDED BALLOT BOUNDS FOR SURVIVOR CLASSES. For 1 <= j < s with
  3^j > 2^s, beta = log2 3, eta = j*beta - s and
  m = floor(eta/(beta-1)) + 1 (the largest m with 3^(j+1-m) > 2^(s+1-m)):
      m * C(s,j) / s  <=  #G_(s,j)  <=  m * C(s,j) / (j+1).
  So the proportion of words with j ones that are survivors lies between
  m/s and m/(j+1): pinned within the factor s/(j+1) < beta. (For j = s
  the class has one word.)
  Proof (cycle lemma, both directions). For a word v with j ones let
  S_i be its heights, extended periodically (S_(i+s) = S_i + eta). An
  index g is good iff S_i > S_g for all i > g iff the rotation starting
  after g is a survivor. Good indices have strictly increasing heights,
  rising by exactly eta over a period. From a good g the next step is up.
  If g+1 is good the gap is exactly beta-1; otherwise the next good index
  is the last future minimum after g+1, with gap < beta-1. So (i) every
  gap is <= beta-1, hence every word has >= eta/(beta-1) good rotations
  (LOWER bound, summing over words: s*#G_(s,j) >= m*C(s,j)); (ii) a good
  index entered by an up-step makes its predecessor good with gap exactly
  beta-1, so each word has <= eta/(beta-1) good rotations that END in a
  one, hence #{survivors of class (s,j) ending in 1} <= C(s,j) eta /
  ((beta-1) s); and survivors of class (s+1,j+1) ending in 1 are exactly
  G_(s,j) followed by a one (UPPER bound).
  Scratch checks (Python, not in repo): both inequalities for all 2,620
  classes with j < s <= 120 (equality is frequent); the per-word
  statements (i), (ii) for all 6,332 words with s <= 14.
  The same argument works for any up-step u and down-step d (gaps <= u),
  in particular for the time-reversed walk (up 1, down beta-1).
- EXACT MARTINGALE IDENTITY (scratch-verified at every state for
  t = 20, 40, 60, 90): with N(k,s) = number of survivor completions from
  k ones at time s to the class endpoint, rho(s,k) = N(k+1,s)/N(k,s)
  satisfies rho(s,k) = P(0)rho(s+1,k) + P(1)rho(s+1,k+1) when both
  letters are possible and rho(s,k) = 1 + rho(s+1,k+1) when a zero is
  impossible, and rho = 0 at the end. Hence
      N(k+1,s)/N(k,s) = E[number of forced-one steps in a uniform
      completion from (s,k)]
  (barrier contacts plus the final run of ones). Observed max about 5.
  And P(next=0 | s,k) = 1/(1+rho(s+1,k)).
- PLAN FOR THE PROBABILISTIC HALF, now apparently elementary: with the
  ballot bounds (for the walk and its reversal) the counts of paths with
  one endpoint near the barrier are known up to constants; then
  E[barrier contacts from a bulk state] <= C sum_i P_hyp(i) * n/(x_i y_i)
  with P_hyp a hypergeometric point probability <= 1/sqrt(1+variance)
  (log-concave), giving sum_i (n/(x_i y_i))^(3/2) = O(1): this is (Q').
  The same computation gives (P1): P(height <= s0 somewhere in the middle
  third) <= C(s0,eta)/sqrt(t), which matches the recorded walk data
  (0.727, 0.535, 0.404, 0.329 times sqrt(t) is about 5.7 at t = 60, 120,
  200, 300). Class masses decay geometrically with absolute constants,
  so finitely many classes (eta = O(1)) carry all but delta of G_t and
  the log t window J is not needed. With the pair-swap inequality
  (adaptive pairing), Lemma 3 and Corollary 6 of the lineage note this
  should give S_t(h;L) -> 0 at EVERY length (ineffective). NOT WRITTEN.
- COMPLETE PROOF PLAN FOR DECAY AT EVERY LENGTH (2026-12-01; simplified;
  NOT yet written as a note; write docs/SURVIVOR-DECAY-EVERY-LENGTH.md):
  Claim: for odd h and L >= 1, |F_(t,k)(h;L)|/#G_(t,k) -> 0 uniformly over
  the classes k = kmin(t)+r, r <= R (which carry all but delta(R) of G_t by
  Corollary 3 of the ballot note), hence E_t(h;L) -> 0, S_t(h;L) -> 0 and
  M(t,L)/P(t,L) -> 1 for fixed L. Ineffective (subspace theorem).
  (1) GENERAL BALLOT BOUNDS: for up-step u, down-step d, u/d irrational,
  A ups, B >= 1 downs, theta = A u - B d > 0: the number W(A,B) of words
  with all prefixes of positive height satisfies
  ceil(theta/u) C(A+B,A)/(A+B) <= W <= ceil(theta/u) C(A+B,A)/(A+1).
  Same proof as Theorem 1 of the ballot note. Forward walk: u = beta-1,
  d = 1. REVERSED walk: u = 1, d = beta-1 (ups are the zeros).
  (2) COMPLETIONS N(s,k) from height H to the class end height eta (n =
  t-s letters, a ones, z zeros): reversed paths from eta to H staying
  positive. Lower: N >= (floor(H-eta)+1) C(n,a)/n (reversed survivors
  shifted up by eta). Upper: prepend q = ceil(eta) reversed up-steps:
  N <= (floor(q+H-eta)+1) C(n+q,a)/(z+q+1). So N is known up to C_R(H+1)
  factors, and rho(s,k) = N(s,k+1)/N(s,k) <= C_R when H >= 2 eta+1 and
  z >= c n. Hence P(next=0 | s,k) = 1/(1+rho(s+1,k)) >= c0(R) at bulk
  states; P(next=1) >= a/n by the injection "turn a one into a zero".
  No martingale needed (the martingale identity is true but unnecessary).
  (3) BULK: mu(state (s,k)) = #G_(s,k) N(s,k)/#G_(t,K) <= C_R (H+2)^2
  P_hyp(k) t/(s n); P_hyp <= C sqrt(t/(s n)) near the mean (Robbins'
  Stirling bounds); so mu(height < H0 at some middle-third time) <=
  C_R H0^3 / sqrt(t). Upper side (height > n/2): Hoeffding for the
  hypergeometric law.
  (4) PAIRING: exact inequality |F|/#G <= E prod gamma over free
  swappable pairs, for ANY rule that decides "single letter" or "pair"
  from the symbols revealed so far (letters of singles, unordered
  contents of pairs). Given the symbols the future is uniform over
  completions. A pair at time p with content 1 and height > 1 gains
  (gamma <= 1/sqrt2) iff the point (n,D) = (k_p+1, t+L-p-1) is the bottom
  of a run of Y_n. RULE: pair iff the current point is a run bottom,
  else reveal one letter. Then with r = D - bottom: r = 1 and letter 0
  -> bottom; r >= 2: letter 0 -> r-1 same run; letter 1 -> successor run
  with r' >= r, or (lineage ends) the next column alternates on [a,b]
  so the new point is a bottom. This needs alternation on the FULL range
  [a,b] (true for odd h: |q| < 2^a for a >= 1; the lineage note states
  [a+1,b] only; prove and check it). So a deep stretch (r >= 2) stays in
  one lineage and ends at a close time (r <= 1); depth drops by one per
  step, so it has at most (run length)+1 <= eps t steps by Theorem 5 of
  the lineage note (the points lie in the corridor region).
  (5) Trials at close times (spaced by 3 steps) succeed with conditional
  probability >= c0*c1 in the bulk; at least about 1/(21 eps) trials in
  the middle third; binomial domination; conclude.
  Verifier ideas: reversed ballot bounds (exact, classes and words);
  completion sandwich (exact) at t <= 300; the product structure of
  profiles as an exact identity in Z/2^(t+L); the gain criterion in exact
  integers; the deep/close transition table on a digit grid; alternation
  on [a,b]; minima of P(0|state) and P(content 1|state) over bulk states.
- Cheap corollary not yet written: Theorem 1 holds on windows
  [T,T+W) with W >= (log T)^(1/gamma+delta), using l = log2(W+J)+2
  (needs W+J+1 <= T). Numerically vacuous until about W = 2^43 at
  T = 2^1000 (scratch evaluation), so it was not added.
- SOURCE AUDIT DONE: the C1, C2, C3, W1 findings on
  docs/NATURAL-DENSITY-ALMOST-BOUNDED.md (2026-11-21 Claude block, "NEXT
  SOURCE AUDIT") are already applied in the committed note (grep
  2026-11-30: Tao's (6.2) at line 117, "Tao's Lemma 2.2(i)" at 154,
  "Vaaler's Theorem 20" at 199, a Wu-Wang two-sided logarithm bound; the
  unsupported "mu<=5.2" sentence is gone). Do not redo it.
