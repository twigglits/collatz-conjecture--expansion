# Collatz project memory — archive part 7 of 8 (2026-11-20 to 2026-11-21)

Archived verbatim from MEMORY.md on 2026-11-21 when the file was split
for size. Contents: superseded headers from the central-moment barrier back through coefficient stopping, conditioned Fourier obstruction, integer horizon transition, rare-event transfer, quadratic energy, diagonal resolvent, reachable pairs and profinite ergodicity.
Original MEMORY.md lines 1890-3347.

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_6.md](MEMORY_6.md). Newer part: [MEMORY_8.md](MEMORY_8.md).

---

--- PREVIOUS HEADER, 2026-11-21 (central-moment barrier) ---

Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after the sharp central-total transfer exponent milestone.

STATUS: ACTIVE. The full goal remains to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. Previous
turn and this turn: progress. This turn proves a written limitation
of an arbitrary-target estimate, not convergence or a counterexample.
All verification jobs from this turn are terminal; no live handle remains.

2026-11-21 LATEST MILESTONE: SQUARE-ROOT TRANSFER IS SHARP AT CENTRAL TOTALS

New artifacts:
- docs/CENTRAL-MOMENT-BARRIER.md
- lean/CentralMomentBarrier.lean
- verify_central_moment_barrier.py
- results/central-moment-barrier/{verification.json,axioms.txt}
README and ATTEMPT, including reproduction, are updated. The real
moment/probability proof is WRITTEN, without independent review.
Ten supporting arithmetic roots are KERNEL checked, with no native
evaluation. Finite Python checks are separate evidence. No external
analytic theorem or new web source is used in this turn.

THE PRECISE WRITTEN RESULT:
Use shortcut Collatz. Uniformly sample odd x<2^(2n+1). Restrict to
the mark with n earlier odd positions and last odd position t=2n.
Its n positive valuation gaps total 2n; every such word occurs once,
with unnormalized probability 2^(-2n). The odd image lies in
[1,2*3^n), which contains exactly 3^n odd targets. For arbitrary A
in this target range, set
  P_n(A)=2^(-2n)*#marked sources whose image lies in A,
  delta_n(A)=|A|/3^n.
The mark mass is 2^(-2n)*binom(2n-1,n-1), of order n^(-1/2).
The fixed-total collision upper bound is
  P_n(A)<=sqrt(1+2n/3)*sqrt(delta_n(A)).
For EVERY fixed 1/2<eta<1, any constant K_n valid in
  P_n(A)<=K_n*delta_n(A)^eta FOR ALL A
must satisfy, for all sufficiently large n,
  K_n>=C_eta*exp(c_eta*n)/n, with C_eta,c_eta>0.
Thus a stronger arbitrary-target exponent requires an exponential
factor. This also obstructs a polynomial factor for the normalized
central-mark law. These are central CONTRACTING totals; no survival
conditioning is imposed. The sets are ternary residue unions, not
shown to be actual survivor sets or an obstruction to a binary-specific
estimate. No novelty claim.

The first version of this turn obtained exp(c*sqrt(n))/n by taking
a prefix of length O(sqrt(n)). The FINAL version strengthens this to
exp(c*n)/n by retaining the exponential central-total cost. Do not
revert to the weaker intermediate statement.

PROOF DETAILS:
Order gaps OUTERMOST FIRST, reversing chronological trajectory gaps:
  Phi_a(y)=2^(-a)*(1+3y),
  F_m(w)=sum_(i=1)^m 3^(i-1)*2^(-(a1+...+ai)) mod3^m.
Keep gaps in1..B with original weights2^(-sum a), without normalizing.
Their density rho_m^B is relative to uniform measure on ALL Z/3^m,
not just units. Positivity of branch densities gives for p>1
  integral(rho_m^B)^p >= R_(p,B)^m,
  R_(p,B)=3^(p-1)*sum_(a=1)^B 2^(-pa).
For every p>2 some finite B has R>1, since
R_(p,infinity)=3^(p-1)/(2^p-1)>1 by strict convexity. At p2 it is1.

Let r=n-m,D=B*m and require2(D+1)<=r. The negative-binomial tail
Q_r(v)=2^(-v)*binom(v-1,r-1) obeys, for m<=u<=Bm,
  Q_r(2n-u)>=b_(n,m),
  b_(n,m)=exp(-(B^2*m^2+3*B*m)/(n-m))/(4*n+2).
Proof: Q_r(2r)>=1/(4r+2); its forward/backward ratios at distance h
are (2r+h)/(2r+2h+2) and2(r-h)/(2r-h-1). Both >=1-(h+2)/r.
The latter fraction is <=1/2; log(1-z)>=-2z gives the displayed cost.
Coarse central density g_(n,m)>=b_(n,m)*rho_m^B pointwise, because
each outer prefix of totalu has the exact tail factorQ_r(2n-u).

Put q=1/(1-eta)>2, choose2<p<q. An arbitrary-set bound would force
lambda(g>v)<=min(1,(K_n/v)^q), hence
  integral g^p <= q/(q-p)*K_n^p,
  K_n >= ((q-p)/q)^(1/p)*R^(m/p)*b_(n,m).
Choose epsilon=min(1/(4B+4),log(R)/(8pB^2)) and m=floor(epsilon*n).
For n>=2/epsilon, the exponent is at least
  epsilon*log(R)*n/(4p)-6*B*epsilon.
This proves the exponential statement. Actual integer targets are
exact lifts of coarse ternary classes, so this is not just a surrogate
random-law obstruction. The full density's second moment remains
<=1+2n/3; every higher moment has an exponential lower bound.

EXPLICIT FINITE CONSEQUENCE (existence WRITTEN, not enumerated):
At m4096, n=9*m^2+m=150999040, source horizon s301998081,
some ternary union modulo3^4096 has P_n(A)>n*delta_n(A)^(3/5).
Use p9/4,B3,R>6980073/6740636>33/32, and10^4<3^9.
In the square-root regime b>1/[9(4n+2)], so
  K_n>(33/32)^(4m/9)/[27(4n+2)].
Kernel integer comparison
  32^16384*[27*(4*150999040+2)*150999040]^9 <33^16384
makes that lower bound exceed n. This is a counterexample to an
estimate, NOT a nonconvergent Collatz trajectory.

VERIFICATION:
- Ten arithmetic roots: scale_margins, linear_scale_margin,
  forward_ratio_identity, backward_ratio_identity,
  fourth_root_two_upper, fourth_root_three_lower, quarter_moment_gain,
  layer_constant, explicit_source_scale, explicit_polynomial_failure.
  Only standard propext/Quot.sound/Classical.choice; the six closed
  comparisons have no axioms. Fresh standalone Lean4.33.1 build/audit.
  Compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6. No native input.
- Authenticated15 context hash entries:8 power-saving-descent,
  7 coefficient-stopping. The latter's native certificates are context
  only and are not used by this new theorem.
- 9840 independently enumerated bounded-gap words, B3, depths1..8.
  Exact third moments; rigorous rational fourth-root intervals for
  p9/4, never a float comparison for a proof obligation.
- 4200 exact central-total tail bounds;10800 cleared-ratio comparisons.
  Additional5440 two-sided rational product bounds at80 linear scales,
  B2..6,m1..16,n=(4B+4)m.
- 33097 central-total words, n2..9, independent factorization of279
  coarse residue counts, actual canonical trajectory replay571720steps.
- 9837 pointwise embedding inequalities at m2..8,n=9m^2+m.
  42 further actual canonical trajectories,22344shortcut steps,
  maximum source horizon1169bits. Total actual steps594064.
- Python independently repeats the large integer margin.
Final record passed2026-11-21T00:02:08.660987+00:00. All8 manifest
hashes authenticated after completion. Reproduce:
  python3 verify_central_moment_barrier.py --threads 16

NEXT ROUTE / CONCURRENT WORK:
The power-saving descent note's finite collision ingredients were
inspected and used, but this turn does NOT independently certify its
full asymptotic recursion/corollaries. Its review field still reads
REVIEW-STATUS-PLACEHOLDER. All its files were left unchanged.
The new obstruction specifically rules out replacing its square-root
step by an arbitrary-target exponent above1/2 with polynomial cost.
It does not refute its existing power-saving conclusions.
The remaining useful direction is control tailored to actual floor
survivors or to their binary structure, rather than generic target
sets or uniformly bounded higher moments. The earlier coefficient
stopping theorem supplies exact survival conditioning through19456,
and a written asymptotic comparison at all horizons, but no subsequent
fairness. Review the power-saving recursion separately before using
its final theorem. No result forces eventual descent of every orbit.

USER WORKTREE / INDEX:
The user committed during this turn: HEAD is now55cdd14
("finite proof added"). The final staged-entry SHA256 snapshot is
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
This differs from earlier snapshots because of concurrent user work.
No assistant staging, commits, resets or index writes occurred.
Use --no-optional-locks for Git reads. No subagents, installations,
credentials or messages to third parties were used.

--- PREVIOUS HEADER, 2026-11-21 (coefficient stopping certificate) ---

Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after the universal finite coefficient-stopping certificate.

STATUS: ACTIVE. The full goal remains to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. Previous
turn and this turn: progress. This turn proves a finite-horizon
equivalence for every positive start above one, not eventual descent
of every source. It also gives a written comparison of two conditioned
laws. All of this turn's jobs are terminal; no live handle remains.

2026-11-21 LATEST MILESTONE: EXACT SURVIVOR CONDITIONING THROUGH 19,456

New artifacts:
- docs/COEFFICIENT-STOPPING.md
- lean/CoefficientStopping.lean
- verify_coefficient_stopping.py
- results/coefficient-stopping/{verification.json,axioms.txt}
README and ATTEMPT, including reproduction, are updated. The preceding
Fourier artifacts remain unchanged by this turn and their8 hashes were
authenticated. No external computational verification interval is used.

UNIVERSAL FINITE THEOREM (with native dependencies):
For EVERY positive integer x>1 and every s<=19456,
  [T^i(x)>=x for all i<=s] IFF [3^J_i(x)>=2^i for all i<=s],
where T is shortcut Collatz and J_i counts odd inputs before time i.
Equivalently, a first coefficient drop by time19456 is the first actual
descent. Nothing asserts that every source has a drop by then, that
every source eventually has one, or that the statement fails at19457.
The source1 must be excluded: its coefficient drops at2 without actual
descent. The theorem does not resolve the full CST conjecture or Collatz.

THE EXACT REDUCTION:
At a first coefficient drop t with j=J_t(x), every earlier prefix has
2^i<=3^J_i. The integer affine numerator satisfies
  2^t*T^t(x)=3^j*x+B_t,
  B_t=sum_(odd positions i<t) 2^i*3^(j-J_i-1),
  3*B_t<=j*3^j.
The last bound is kernel proved using the actual prefix hypotheses.
If actual descent fails at t, then
  3*(2^t-3^j)*x<=j*3^j,
  x<=floor(j*3^j/(3*(2^t-3^j))).
The quotient increases with j below the contracting threshold. Define
  j_t=floor(t*log_3(2)),
  K_s=max_(1<=t<=s) floor(j_t*3^j_t/(3*(2^t-3^j_t))).
Its exactly checked maximum through19456 is13814799, attained at
t18403,j11611. A linear-time Lean sweep maintains q=3^j<p<=3q, doubles
p and increases j by at most one. Its soundness covers EVERY eligible j.
Python independently uses binary search in a table of powers of three.

CERTIFICATES AND AUDIT:
1. Native cutoff_19456 checks all times1..19456 with the strict
   comparison j*3^j<3*(13814799+1)*(2^t-3^j).
2. Native small_13814799 checks every start2..13814799. It stops at
   first coefficient drop and requires actual descent. Fuel1024;
   exhaustion is failure. Kernel scanCST_sound, scanCST_first and
   rangeCST_at prove the meaning of these finite checks.
3. Generic bounded_CST and survival_equivalence combine the two.
   CST_through_19456 and survivors_through_19456 are instantiated
   universal theorems, and RETAIN BOTH native evaluation axioms.
There are21 audited roots:17 kernel-only generic proofs,2 native
finite certificates, and2 native-dependent universal consequences.
Generic axioms are only standard propext/Quot.sound/Classical.choice.
The two extra axiom names are exactly
  CoefficientStopping.cutoff_19456._native.native_decide.ax_1_1
  CoefficientStopping.small_13814799._native.native_decide.ax_1_1.
Do not call the numerical universal result kernel-only.
Fresh sequential builds of CollatzAffine and CoefficientStopping passed
on Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The final
verifier authenticated and reused those same successful objects; the
source/object/compiler receipt is embedded in its record. Development
cache: /tmp/collatz-coefficient-stopping. Default reproduction rebuilds.

INDEPENDENT PYTHON REPLAY:
- All13814798 starts2..13814799, stopping at first ACTUAL descent and
  rejecting any earlier coefficient drop.48233504 shortcut steps;
  zero disagreements. Maximum first descent287, first attained at
  start13421671. Last full replay took9.281seconds.
- 19456 cutoff rows;20882 separate monotonicity comparisons.
- 196397 direct prefix/affine cases and63421 first crossings, checking
  the numerator bound; the only non-descending first crossing is(1,2),
  explicitly outside the theorem.
- Independent coefficient-word DP through256. Counts at12,16,20,24
  exactly match the four earlier actual survivor censuses. At32,64,
  counts41347483 and27542195013871668; larger exact counts in record.
- Exact binomial-tail sum at19456 with minimum endpoint odd count12276
  is less than10^-295 (decimal illustration8.0367994446434e-296).
Final verification passed2026-11-20T23:40:17.891161+00:00. All7 manifest
hashes authenticated. Reproduce:
  python3 verify_coefficient_stopping.py --threads 16
Optional --cache accepts only matching successful build receipts.

WRITTEN DENSITY AND ALL-HORIZON CONDITIONING DEDUCTIONS:
Parity words label residues modulo2^s, so coefficient-survivor word
count W_s gives natural density W_s/2^s. The numerical theorem makes
the actual survivor SET exactly these classes for x>1,s<=19456.
Even without the finite certificates, the reduction bounds the global
discrepancy set at each fixed s by finitely many starts belowK_s, so
the same natural-density formula already holds at EVERY fixed s.
The positive density bound10^-295 is NOT a pointwise exclusion, and
the all-odd source2^s-1 proves the survivor set is nonempty.

At ANY s>=2, within2<=x<2^s let A_s be actual survivors and G_s be
coefficient survivors. Then G_s is contained in A_s, and
  A_s\G_s is contained in[2,K_s].
Thus TV(Unif A_s,Unif G_s)=|A_s\G_s|/|A_s|<=K_s/|G_s|.
The same bound applies to EVERY deterministic future observable,
including a parity block of arbitrary length, by pushforward.
For s<=19456 the new finite theorem makes this distance exactly zero.

For the asymptotic bound ONLY, use the local WRITTEN logarithm theorem
in EXPLICIT-LOG-GAP.md. Let lambda=t*log2-j*log3>0. The cutoff is
j/[3*(exp(lambda)-1)]. Contracting pairs have11j<7t because3^7>2^11.
If t<2j and t>=10^4000, the local theorem gives lambda>t^(-21/5),
hence cutoff<t^(26/5)/3. If t>=2j then lambda>=t*log(4/3)/2 and the
bound is smaller. Finitely many smaller t are absorbed in a constant:
  K_s=O(s^(26/5)).
This is not a new kernel analytic theorem or a finite-test extrapolation.

Put theta=log_3(2), h=H_2(theta). Rotating any word with ceil(theta*s)
ones after a minimum partial sum gives a coefficient survivor, with
at most s preimages. Endpoint counting gives the other inequality:
  binom(s,ceil(theta*s))/s <=|G_s|<=sum_(j>=ceil(theta*s))binom(s,j).
Stirling and a geometric tail bound give lower2^(h*s)*s^(-3/2) and
upper2^(h*s)*s^(-1/2), up to constants. Therefore the WRITTEN result is
  TV(Unif A_s,Unif G_s)=O(s^(67/10)*2^(-h*s)).
This replaces actual survival by coefficient survival at the dyadic
source scale, NOT by independent fair bits or unrestricted geometric
gaps. It does not solve conditional binary mixing or force a drop.

EXTERNAL CONTEXT:
Normal web search was used under the user's standing fallback permission
because Tavily's extraction had dropped mathematical equations. Read
Rozier/Terracol's primary arXiv2502.00948v2, Sections1 and4, for CST and
paradoxical-prefix context. No theorem/computational range from it is
assumed by the finite Lean result. No novelty claim. The later Niu note
was inspected as context, but none of its claims are proof inputs.
No installations, credentials, agents, staging, commits or Git writes.

CONCURRENT WORK / NEXT ACTION:
PowerSavingDescent.lean, verify_power_saving_descent.py, the new
docs/POWER-SAVING-DESCENT.md and results/power-saving-descent appeared
from concurrent work. They were read-only here and left untouched.
The note states a WRITTEN fixed-total collision transfer, recursive
power-saving descent below x^theta for every theta>0, and a subpower
minimum bound with exponent gamma>~0.7487, without Tao mixing. The
Section9 review field still contained REVIEW-STATUS-PLACEHOLDER at the
last read. Inspect its newest state before relying on it or attributing
its work; this turn does not certify its asymptotic claims.
The full individual-orbit gap remains: no proof forces eventual
coefficient descent or excludes both cycles and escape. Study the new
power-saving note and the precise G_s conditional binary law next.

HEAD at final read:adbfb3a. The staged-entry SHA256 remains
db70a99dc91fd732e85e8b47a79bb2238703e2f4c6dbd5cb53a468a16ac50f98.
The index and all concurrent work were preserved. Use
--no-optional-locks for Git reads. These artifacts are unstaged here.

--- PREVIOUS HEADER, 2026-11-21 (conditioned Fourier obstruction) ---

Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after the conditioned Fourier obstruction milestone.

STATUS: ACTIVE. The full goal remains to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. This turn
established a written obstruction to a proposed uniform estimate, not
universal descent or an infinite counterexample. Previous turn and this
turn: progress, not completion or external blockage. All of this turn's
verification jobs are terminal; there is no live handle to poll.

2026-11-21 LATEST MILESTONE: LARGE CONDITIONAL FOURIER COEFFICIENT

Artifacts:
- docs/CONDITIONAL-FOURIER-OBSTRUCTION.md
- lean/ConditionalFourier.lean
- verify_conditional_fourier.py
- results/conditional-fourier/{verification.json,axioms.txt}
README and ATTEMPT, including its reproduction command, are updated.
The probability and complex-analysis argument is WRITTEN and has no
independent review. Nine supporting arithmetic roots are KERNEL proofs.
Exact finite Python checks are separate evidence, not an infinite proof.
No native Lean evaluation or new external theorem is used.

THE WRITTEN RESULT AND ITS PRECISE CONDITIONING:
Choose uniformly a positive gap word w=(a1,...,an) of total t=n+k,
where n>=16, k>=0, 128*k<=n-1. Put A_j=sum_(i<=j) a_i, A_0=0,
  B(w)=sum_(j=0)^(n-1) 3^(n-j-1)*2^A_j,
  q=3^n, F_n=2^(-t)*B mod q,
  G={w: 2^A_j<=3^j for every 1<=j<=n}.
Then P(G)>54034/64000>4/5. For the primitive frequency xi=2^t mod q,
  |E(exp(2*pi*i*xi*F_n/q) | G)| >22558/27017>4/5.
This rules out decay uniformly over ALL primitive frequencies AND
fixed totals after imposing coefficient survival. It does NOT disprove
decay for the geometric law conditioned ONLY on survival, with no total
fixed. Nor does it address only the near-critical growth ratio: these
families have k/n<=1/128 and strongly expanding affine multipliers.
The law is uniform words, equivalently uniform least representatives,
not uniform all actual integer survivors below a cutoff.

Every G word has a distinct least positive odd representative N_w<2^(t+1).
Every positive integer in its class mod2^(t+1) stays at least its own
start through all t shortcut steps. Odd endpoints follow from
  2^A_j*Syr^j(N)=3^j*N+B_j>=2^A_j*N;
intervening halving states are at least the later odd endpoint.
These finite prefixes may subsequently converge. For n=128*k+1, k>=1,
  #G >(4/5)*binom(129*k,k)>=(4/5)*129^k,
so the obstruction occurs on exponentially large families.

ELEMENTARY PROOF:
Write a_i=1+r_i, a uniform weak composition of k into n coordinates.
With D=n+k-1 and v=k/D, selected joint tails of total h satisfy
  P(r_i>=h_i for all selected i)=(k)_h/(D)_h<=v^h
when h<=k, and vanish otherwise. The termwise falling-ratio bound
is kernel checked. Expanding 2^r=1+sum_(h=1)^r 2^(h-1) then gives
  E 2^(r1+...+rj) <= ((1-v)/(1-2*v))^j.
Put a=2/3, Q_j=2^A_j/3^j, rho=2*(n-1)/(3*(n-k-1)), d=n-3*k-1.
Then Q_j>=a^j and E Q_j<=rho^j. For R=B/3^n=(1/3)*sum_(j<n)Q_j,
  R>=1-a^n, E R<=1+2*k/d,
  E|R-1|<=2*k/d+2*a^n.
If some Q_j>1, then Q_j-a^j>1/3; summing yields
  P(G^c)<=18*k/d+9*a^(n+1).
The assumptions imply d>=125*k, d>0 and a^n<1/512, so
  P(G)>54034/64000, E|R-1|<1274/64000.
Since xi*F_n=B mod q and 2*pi<7,
  |E(exp(2*pi*i*R)|G)-1|<7*1274/54034.
The reverse triangle inequality gives 22558/27017>4/5.
Infinite geometric sums, conditional expectations and complex estimates
are not formalized in Lean.

KERNEL AND EXACT VERIFICATION:
- Fresh sequential Lean4.33.1 builds of SyracuseEnergy and
  ConditionalFourier passed. Nine roots: tail_factor_cross,
  falling_ratio, total_ge_length, numerator_baseline, phase_congruence,
  endpoint_not_below, small_excess_denominator, baseline_tail,
  probability_margin. Only standard axioms; Classical.choice appears
  only in small_excess_denominator, probability_margin is axiom-free.
- Authenticated54 parent hash entries (9 from integer-horizon and its
  45 authenticated ancestors), then8 new manifest entries.
- 37,422 falling-ratio/tail-count checks;19,440 small compositions;
  63 generating-function moment groups;756 joint-tail identities;
  343 prefix moments;18 mean/path-failure comparisons.
- 165,124 exact word-phase and affine certificates in families
  (n,k)=(16,0),(129,1),(257,2),(513,2), with respectively
  1,128,32893,131325 coefficient survivors. Independently checked
  geometric-segment numerators against the gap recurrence and moments.
  1,350 translated actual word replays,421,878 shortcut steps,
  128 exponential-family count comparisons. Fourier certificates use
  exact rational moments and2*pi<7, not floating complex sums.
- Separate actual-survivor census:8,947,708 odd start/height cases,
  3<=x<2^s for s=12,16,20,24. Survivors226,2114,27328,286581.
  Four coefficient-count DP comparisons and16 exact binary-law TV
  checks. At s=24, the next12 bits have TV about0.04697247 from fair.
  This is a finite observation on a DIFFERENT law from the theorem.
  Actual and coefficient survivor counts agree in this finite census;
  no all-time Collatz stopping-time conjecture is inferred or assumed.
- Final record passed2026-11-20T23:21:51.956904+00:00. Reproduce:
    python3 verify_conditional_fourier.py --threads 16
  Default max height24; the last full check took about11 seconds.

WEB CONTEXT AND USER STEERING:
The user explicitly allowed normal web search if Tavily does not work.
The tavily-dynamic-search skill was read and disclosed. Tavily search
worked, but its extraction stripped equations; the normal web tool
supplied the mathematical source text. Inspected Tao's primary source
https://arxiv.org/html/1909.03562v7#S7 (version2026-07-16), Proposition7.1,
paired factors and the renewal/triangle slopes in Section7. This is
CONTEXT ONLY, not an input to the new theorem. Do not describe a tilted
version of Tao's estimate as proved. No installation or credential
access was needed. No subagents were used.

FULL-GOAL LIMIT AND NEXT WORK:
The obstruction leaves binary-adapted frequencies and the geometric
law conditioned only on survival open. The finite binary census does
not establish conditional mixing. Individual positive cycles and
escape both remain unexcluded. Do not iterate marginally fair blocks
as though independent of the entire history. The preceding sharp
integer-horizon UPPER theorem still depends on local WRITTEN premise(J),
not merely Tao1.14; its support LOWER theorem is unconditional.

CONCURRENT USER WORK:
The user committed during this turn. HEAD at final read:adbfb3a,
"updated with latest work from codex and claude". It includes the
preceding integer-horizon milestone and the first version of this
turn's new note/Lean file. A later untracked lean/PowerSavingDescent.lean
appeared; it was inspected read-only and left untouched, and its
referenced forthcoming note may be relevant next turn. Do not treat
concurrent files as assistant output or overwrite them. The index was
preserved; staged-entry SHA256 at this handoff is
db70a99dc91fd732e85e8b47a79bb2238703e2f4c6dbd5cb53a468a16ac50f98.
No assistant staging, commits, or Git writes occurred. Use
--no-optional-locks for further Git reads.

--- PREVIOUS HEADER, 2026-11-21 (integer horizon transition) ---

Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after the sharp uniform-integer continuation transition milestone.

STATUS: ACTIVE. The full goal remains to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. The previous
goal turn was progress (canonical transfer and integer rare-event bound).
This turn is progress (a stronger marked transfer, sharp transition, and
an explicit conditional obstruction), not completion or an external
blockage. All jobs are terminal; there is no live handle to poll.

2026-11-21 LATEST MILESTONE: SHARP INTEGER HORIZON TRANSITION

New artifacts:
- docs/INTEGER-HORIZON-TRANSITION.md
- verify_integer_horizon_transition.py
- results/integer-horizon-transition/verification.json
README and ATTEMPT, including its reproduction list, are updated.
The earlier PROFINITE-ERGODICITY note and four recent manifests were
left unchanged; their authenticated results remain available.

IMPORTANT DEPENDENCY CHANGE:
The stronger UPPER bounds use premise (J), Proposition 2.3 of the
project's docs/NATURAL-DENSITY-ALMOST-BOUNDED.md. This is a LOCAL WRITTEN
extension of Tao's paired Fourier and collision estimates retaining
the total valuation. It is NOT a kernel theorem and NOT a direct
quotation from Tao 1.14. Its source matches the older clocked-progression
manifest. Do not describe this new result as using only Tao 1.14.
The finite transfer and support LOWER bounds need no mixing theorem.
No new kernel probability result or independent review is claimed.

Notation: T is the shortcut map, U_s is uniform on 1<=x<2^s,
J_s is its number of odd steps in times 0,...,s-1, and B_(s,L) is
the parity block at times s,...,s+L-1. Put b=log_2(3), alpha=b/2,
D_s(L)=TV(Law(B_(s,L)(U_s)),Uniform_L).

WRITTEN RESULTS UNDER (J):
1. For each c<alpha and A>0, uniformly in 0<=L<=c*s,
   TV(Law(J_s,B_(s,L)), Binom(s,1/2) x Uniform_L)=O_(A,c)(s^-A).
   Consequently J_(s+L) is within that error of Binom(s+L,1/2).
   The earlier COUNT can be retained; the whole earlier WORD cannot.
2. If (L_s-alpha*s)/sqrt(s)->z in the extended real line, then
   D_s(L_s)->Phi(z/alpha). At L=floor(alpha*s), the limit is 1/2.
3. D_s(L_s)->0 IFF (alpha*s-L_s)/sqrt(s)->+infinity.
   The necessity and the supercritical limit 1 are UNCONDITIONAL.
   This square-root margin for ordinary integers differs from the
   diverging margin n*log_2(3)-L for canonical words with fixed n.

EXACT FINITE MARKED TRANSFER (written probability assembly):
For odd starts, t<s is the last odd position and n is the number of
earlier ones. For 1<=n<=t<s, set d=s-t, K=2^(d-1),
  p_(n,t)=2^-t binom(t-1,n-1), q_(s;n,t)=p_(n,t)/K.
These q are the exact (n,t) probabilities. Mark (0,0) has mass2^(1-s).
Let nu_(n,t)(r)=P(F_n=r mod3^n,A_n=t), and e_(n,t)(m) be HALF L1
distance from its uniform coarse lift at level m. That coarse law is
the PROJECTION of nu_(n,t), not the length-m law with total t.
Premise (J): for every A, sup_(n>=m,t) e_(n,t)(m)=O_A(m^-A).
It is unnormalized; no division by p_(n,t) is allowed for free.

Each word of total t has K source translates N_w+2^(t+1)k.
At time t they are Y_w+2*3^n*k. Take H=d-1+L future bits after
that odd state. The first d-1 must be zero to retain mark t.
With N=3^(n-m), M=2^H, r=N mod M, the full subprobability-law error
at every fixed k is <=e_(n,t)(m)+p_(n,t)*r*(M-r)/(M*N).
Restricting to the d-1 zeros contracts L1. Average over k with factor
1/K: the comparison law becomes EXACTLY q_(s;n,t)*Uniform_L.
There is no missing K or normalized rare-total probability.
Thus for any good set G of marks, the joint (n,t,B) TV is at most
  P(mark outside G) + sum_G [e_(n,t)(m)+p_(n,t)*rounding].
Each mark's contribution is also <=q_(s;n,t). The (0,0) contribution
can be charged exactly 2^(1-s)*(1-2^-L).

BINOMIAL SANDWICH BEHIND THE TRANSITION:
Take m=floor(s^(1/8)), D=ceil(log_2(s+1))^2, u=s^(1/4), and
good marks d<=D, n*b>=L+u. They automatically have n>=m for large s.
The errors total O_A(s^2*m^-A)+s^2*2^(-u+D+b*m)/4+O(2^-D),
smaller than every fixed inverse power after choosing A. Hence for
odd starts, TV<=P(b*Binom(s-1,1/2)<L+u)+superpolynomial error.
For all positive starts discard initial valuations a>ceil(log_2(s+1))^2;
the rest have odd horizon S=s-a. Couple Binom(S-1,1/2) to Binom(s,1/2)
by adding Binom(a+1,1/2). This costs only O(log^2 s) in the threshold.

Conversely kernel iter_horizon gives T^s x<3^J_s(x). On J_s<=h
there are at most3^h possible states, hence at most3^h continuation
words. For Z_s~Binom(s,1/2),
  D_s(L)>=P(Z_s<=h)-2^-s-3^h/2^L.
The 2^-s accounts for removing start0. Thus with
  r_s=s^(1/4)+b*(ceil(log_2(s+1))^2+2)+2=o(sqrt s),
  P(b Z_s<=L-r_s)-O_A(s^-A) <=D_s(L)
      <=P(b Z_s<=L+r_s)+O_A(s^-A), uniformly L>=0.
The standard binomial CLT gives the Gaussian profile; no renewal
theorem or irrationality exponent is needed for this deduction.

NEW QUANTITATIVE OBSTRUCTION ON ASCENDING-MULTIPLIER TOTALS:
At fixed (n,t), there are only C=binom(t-1,n-1) possible words.
The normalized coarse lift gives each fine residue at most1/3^(n-m).
Testing the support of the actual law proves
  e_(n,t)(m)/p_(n,t)>=1-C/3^(n-m).
If 3^n>=2^t and1<=m<=t/128, then the stronger uniform bound is
  e_(n,t)(m)/p_(n,t)>=1-2^(-t/64).
Arithmetic: 3^5<2^8 implies n/t>5/8; one term of (5+3)^t bounds
C<=8^t/(5^n*3^(t-n))<2^(31t/32), using
  (5^5*3^3)^4>2^65.
Also 3^(n-m)>=2^(t-2m)>=2^(63t/64). The ratio gives the bound.
So normalized TERNARY smoothing tends to maximal error in these
cohorts. This is not merely an unknown extension of (J). It does
NOT show that their BINARY continuation is biased: a pushforward
can shrink TV. Actual survivor conditioning is more restrictive
than the endpoint multiplier and is not identified with this model.

VERIFICATION (all decisions exact, no new native Lean checks):
- Authenticated45 parent hash entries, including the prior four
  recent records, the clocked-progression record, and original
  ProfiniteErgodicity source/verifier. Reused its kernel iter_class,
  iter_horizon, iter_bound, and the HorizonTransfer arithmetic.
  No new Lean build or kernel probability theorem was needed/claimed.
- Enumerated511 words of total<=9 in45 groups. Closed affine
  numerators and a separate dynamic residue recurrence agree.
- 165 exact conditional smoothing support lower bounds;
  1022 odd start/height cases;4097 word translates;9899 marked-law
  identities;2469 finite marked transfer bounds;820 exact marked
  masses;42 complete joint/marginal bounds.
- 1,118,460 positive start/height cases at s=8,12,16,20, including
  every positive integer below2^20. Four exact binomial prefix
  histograms,445 support-event lower bounds,3712 direct continuation
  replays. The Gaussian decimal comparisons are illustrations only.
- Exact rare-total support certificates for t=128,256,512,1024,2048,
  taking minimal n with3^n>=2^t and m=t/128. No word enumeration
  or claim of a conditional binary estimate at these sizes.
- Final record passed2026-11-20T22:53:27.500102+00:00; its9 hashes
  were authenticated. Reproduce with
    python3 verify_integer_horizon_transition.py
  (default --max-height20; finite core always goes through s=10).
  All jobs are terminal. No independent reviewer/agent was used.

FULL-GOAL LIMIT:
The count law reaches times below(1+alpha)*s~=1.79248*s, still short
of the existing small-credit endpoint certificate near5*s. Neither
individual positive counterexample type is excluded. To use this
direction for the full goal would need actual conditional binary
control or a different deterministic argument; normalizing the
ternary coarse-fibre approximation in the growth regime is ruled out
by the displayed support bound. Do not iterate unconditioned fair
blocks as if they were independent of the entire earlier history.

HEAD at final read:4cae0c3. The user index was preserved; staged-entry
SHA256 of git --no-optional-locks ls-files --stage remained
41b94db0da742100e4e89c2862ee1c2b25d181d2588889bee656dc5e14460417.
No assistant staging, commits, subagents, installations, credential
access, or new external research occurred. MEMORY was already dirty
on arrival from the preceding handoff refresh. Use --no-optional-locks
for further Git reads. This milestone is unstaged at this snapshot.

--- PREVIOUS HEADER, 2026-11-21 (canonical and rare-event transfer) ---

Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after the sharp horizon-transfer and uniform-integer rare-event milestone.

STATUS: ACTIVE. The objective is still to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. The new
result bounds exceptional COUNTS; it does not exclude every exceptional
orbit, an extra positive cycle, or escape. Previous turn: progress.
This turn: progress. The previous three manifests matched on arrival.
All verification jobs are terminal; no live handle needs observation.

2026-11-21 LATEST MILESTONE: LINEAR CONTINUATION AND INTEGER EVENT COUNTS

Artifacts: rewritten Proposition8.1 and Remark8.2, new Propositions8.3
and8.4, equations(8.1)-(8.8), in docs/PROFINITE-ERGODICITY.md;
lean/HorizonTransfer.lean; verify_horizon_transfer.py;
results/horizon-transfer/{verification.json,axioms.txt}.
README and ATTEMPT now describe the stronger results. The earlier
logarithmic-only horizon limitation and need for Tao1.17 are obsolete.
The new argument uses only the already external Tao1.14; it does
NOT need the new Lp estimate or a new external Fourier theorem.

EXACT CANONICAL-RESIDUE TRANSFER (written probability assembly):
W_n=(a1,...,an) has geometric weights2^-sum(a); N_n is its least odd
positive representative; Y_n=Syr^n(N_n) is the unique odd lift below
2*3^n of Syrac_n. Let G_(n,L) be the L parities at T(Y_n),...,T^L(Y_n).
For1<=m<=n, put M=2^L,N=3^(n-m),r=N modM. Then
  TV(Law(Y_n mod3^m,G_(n,L)), mu_m x Uniform_L)
    <= (1/2)||rho_n-rho_m||1 + r*(M-r)/(M*N)
    <= (1/2)||rho_n-rho_m||1 + M/(4*N).
The same bound holds after forgetting the coarse ternary address.
It is a general finite projection bound, not specific to Syracuse:
replacing the fine law by its uniformly lifted coarse marginal costs
the L1 term. Each coarse odd lift y has exactly the fine lifts
  y+2*3^m*k, 0<=k<N.
Their binary indices (Y-1)/2 form an arithmetic progression of unit
step3^m modM. Its counts are d or d+1 for N=d*M+r, giving EXACT
TV r*(M-r)/(M*N). The joint smoothed law has the same exact error.
Each single class separately has error<=1/N, uniformly in L.
Taking m~n/2 recovers the old uniform-in-L single-atom estimate using
Tao1.14 alone, so the former1.17/Erdos-Turan proof was replaced.

SHARP MARGINAL WINDOW (written, Tao1.14 for sufficiency):
For every epsilon>0 and A>0, uniformly for
  L <= (1-epsilon)*n*log_2(3), TV(G_(n,L),Uniform_L)=O_(A,epsilon)(n^-A).
Take m=floor(epsilon*n/2). More exactly, for any integer sequenceL_n,
  TV(G_(n,L_n),Uniform_(L_n))->0 IFF 2^L_n/3^n->0,
equivalently n*log_2(3)-L_n->+infinity.
Sufficiency: R=3^n/2^L->infinity, m=floor(log_3(R)/2), so the
rounding error<=R^(-1/2)/4 and the mixing error tends to zero.
Necessity needs NO mixing: the all-one m-gap word has probability
2^-m and residue-1 mod3^m, since B_m+2^m=3^m. Its whole coarse
cylinder has at most3^(n-m) binary images, so
  TV >=2^-m -3^n/(2^L*3^m).
On any subsequence3^n/2^L<=K, choose fixedm with3^m>=K*2^(m+1);
then TV>=2^(-m-1)>0. Exact certificates forK1..64 are in the record.

IMPORTANT CONDITIONAL LIMIT:
G_(n,L) is a deterministic function of the full earlier W_n. Thus
  TV(Law(W_n,G_(n,L)), Law(W_n) x Uniform_L)=1-2^-L EXACTLY.
The new marginal fairness cannot be appended as a fresh independent
block conditional on all the earlier gaps. The tilted laws relevant
to ascending words remain singular; this proof gives no ascent-
conditioned estimate or pointwise Collatz convergence.

NEW TRANSFER TO ORDINARY UNIFORM INTEGER STARTS (written Prop8.4):
Let alpha=log_2(3)/2 ~=0.79248 and B_(s,L)(x) be the parity block at
times s,...,s+L-1. For every0<c<alpha,A>0, everyL<=c*s and every
setB of L-bit words,
  P_(uniform 1<=x<2^s)(B_(s,L)(x) in B)
       <=s^2*|B|/2^L + C_(A,c)*s^-A.
This is a RARE-EVENT upper bound, not TV convergence of the whole
uniform-integer block law. It is stronger in scope than the preceding
canonical-weight statement, and ordinary integers are now covered.

Counting proof:
- For uniform oddx<2^s, firsts parities are fair with firstbit1.
  Let t<s be the last odd position and n the number of earlier ones.
  Then n~Binom(s-1,1/2), and the firstn complete gaps sum to t.
- Except exponentially small binomial tails and a selectable O(s^-D)
  trailing-zero event, n>=(1/2-zeta)s and s-t<=O_D(log s).
  For c<alpha choose epsilon,zeta so H=s-t+L-1 fits the linear
  canonical window H<=(1-epsilon)n*log_2(3).
- For each(n,t), words of total t have probability2^-t. Their least
  representatives N_w have exactly K=2^(s-t-1) translates below2^s:
  N_w+2^(t+1)k,0<=k<K. By the earlier kernel iter_class, their
  time-t images are Y_w+2*3^n*k. Translation permutes odd binary
  classes, so the full word-law rare-event bound is uniform in k.
- Dropping A=t and the last-odd restriction bounds bad words at
  fixed(n,t,k) by2^t*(|B|/2^L+O_Q(s^-Q)). Summing over k and
  dividing by2^(s-1) cancels exactly:K*2^t=2^(s-1).
  Summing at mosts^2 pairs gives the event bound, with Q>A+2.
- For all positive starts, remove initial2-adic valuation a. Groups
  a<=O(log s) have odd part uniform below2^(s-a), with the same
  time-s block corresponding to height s-a. Use c<c'<alpha;
  remaining groups have arbitrarily high inverse-power small mass.
- Binomial exponential moments for the uniform comparison bits give
  odd-frequency concentration: for c1*s<=L<=c2*s,0<c1<c2<alpha,
  the number of starts with |odd_count/L-1/2|>eta is
  O_(A,c1,c2,eta)(2^s*s^-A), for every A>0.
  Dyadic summation gives the same O_A(X*(logX)^-A) exceptional
  count at each x's OWN horizon s(x)=ceil(log_2(x+1)), with
  L(x)=floor(c*s(x)); finite zero-length cases are omitted.

VERIFICATION AND DEPENDENCIES:
- KERNEL:14 new roots, fresh standalone Lean4.33.1 build/audit,
  compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Odd lifts and
  uniqueness, progression decomposition, coprime binary/ternary powers,
  residue cancellation, count/TV numerators, concentration cylinder,
  binary class counts and cutoff equivalence. Standard logical axioms
  only, choice in4 roots, no native evaluation or added axiom.
  The existing iter_class source/hash was reused from the profinite run.
- EXACT PYTHON:1760 progression rows; full rational laws through6;
  266 joint/marginal transfer and smoothing checks,31120 atom bounds,
  266 spike lower bounds, binary widths including32 and64;64 explicit
  threshold certificates. Actual integers:16382 odd starts across
  heights2..14 and116 exact rare-event count comparisons,36 nonzero.
- WRITTEN:finite TV assembly, conditioning identity, all asymptotic
  statements and integer-count proof; no independent reviewer/agent.
  Only Tao1.14 remains an external analytic premise, not replayed.
- New record passed2026-11-20T22:31:38.799672+00:00.
  Parent pair/diagonal/energy records refreshed sequentially at
  22:31:31.540364,22:31:33.608933,22:31:35.306164 UTC.
  All28 hash entries on20 distinct files were authenticated.
  Reproduction, sequential:
    python3 verify_syracuse_collision.py --threads 16
    python3 verify_syracuse_diagonal.py --threads 16
    python3 verify_syracuse_energy.py --threads 16
    python3 verify_horizon_transfer.py --threads 16

The original Collatz gap remains: the inverse-power-of-log exceptional
count allows sparse ascending orbits, and the conditional continuation
needed to rule them out is not controlled. Extending/iterating the
uniform-integer block result would need to control the actual image
weights; no such iteration or all-orbit conclusion was proved here.
Do not repeat the obsolete logarithmic horizon restriction or say
that the new continuation result concerns only canonical weights:
Prop8.3 does, while Prop8.4 now covers uniform integer rare events.

The user committed both milestones during this turn: d12ecf7,
"updated with decent progress, got Lp convergence for every p<2",
and then 4cae0c3, "collatz push up", including the horizon work.
HEAD was 4cae0c3 and the working tree was clean before this final
handoff refresh. Staged-entry SHA256 (hash of
git --no-optional-locks ls-files --stage output) was
41b94db0da742100e4e89c2862ee1c2b25d181d2588889bee656dc5e14460417.
Use --no-optional-locks for status reads to avoid refreshing index
metadata. No assistant staging, commits, agents, installs or credential
access occurred. No new external research input was imported this turn.
The full goal remains active; there is no external blocker.

--- PREVIOUS HEADER, 2026-11-21 (quadratic-energy milestone) ---

Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after the unrestricted quadratic-energy and exact Lp-range milestone.

STATUS: ACTIVE. The objective remains to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. Neither
nontrivial positive cycles nor divergent positive orbits are excluded.
This turn made progress, not a completion or an external blockage.
All jobs are terminal. The new user environment advanced the local
date to November 21; the verification timestamps below are November 20 UTC.

2026-11-21 LATEST MILESTONE: ALL EXPONENT HISTORIES HAVE QUADRATIC ENERGY

Important update to the preceding handoffs: Lp membership for every
1<=p<2 is NO LONGER an open target when Tao 1.14 is retained. The
uniform increment estimate that would remove Tao is still open.
The unrestricted pair recurrence now has a quadratic bound in depth;
the earlier claim that arbitrary mixed histories were uncontrolled
should be read as referring to a depth-independent bound.

Artifacts: Propositions 2.10 and 2.11, equations (2.18)-(2.21), in
docs/PROFINITE-ERGODICITY.md; lean/SyracuseEnergy.lean;
verify_syracuse_energy.py; results/syracuse-energy/{verification.json,
axioms.txt,external-source.json}. README and ATTEMPT include the
result and reproduction command. Earlier pair/diagonal sources are
unchanged; their records were refreshed against the expanded note.

SOURCE DISCOVERY AND SCOPE:
Searching primary sources found a comment dated October 14, 2026 on
Tao's 2020 Syracuse post linking Naoufal El Jaouhari's manuscript,
"Uniform Syracuse atoms and exact density regularity with quantitative
Collatz predecessor counts", https://doi.org/10.5281/zenodo.23377671.
Its Section 5 gives an elementary quadratic-energy proof and Lp
interpolation. The TeX is 118553 bytes, SHA256
93b001f062794cbec6efe142bb382c983f64a7a1d0db10e72b44003dc9966521,
matching the README at repository tag paper-draft-2026-10-14h,
commit17e43a340f22ccc0cbd7063a0862a93f72373979 of
https://github.com/neljaouh/uniform-syracuse-atoms-lean.
The Zenodo description links an older f tag; use the h tag linked
by the actual matching manuscript. The source record pins these facts.
The companion uses Lean4.30.0-rc2. Selected formal statements and
definitions were read through the GitHub plugin, NOT rebuilt or
transitively audited. No blanket endorsement or new external premise
from that release is asserted. Its uniform atom-floor and predecessor
claims were not needed or adopted. The energy proof is reconstructed
in the note, with local arithmetic proofs and an improved constant.
Only Tao1.14 remains external for the Lp deduction.

WRITTEN UNRESTRICTED ENERGY BOUND, NO MIXING INPUT:
For E_n=||rho_n||_2^2 with FULL Haar probability on Z3,
  E_n <= (152*n^2+240*n+88)/81 <= (160/27)*n^2 <6*n^2 (n>=1).
The external paper uses unit Haar, so its energy is (2/3)*E_n.
Every normalized pair state satisfies J_n(s)<=E_n by Cauchy--Schwarz
and the affine Haar-preserving representation (incompatible states0).
Thus the bound covers ALL histories and all integer coefficients,
but grows with depth; it is not the unbounded-in-state, fixed-in-depth
majorant sought in (2.9).

The counting mechanism:
- Outer-first word w=(a1,...,an), A=sum a,
  B=sum_(j=1..n) 3^(j-1)*2^(a_(j+1)+...+an), y=B/3^n.
  The residue 2^-A*B with weight2^-A has the Syracuse law, by reversal.
- Fixed n,A: B identifies the word. For n>=2,
  B-3^(n-1)=2^an*B(shorter), with the shorter numerator odd.
  Recover an by its exact two-valuation, then induct.
- In a fixed residue/total fibre of size m, the numerators are
  distinct mod3^n lifts; sorted nonnegative quotients have rank>=j.
  Hence m^2<=m+2 sum floor(y)<=sum(1+2y).
- Cauchy--Schwarz over totals with g_A=1/[A(A+1)], sum<=1/n,
  and the tilted word law Ptilde(w)=3^n*4^-A, give
  E_n <= (1/n) Etilde[A(A+1)(1+2y)].
- Appending an OUTER letter gives B(av)=2^A(v)+3B(v).
  Ptilde(v)*2^A(v)/3^n=2^-A(v) changes to the original gap law.
  With tilted letter moments4/3,20/9 and original2,6:
    Etilde A=4n/3, Q_n=Etilde A^2=(16n^2+4n)/9,
    Etilde y=n/3, M_n=Etilde Ay=(5n^2-n)/9,
    S_n=Etilde A^2y=(76n^3+3n^2-19n)/81.
  M_(n+1)-M_n=(10n+4)/9;
  S_(n+1)-S_n=(8/3)M_n+(4/3)n^2+(86/27)n+20/27.
  Tonelli and these recurrences establish finiteness. Substitution
  yields the displayed bound. Keeping A(A+1) and the linear fibre
  term improves the manuscript's constant, without a novelty claim.

WRITTEN Lp CONVERGENCE, EXTERNAL TAO1.14 RETAINED:
V_n=rho_(n+1)-rho_n satisfies ||V_n||1=O_A(n^-A) for every A
by Tao, and ||V_n||2^2=E_(n+1)-E_n<24n^2 by the new bound.
Holder gives
  ||V_n||p <= ||V_n||1^((2-p)/p)*||V_n||2^(2(p-1)/p).
For each1<p<2, choose A so the n exponent is below -B-1.
Sum the norms: rho_n converges to the SAME rho in Lp and
  ||rho_n-rho||p=O_(p,B)(n^-B) for every B>0.
p1 follows directly from Tao. The earlier non-L2 theorem makes the
finite integrability exponents exactly[1,2). This is still a result
about the random Syracuse law, not every positive integer orbit.

VERIFICATION:
- KERNEL:12 new roots, fresh core Lean4.33.1 build and axiom audit,
  commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Fixed-total word
  injectivity, odd-power cancellation, outer append, quotient and
  rank bounds, scaled moment recurrences, polynomial and coefficient
  inequalities. No native evaluation or added axiom. Standard logical
  axioms only; Classical.choice occurs in6 roots. Infinite expectations,
  Cauchy--Schwarz and interpolation are not kernel formalized.
- EXACT PYTHON:31179 words, length<=6,total<=18;93 fixed-total groups;
  5977 nonempty fibres/rank inequalities;93 truncated energy bounds.
  Independent generating-function Taylor jets through depth32 check
  mixed moments; full exact Syracuse laws through5 and1014 normalized
  affine-pair comparisons, including the earlier resonance aliases.
- WRITTEN ONLY:the universal energy estimate and Lp interpolation;
  authoring-assistant self-review, no independent reviewer or agent.
- Final record:2026-11-20T22:05:03.525772+00:00, passed.
  Pair record refreshed22:03:43.216107 and diagonal22:04:23.075132 UTC.
  All21 manifest entries on16 distinct files were authenticated.
  The expensive original profinite run was reused by its source hashes.
  Reproduction, sequential:
    python3 verify_syracuse_collision.py --threads 16
    python3 verify_syracuse_diagonal.py --threads 16
    python3 verify_syracuse_energy.py --threads 16

REMAINING TARGETS AND CONTINUITY:
Linear growth E_n=O(n), bounded Delta_n, a full depth-independent
weighted majorant, and eliminating Tao's mixing dependency remain open.
Even proving them would not alone prove Collatz. An individual-orbit
arithmetic or integer-trace input is still missing; the profinite
statistical statements also hold under the3x-1 sign conjugacy.
Do not spend a new turn rediscovering Lp membership or presenting a
smaller quadratic constant as solving that global pointwise gap.

No agents, installs, credential access, assistant staging or assistant
commits occurred. The user staged the accumulated changes during the
final checks; the index then had SHA256
898684ba9968ee0a5cd788cabb24d792493575b8842e62803a09ad14ec13d816
instead of the earlier6a764019d524dec3e634b23d3a34694f137c3d3801cf7058658e66e9fe56e592.
HEAD was still b75580b. Preserve that index; this final memory correction
is a working-tree edit only.
The full goal remains active with no external blocker.

--- PREVIOUS HEADER, 2026-11-20 (diagonal-resolvent milestone) ---

Last updated: 2026-11-20 local time (Africa/Johannesburg), by Codex,
after the diagonal-resolvent and weighted resonance-family milestone.

STATUS: ACTIVE. The full objective is unchanged: prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. The new
estimate controls a specified part of the pair recurrence; it proves
neither the full collision bound nor convergence of every integer.
Both nontrivial cycles and divergent orbits remain open.

Previous goal turn: progress (19 roots and reachable unbounded overlaps).
This turn: progress. Its seven hashes were authenticated on arrival.
All work is now terminal; there is no live job requiring observation.

2026-11-20 LATEST MILESTONE: SUMMING EQUAL EXPONENTS AND ONE RESONANCE FAMILY

Artifacts: Propositions 2.8 and 2.9, equations (2.11)-(2.17), in
docs/PROFINITE-ERGODICITY.md; lean/SyracuseDiagonal.lean;
verify_syracuse_diagonal.py; results/syracuse-diagonal/verification.json
and axioms.txt. README and ATTEMPT include the result and command.

WRITTEN UNIVERSAL DIAGONAL BOUND, NO NEW EXTERNAL INPUT:
Retain the normalized pair state s=(p,q,c), min(p,q)=0, c even,
s not the identity, and the full positive operator K of (2.6).
Let D_op retain only equal exponents a=b:
  (D_op f)(s)=sum_(a>=1) 3*4^-a f(s_(a,a)),
with incompatible states killed. These weights sum to ONE, unlike
the full operator's pre-killing weight three. Define
  S_j(s)=D_op^j J_0(s), G(s)=sum_(j>=0) S_j(s).
G is cumulative weight for equal-exponent runs only.

Set delta=2^q-2^p and D=delta+c. For separated states, all valuations
below are of nonzero integers. The exact formulas are:
- delta=0: S_j=1[j<v3(c)], G=v3(c).
- delta!=0: r=v3(delta), v=v3(D). If v<=r, S_j=1[j<v], G=v.
- v>=r+1: z=-D/(3delta) is three-adically integral, and
  S_j=1 for j<r; S_j=pi_(j-r)(z) for j>=r;
  G=r+sum_(m>=0) pi_m(z) <=r+5.
  Here pi_m is the POINT MASS, not density, of the Syracuse variable
  modulo3^m with gap probabilities P(a)=3*4^-a (theta=3/4).
  Its support is the units for m>=1 and max pi_m <=(4/5)^m, since
  one parity of the final exponent is admissible, with total mass
  4/5 or1/5. The law is singular; no absolute continuity is needed.
- v>=r+2: z is divisible3, so the exact sharper value is G=r+1.
- For delta!=0 and N>=r, the remainder after N terms is at most
  5*(4/5)^(N-r), uniformly in the offset. Equal slopes have exact
  remainder max(v3(c)-N,0).
- At the initial rotation s_e=(0,2e,0), G=v3(4^e-1) exactly.

Independent derivation: a common j-gap word gives
  S_j=P(D+3*delta*Ftilde_j=0 mod3^(j+1)),
under the theta=3/4 law. Marginal consistency gives the formula.
There is also an explicit valuation potential V: v3(c) for delta0,
v when v<=r, r+5 when v=r+1, r+1 when v>=r+2, satisfying
  J_0 + D_op V <= V.
The critical valuation calculation uses continuation probability
at most4/5. This is an infinite written expectation inequality,
not a kernel probability theorem.

WRITTEN POSITIVE WEIGHTED RESULT FOR THE PREVIOUS RESONANCES:
Start at s_1=(0,2,0), take TWO CONSECUTIVE unequal exponent pairs
(b+1,b), (t+1,t), and then only equal pairs for any finite suffix.
The first child (0,1,2^b) is compatible exactly for b odd. The second
is (0,0,2^t*(2^b+1)/3), with diagonal cost exactly v3(b), since
  v3(2^b+1)=1+v3(b) for b odd.
Sum over ALL b,t>=1 and all finite equal-exponent suffix lengths:
  W=(3/4) sum_(b odd>=1) 4^-b*v3(b)
   =(3/4) sum_(k>=1) 4^(-3^k)/(1-4^(-2*3^k)) <3/250=0.012.
This includes the old b=3^n aliases and every odd multiple, not just
one alias at each level. It is a cumulative WEIGHT, not a probability
of a Collatz event. The interval is approximately0.011724472744561.
Its exact lower endpoint is268566544/22906492245. The upper endpoint
adds (3/4)*4^-27/(1-4^-54)^2, less than4.17e-17. The tail proof uses
3^j>=2j+1. Infinite sums and this enclosure argument are written.

IMPORTANT LIMIT AND NEXT TARGET:
G does NOT satisfy the full majorant condition (2.9). At s_1, G=1,
but the finite exact lower bound using 1<=a,b<=4 and three terms of
each child Green sum is
  sum 3*2^(-a-b)*G_3(s_(a,b))=67173/58240>1.
Do not present the diagonal drift inequality as a drift inequality
for K, or the0.012 bound as covering all histories. With R_op=K-D_op,
  J_n=D_op^n J_0 + sum_(j<n) D_op^j R_op J_(n-1-j).
The new estimate controls common runs; arbitrary interleavings of
unequal pairs remain unbounded by this argument. That weighted
mixed-exponent estimate is still the target. A full bound would
imply Proposition2.5, not the full Collatz conjecture. No individual
exceptional orbit or new beyond-horizon estimate is established.

VERIFICATION:
- KERNEL:15 new roots, two fresh sequential builds of the pair module
  and SyracuseDiagonal.lean, pinned Lean4.33.1 commit
  819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Diagonal normalization,
  parity and finite geometric weights, cleared critical budget,
  exact valuations of2^(3^n*m)+1 for odd m prime to3, and the tail
  exponent inequality. No native evaluation or added axiom. All use
  standard logical axioms; Classical.choice occurs in five roots.
- EXACT PYTHON:560 signed states;3360 independent forward/backward
  survival identities;3360 finite Green bounds;186 Bellman checks
  summing all gaps by periodicity; tilted laws through level5;
  768 rotation survivals;6 identity controls; aliases through n8;
  256 odd-power valuations; double counting through b511; exact
  rational tail enclosure and the67173/58240 countercheck.
- WRITTEN, SELF-REVIEWED ONLY:Propositions2.8 and2.9, their infinite
  sums and bounds. No independent referee or agent reviewed them.
- Final new record:2026-11-20T21:40:44.603553+00:00, passed.
  Parent pair record refreshed at21:40:42.535021+00:00 after the note
  changed; its tested source files were unchanged. Main profinite
  source/script and its earlier full run were reused by authenticated
  hashes. New and parent manifests contain14 entries on11 distinct
  files. Reproduction:
    python3 verify_syracuse_collision.py --threads 16
    python3 verify_syracuse_diagonal.py --threads 16

No agents, installations, credentials, staging or commits were used.
Targeted web searches did not provide a usable external bound; none
was imported. The user's index remains unchanged at SHA256
6a764019d524dec3e634b23d3a34694f137c3d3801cf7058658e66e9fe56e592.
The goal stays active, with no external blocker.

--- PREVIOUS HEADER, 2026-11-20 (reachable-pair milestone) ---

Last updated: 2026-11-20 local time (Africa/Johannesburg), by Codex,
after the reachable affine-pair collision milestone.

STATUS: ACTIVE. The objective is still to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. Neither
nontrivial cycles nor divergent orbits have been excluded. No goal
completion or blocked status was requested or recorded.

Continuation classification: progress. The preceding profinite
milestone was progress; this turn authenticated the actual source,
replayed its stale verification record, and proved a new obstruction
inside its proposed collision-bound approach. All jobs are terminal.

2026-11-20 LATEST MILESTONE: REACHABLE PAIRS WITH UNBOUNDED OVERLAP

Artifacts: Propositions 2.6 and 2.7 in docs/PROFINITE-ERGODICITY.md,
lean/SyracuseCollision.lean, verify_syracuse_collision.py,
results/syracuse-collision/verification.json and axioms.txt.
README and ATTEMPT include the result and reproduction command.

The starting worktree had newer results than the previous header:
- ProfiniteErgodicity.lean has 22 roots, including the quotient identity
  for binary digits and the Syracuse preimage shift, not just 20.
- Written Proposition 2.4 proves unbounded E_n = ||rho_n||_2^2 without
  Tao, via E_(n+1)-E_n = 2 sum_(e>=1) 4^-e I_e(n), where
  I_e(n) = integral rho_n(x) rho_n(theta^e(x)), theta(x)=4x+1.
  With Tao's L1 convergence, E_n grows at least linearly.
- Written Proposition 2.5 says a uniform bound on Delta_n=E_n-E_(n-1)
  would imply bounded L^p norms for every 1<p<2, removing the external
  mixing input for Theorems 1-7. This uniform bound is OPEN.
- Written Proposition 8.1, using Tao 1.17 and Erdos-Turan externally,
  establishes fair continuation for logarithmically many steps for
  Haar-weighted least odd representatives. It is not integer density
  and does not control ascending words or individual orbits.
The earlier scratch /tmp/cz/memory_add.txt described these additions;
the source and freshly replayed record now take precedence.

NEW WRITTEN RESULT (no new external analytic input):
Use U_n=1+3*Syr_n, an independent V_n, and normalized integer states
  s=(p,q,c), 2^p v = 2^q u+c, min(p,q)=0.
Define J_n(s)=3^n P(2^p V_n = 2^q U_n+c mod 3^(n+1)). It is zero
unless 3 divides 2^q+c-2^p. For a compatible state set
  d=(2^q+c-2^p)/3, h=min(p+a,q+b),
  s_(a,b)=(p+a-h, q+b-h, 2^(a+b-h)*d), a,b>=1.
Then J_n(s)=3 sum_(a,b>=1) 2^(-a-b) J_(n-1)(s_(a,b)).
This is a positive transfer operator, NOT a probability kernel.
J_n(0,0,0)=E_n and J_n(0,2e,0)=I_e(n).

Call a normalized state separated when c is even and it is not the
identity. Every child of a compatible separated state is separated.
Thus the target rotations never reach the exact identity. However,
this arithmetic separation does NOT imply bounded overlaps:
  b_n=3^n, t_n=(0,1,2^b_n)
is reached from the FIXED target s_1=(0,2,0) by the SINGLE transition
(a,b)=(b_n+1,b_n). Since 2^(3^n)=-1 mod 3^(n+1),
  J_n(t_n) = J_n(0,1,-1) = integral rho_n(x) rho_n(2x)
           = (5 E_n-3 E_(n-1))/4 >= E_(n-1)/2.
It is unbounded by the unconditional part of Proposition 2.4. These
are auxiliary pair states; no claim about an exceptional integer
orbit or a Collatz counterexample is being made.

CONSEQUENCE AND LIMIT:
There is no constant bounding all level overlaps on states reachable
from s_1, even its one-transition children. No finite-valued majorant
depending only on p,q and c mod 3^K at a fixed K can work on those
states either: t_n all have c=-1 mod 3^K for n+1>=K.
This is a precise obstruction to that kind of majorant, NOT a general
finite-state impossibility theorem. Entry into t_n has weight
  3 / 2^(2*3^n+1),
which is doubly exponentially small. The example does NOT disprove
the uniform bound on Delta_n, or even on I_1(n). The desired argument
must account for weights while allowing unbounded intermediate costs.

The concrete next target is equation (2.9): a nonnegative, unbounded
H on separated states with H>=J_0, K H<=H for the displayed weighted
operator, and sum_e 4^-e H(0,2e,0)<infinity. None has been constructed.
Do not retry a constant or fixed-ternary-precision majorant on the
whole reachable set. Height-sensitive estimates or bounds on the
weighted sum may still work. Even proving this analytic estimate
would leave the full Collatz conjecture unresolved.

Another written exact identity, (2.10): the average of I_e(n) over
e mod 3^n with v3(e)=k<n equals (3 E_k-E_(k+1))/2. In particular the
average over shifts prime to three is 2/3. This does not bound an
individual small shift.

VERIFICATION LEVELS:
- KERNEL: 19 fresh roots in SyracuseCollision.lean under pinned Lean
  4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Normalization,
  coefficient identities, parity preservation, all-depth exclusion of
  the identity, the cubic lifting congruence, and reachable congruent
  relations. Only propext and Quot.sound, with Classical.choice in
  three roots; no native evaluation or new mathematical axiom.
- INDEPENDENT EXACT PYTHON: forward rational Syracuse laws through
  level five; 27 pair recurrences; 11,660 substitutions of both
  rational branches; overlap identities and reachable aliases through
  level five; 129 modular power checks n=0..128; ten shell averages;
  37,968 exhaustive tree edges (gaps<=4, depth<=5, rotations 1,2,3).
  Truncated tree masses are LOWER bounds, not upper certificates.
- WRITTEN: integral identities, transfer recurrence, and the
  unbounded-overlap/majorant consequences. Not kernel theorems; no
  independent referee or agent reviewed these new propositions.
- FINAL NEW RUN: 2026-11-20T21:17:58.886611+00:00, passed. Seven hashes
  cover source, script, note, axiom log, and preceding source/script/
  record. If any covered file changes, rerun before relying on them.

The old profinite verifier's source hash was stale on arrival, while
its Lean source hash matched. Reran the full recorded command:
  python3 verify_profinite_ergodicity.py --threads 16 --limit 16777216
    --exact-levels 6 --float-levels 13 --fixed-time 16 --tilted-levels 11
It passed at 2026-11-20T20:59:01.033714+00:00 and now matches its source.
No existing tested source was edited. Reproduce the new checks with
  python3 verify_syracuse_collision.py --threads 16

A targeted Tavily primary-source search found Tao's 2020 discussion
of Syracuse distributions and predecessor densities; it did not
supply the required bound. No external theorem was added to the new
results. No agents, installations, credential access, staging or
commits occurred. The index SHA256 remained
6a764019d524dec3e634b23d3a34694f137c3d3801cf7058658e66e9fe56e592.

--- PREVIOUS HEADER, 2026-11-20 (read newer source and entry above first) ---

Last updated: 2026-11-20 local time (Africa/Johannesburg), during an
active goal turn with Claude Code (Fable 5.2, max effort).

STATUS: ACTIVE. On 2026-11-20 the user resumed work with the session
goal "solve the conjecture" (a Stop hook holds the session open until
the goal is met). The objective is unchanged: prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. Nothing in
this entry is a proof, and no progress percentage is implied.
All processes are terminal; no running job needs observation.

2026-11-20 MILESTONE: PROFINITE ERGODICITY (WRITTEN + KERNEL ARITHMETIC)

Artifacts: docs/PROFINITE-ERGODICITY.md, lean/ProfiniteErgodicity.lean,
verify_profinite_ergodicity.py, results/profinite-ergodicity/.
README row and ATTEMPT paragraph + reproduction command were added.
Nothing was staged or committed; the user handles git.

What is claimed, and at what level:
- KERNEL (20 roots after the late addition of iter_bound,
  iter_horizon, iter_least_residue: a start below 2^t*B lands below
  3^j*B; so for n<2^t the iterate T^t(n) is below 3^j and equals the
  least residue mod 3^j of the iterate of every member of its class
  mod 2^t; Lean 4.33.1, commit 819816b2..., standalone, no
  native evaluation; axioms only propext, Quot.sound, and
  Classical.choice in preimage_classification; basin_invariant and
  predecessor_invariant are axiom free): one-step class transport
  T(c+2Mk)=T(c)+Mk (c even), T(c)+3Mk (c odd); t-step transport
  iter t (n+2^t M k)=iter t n+3^(odds t n) M k with equal odd counts;
  three-adic contraction iter_residue; inverse branches and their
  classification; pointwise transport of any T-invariant predicate;
  invariance of the basin of one and of predecessor sets away from the
  target; T^2(4a+2)=T^2(4a+1)+1 and the modular form of
  A1 A0 = A0 A1 + 1/4; sum over parity words of 3^(odd letters)=4^t.
- WRITTEN, with Tao's Proposition 1.14 (fine-scale mixing of Syracuse
  offsets, arXiv 1909.03562) as an EXTERNAL input that was not
  replayed: (1) the three-adic Syracuse law is absolutely continuous
  with L1-convergent, uniformly integrable level densities; (2) bounded
  harmonic functions of the branch chain y->y/2, y->(3y+1)/2 on
  Z_3 x prod_{p>=5} Z_p are constant; (3) the shortcut map is
  nonsingular and Haar-ergodic on the profinite integers, also after
  adjoining a stopping-time counter mod q, an irrational rotation
  (solenoid dual to Z[1/6]) or the logarithmic scale mod L; (4) every
  set E of positive integers with E symmetric-difference T^-1(E) of
  density zero has d_Lambda(E cap (c+MZ))=d_Lambda(E)/M for every
  generalized limit Lambda built from long logarithmic windows (Banach
  limits of window averages; only positivity, normalization, vanishing
  on null functions and dilation invariance are used; NO natural
  density inside a class is claimed); lower/upper logarithmic densities
  scale exactly by 1/M; positive lower natural density passes to every
  class; (5) in the basin of one, total stopping time and odd-step
  count are uniformly distributed mod q, q' jointly with residue
  classes; (6) with the external PLD theorem: Collatz iff in SOME one
  residue class the convergent starts have relative upper natural
  density one.
  Also WRITTEN and self-contained (no external input): Proposition
  2.2, the theta-tilted three-adic law is SINGULAR for theta above
  theta_c=0.6091 (root of H_2(theta)=theta log_2 3), by the
  entropy-versus-ball-measure count; divergent orbits (lower odd
  frequency at least 0.6309) and cycles with minimum at least 9
  (frequency at least 1/log_2(3+1/n_0)) lie on the singular side, where
  uniform integrability fails. Lemma 7.1 is the general transfer
  lemma (fibre group Gamma, approximate equivariance, domination)
  from which Theorems 4 to 7 follow.
- SECOND INDEPENDENT REVIEW (another referee subagent, same day)
  covered Proposition 2.2, the generalized-limit paragraph, Lemma 7.1,
  the rewritten proofs of Theorems 5 to 7, Section 8 and Remarks 4.2,
  5.2: no failing step; it corrected the numerical description in
  Remark 2.3 (level-to-level L1 distances do NOT plateau except at
  theta=0.9; the right statistic is the distance to level one; L2
  growth is forced for every theta>1/2 by the diagonal term) and two
  wording slips. It also found that single cutoffs can mislead for
  Theorem 5: joint cells of (sigma mod 2, odd count mod 5) deviate by
  0.033 to 0.026 from 1/10 up to 2^24, oscillating with period two
  octaves (near resonance 5 log_2 3 = 7.925), while two-octave window
  means are within 0.0017. Added after the second review:
  Proposition 5.3 (unique absolutely continuous invariant probability
  lambda_2 x rho_inf lambda_3 x lambda', ergodic, Haar-a.e. orbit
  equidistribution) and the horizon paragraph of Section 8.
- THIRD INDEPENDENT REVIEW (narrow, same day) covered Proposition 5.3,
  the rewritten Remark 2.3, the resonance remark after Theorem 5 and
  the horizon paragraph: no theorem-level error. It corrected the
  damping heuristic (amplitude is proportional to |E e(0.0075 o(n))|,
  measured 0.65 at 2^16 and 0.53 at 2^24 with std of the odd-step
  count about 20 and 25; a factor 1/10 extrapolates to about 2^78;
  reviewer figures, not in the record), the wording "next L parities
  ARE the low binary digits" (false: they determine each other), and
  added the clause 3 not dividing k for Tao's Proposition 1.17. The
  corrections made after it were not re-read.
- INDEPENDENT REVIEW (one adversarial referee subagent, 2026-11-20):
  no error found in Theorems 1 to 4 and Corollaries 6.1 to 6.4;
  Theorems 5 to 7 were judged true but under-proved, now repaired via
  Lemma 7.1; one wrong inference in Section 8 (level sets of the
  relative time) corrected; a false aside in Remark 2.1 removed;
  external-input accounting corrected. The rewritten Section 7 and
  Proposition 2.2 were NOT re-read by the referee. This is a review,
  not a certification.
- EXACT FINITE: rational Syracuse laws for m<=6 (mass, support, 15
  marginal consistencies); the stopped-chain law of Lemma 3.1 equals
  L_1 rho_{n-1} for n<=5 (81 residue masses, exact); exact fixed-time
  collision sums t<=16;
  18,560 integer counting identities (stopping-time residues, joint
  residues with odd counts, 3x-1 basin labels) up to about 1.68e7;
  the stationary-law formula of Proposition 5.3 for k<=4; the horizon
  bound and binary-digit identity exhaustively for all starts below
  2^s, s<=16, L<=12 (1,572,840 cases). Final verifier command:
  python3 verify_profinite_ergodicity.py --threads 16 --limit 16777216
  --exact-levels 6 --float-levels 13 --fixed-time 16 --tilted-levels 11
  (about ten minutes). Any edit to the script or the Lean file
  invalidates the recorded hashes; rerun before reporting.
- STATISTICAL ILLUSTRATION ONLY: n<=2^24. 3x-1 basins 0.3276, 0.3243,
  0.3482, uniform over classes within 0.0031; stopping-time residues
  within 0.0038; odd-count residues within 0.0091; exponential sums
  against sqrt2, golden ratio, log2(3) below 1e-4.

Method in one paragraph: a T-invariant set of integers defines, via a
dilation-invariant mean, a measure on the profinite integers dominated
by Haar measure; its density phi satisfies phi o T = phi. Conditioning
on the first t parities (Bernoulli base) turns phi into a bounded
harmonic function h of the fibre chain. Stopping the chain at odd
steps gives the law L_1 rho_{n-1}, uniformly integrable by Tao; an L1
approximation removes the Z_3 dependence; strict convexity in L2 and
the commutator translation by 1/4 remove the rest.

Observations recorded but NOT proved: the Syracuse density appears not
to be square integrable. ||rho_m||_2^2 grows by about 0.47 per level
(m<=13) and the fixed-time norm by about 0.36 per step (t<=16). The
diagonal part is exactly 1 for all t, i.e. (1+3)/4=1, the same
identity as mean-one multipliers; among qx+1 maps only q=3 is
critical in this sense. Level-to-level L1 distances fall from 0.476
to 0.140 (m=2..13) with steepening local exponent.

Numerical observation, NOT a theorem (scratch scripts only): for
parity sequences drawn i.i.d. Bernoulli(theta), theta from 0.2 to
0.99, the binary digits of the corresponding two-adic integer look
normal over 60,000 digits (digit frequency within 0.005 of 1/2,
5-block frequencies within 0.002 of 1/32) and independent of the
parity bits. Exact identity behind it: digit_s = parity_s XOR
parity(T^s(x mod 2^s)), and T^s(x mod 2^s) is the least residue of the
three-adic chain started at 0. A proof would need Tao-type Fourier
decay for theta-tilted Syracuse offsets. It would explain why no
finite automaton can recognise ascending residues.

Second numerical observation (singularity above theta_c is now the
written Proposition 2.2; the numbers and the absolute continuity
below theta_c remain unproved illustration): tilted Syracuse laws
(gaps i.i.d. with P(a=k)=theta(1-theta)^(k-1); theta=1/2 is Tao's
case) computed exactly modulo 3^m, m<=11. theta=0.2: level-to-level
L1 distances and Fourier maxima decay geometrically and the squared
L2 norm stays near 1.576. theta=1/2: critical (linear L2 growth).
theta=0.631, 0.75, 0.9: squared L2 norms grow geometrically and the
L1 distances stay near 0.47, 0.79, 1.13, so the law looks singular.
This matches the dimension count H_2(theta)/(theta log_2 3), which
drops below one at theta_c = 0.6091, where 2^H(theta)=3^theta. All
ascending regimes (theta > log_3 2 = 0.6309) are on the singular
side: typical ascending parity words have essentially distinct
three-adic images. Maximal Fourier coefficients over frequencies
prime to three still decrease slowly at theta=0.75 (0.72 to 0.35) and
barely at theta=0.9 (0.87 to 0.76). Tao's Proposition 1.14 therefore
has no direct analogue for ascending tilts; any normality proof there
needs a different argument.

LIMITS, STATED PLAINLY (do not rediscover):
- Theorems 1 to 7 also hold for 3x-1 (Sections 1 to 5 by the
  reflection n->-n; the integer transfer is rerun with C={x=1 mod 3}).
  It has three basins, each uniformly distributed; their positive
  density is numerical only (the external PLD theorem is about 3x+1).
  So density, ergodic, Bohr and scale uniformity can never exclude an
  exceptional component. Any proof must separate 3x+1 from 3x-1, and
  the only known separating information is explicit and finite
  (verified ranges, small cycles).
- With PLD, "p_1=1" is equivalent to the conjecture, and each
  hypothetical component of minimum m carries density of order 1/m.
  Upper bounds on the density of starts never going below y would
  need to beat 1/y; that is again the full problem.
- Integer-valued equivariant data (relative time on a divergent
  component) have level sets of d_Lambda zero for every Lambda (via
  Lemma 7.1 with a counter mod q; logarithmic density zero, natural
  density zero NOT shown); finitely additive limits see no
  contradiction.
- Heuristic only: pointwise level densities rho_m(n) at integers equal
  sums over m-th generation Syracuse predecessors p of 3^m/2^|a|, about
  n/p. They converge slowly and irregularly (rho_m(1): 1.00 at m=1,
  0.50 at m=13) and involve the residue 2^sigma/(3^odd p) of
  predecessors, so no clean constant such as 2 ln(4/3) was confirmed.
  Do not quote a numerical identity for rho*(1).
- Finite-state certificates (matrix interpretations for the
  Yolcu-Aaronson-Heule rewriting system, automatic ranking relations)
  were judged hopeless on a heuristic argument only: a potential would
  have to anticipate digits of 3^-k mod 2^(k+1) inside generic-looking
  blocks. No barrier theorem was proved and no search was run.

Literature check on 2026-11-20 (web search, not exhaustive): no
accepted proof of Collatz exists. An arXiv paper 2608.27617 on
Wirsching's predecessor-density program and several unrefereed
preprints were listed; none was reviewed.

ENVIRONMENT CHANGES 2026-11-20:
- elan installed leanprover/lean4:v4.33.1 under
  ~/.elan/toolchains/leanprover--lean4---v4.33.1 (compiler commit
  819816b2e0a3bf405af45ae5c7af2491d8f5bee6, identical to the recorded
  one). The new verifier finds this binary from lean-toolchain, or
  takes --lean /path/to/lean. /tmp/lean-4.33.1-linux and
  /tmp/collatz-locality-dev no longer exist.
- Running `lean` through elan OUTSIDE the repository directory pulls
  the default channel; this once installed v4.36.0, which was removed
  again. Call the pinned binary by absolute path when working in /tmp.
- Scratch files are in /tmp/cz and are not part of the project.

Third numerical observation, NOT a theorem: for a uniform below 2^s
the residue T^s(a) mod 8 tends to uniform with error about 0.69^s
(1e-4 at s=26). For ASCENDING a below 2^s (multiplier 3^j/2^t never
below 1 through time s; 286,581 classes at s=24) the collision
probability of T^s(a) mod 2^L times 2^L is 1.0000, 1.0008, 1.0138 for
L=4, 8, 12, which is the pure sampling value 1+2^L/count. So the first
parities beyond the information horizon look uniform even on the
never-descending classes. Exact reformulation: T^s(a_w) mod 2^L is
-3^j times the two-adic digits s..s+L-1 of Q^-1(w 0^infinity), and
T^s(a_w) is the least non-negative residue of the three-adic offset.
A power-saving proof of this equidistribution for L proportional to s
would improve the classical count X^0.95 of starts below X that never
descend. Averaging over the top digits h (starts a_w + 2^s h) is easy
and exact; the slice h=0 is the whole difficulty.

Fourth numerical observation, NOT a theorem: the relative entropy
int rho_m log rho_m of the Syracuse level laws is 0.462, 0.630, 0.742,
0.824, 0.886, 0.935, 0.975, 1.009, 1.037, 1.062, 1.083, 1.101 for
m=1..12 (floating point). Increments shrink roughly like
0.76 m^-1.5, so the entropy looks bounded (rho in L log L) while the
squared L2 norm grows linearly and the maximal density grows like
1.5^m. The minimal density on units decreases slowly (1.0 at m=1,
0.053 at m=12); whether it stays bounded below is open. A bounded
entropy would by itself give uniform integrability.

Fifth observation, partly proved in scratch only: the branch chain
modulo 3^k M (M prime to six) has a UNIQUE stationary distribution
(A_1^k is constant = -1 mod 3^k; translation by 1/4 is transitive mod
M), so T has an invariant probability lambda_2 x m_3 x lambda' with
m_3 the unique stationary law on Z_3; with Tao it is absolutely
continuous with density rho_inf(u)=(1/2) sum_k 2^-k kappa(2^k u),
kappa=L_1 rho (checked against the finite chain for k<=3 to 1e-14;
masses mod 9 are 8,16,11,4,2,22 over 63 on residues 1,2,4,5,7,8).
Then T is ergodic for it, it is the only absolutely continuous
invariant probability, and Haar-almost every profinite orbit
equidistributes for it (classes 0,1,2 mod 3 with frequencies 0, 1/3,
2/3; random 4000-bit integers agree within 0.0014 over 3000 steps).
This is now Proposition 5.3 of the note (read by the third review,
no error found), with an exact rational check of the stationary formula
for k<=4 and of the single recurrent class for M in {1,5,7,11,35} in
the verifier.

Sixth observation (exact identities, numerics, NO theorem): for a
parity word w of length s with j odd letters, T^s(a_w) mod 2^L is
determined by j and by the first L binary digits of the real number
lr(c_w 2^-(s+L) mod 3^j)/3^j in [0,1) (lr = least non-negative
residue; the two-adic digits of -c/q are the parities of
lr(c 2^-i mod q)). So "the next L parities beyond the horizon are
equidistributed" is equidistribution of Syracuse offsets in the
ARCHIMEDEAN sense at dyadic scale 2^-L. The residue involved is the
one attached to the word w 0^L, that is 2^-L times the offset of w, so
the Fourier coefficients at integer frequency k are values of the
characteristic function of the offset at xi = k 2^-L mod 3^j
(equivalently small integer frequencies k for the offset whose last
gap is lengthened by L). Tao's Proposition 1.17 gives n^-A for every
frequency prime to three, for fair coins. The numbers below were
computed for xi = k itself (no shift by 2^-L); the shifted case was
not computed separately. Numerically (levels 4..12) fixed low
frequencies decay geometrically for every tilt (theta=0.5 about
0.55^n; 0.75 about 0.84^n; 0.9 slowly), and the maximum over the band
3 not dividing k < 2^n decays like 0.76^n at theta=0.5, 0.94^n at
0.75, 0.99^n at 0.9. An improvement of the classical exponent 0.95
for starts that never descend would follow (heuristic reduction by
Parseval and Cauchy-Schwarz, tails and the dependence on j not
worked out) from a MEAN-square bound
2^-L sum_{0<|k|<=2^L} |phi(k)|^2 << 2^-1.05L for the uniform law on
ascending words with L = c s; with band decay 0.94^n this allows c
about 0.1 and exponent about 0.945. Exact form of the identity,
checked on 3,983 random cases with no mismatch:
T^s(a) = -3^j floor(2^L z/3^j) mod 2^L, z = lr(c_w 2^-(s+L) mod 3^j),
for a below 2^s with parity word w, j odd letters and offset c_w. Proving such decay runs into the
same near-aligned phases (backward doubling orbit of k/3^M near 0)
that limit Tao to polynomial decay. Not attempted.

Research lead (heuristic analysis only, nothing proved): a route to
the exponent below 0.95. Write the characteristic function at an
integer frequency k as E prod_m e(k 2^-S_m / 3^m), S_m the sum of the
last n-m+1 gaps. Then (k 2^-l mod 3^m)/3^m = t/2^l + k/(2^l 3^m)
with t = -k 3^-m mod 2^l, so a factor is nearly 1 ("black", Tao's
terminology) exactly when the two-adic digits of -k/3^m just below
position l form a long run of equal digits. Runs persist under
multiplication by three, which gives Tao's triangles in the (m,l)
plane: the lower edge rises by log_2 3 = 1.585 per level, the top is
fixed, and the renewal walk rises by 1/theta per level (2 for fair
coins, 1.585 at the ascending boundary theta = log_3 2, where the
walk runs PARALLEL to the lower edge). Two runs of length >= B at one
level are at least about B apart (same computation as Tao's
separation lemma). For |k| <= 2^(cn) a triangle of size about cn can
sit anywhere on the walk's path (take a continued-fraction convergent
of 2^l/3^m), costing a fraction O(c) of the steps; frequency
2^(1.585n) at theta = log_3 2 is black on the whole path, consistent
with singularity, but lies far outside the low band. What is missing
is an exponential (not polynomial) version of Tao's renewal estimate
for the uniform measure on ascending words. Numerics in this entry
support exponential decay in the band. This is a multi-week project,
not a session task.

CANDIDATE NEXT STEPS (none started): exactness (trivial tail field) of
the profinite map; an averaged Wirsching-type formula tying
predecessor densities to the Syracuse density over three-adic classes;
normality of binary digits for Bernoulli(theta)-typical two-adic
integers under the parity conjugacy (digit s equals parity s XOR the
s-th parity of the truncation mod 2^s); a rigorous finite-state
barrier theorem; archimedean (mod 2^L) equidistribution of least
residues of Syracuse offsets on ascending words, aimed at the
exponent 0.95; polynomial phases through Lemma 7.1 (labels
(n^2 alpha, n alpha) in the square of the solenoid; the commutator
B_1 B_0 (B_0 B_1)^-1 is then an Anzai skew translation
(z,u,v) -> (z+1/4, u+v/2+const, v+const), ergodic by the usual
Fourier argument since Z[1/6] is torsion free; equidistribution is
Weyl for quadratics; this would give Lambda-orthogonality of every
invariant set to e(alpha n^2); SKETCH ONLY, not written up, not
reviewed); an elementary proof of uniform integrability through a
bounded relative entropy m log 3 - H(Syr_m) (convexity alone gives
growth (2/3) log 2 per level; the needed gain is the overlap of the
branches L_a rho_m, which is where Tao uses Fourier analysis; not
attempted). None of these is a route to the full conjecture.

