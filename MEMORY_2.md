# Collatz project memory — archive part 2 of 8 (2026-10-12 to 2026-10-13)

Archived verbatim from MEMORY.md on 2026-11-21 when the file was split
for size. Contents: dated log from '2026-10-12: approximation uniform over every predecessor target' through '2026-10-13: return-image logarithmic moments and finite integer sampling'.
Original MEMORY.md lines 9697-12078.

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_1.md](MEMORY_1.md). Newer part: [MEMORY_3.md](MEMORY_3.md).

---

## 2026-10-12: approximation uniform over every predecessor target

The full proof/disproof goal remains active and unresolved. There is no
blocker or live compiler to resume. The completed verifier session was
41536; its final record reports passed at
2026-10-12T15:52:39.109292+00:00. No positive counterexample was found.

New `docs/UNIFORM-PREDECESSOR-APPROXIMATION.md` proves, conditional on
the earlier written uniform first-passage estimates, that

  sup_(a>=1) |R_X(a)-r_a| = O((log X)^(-c)),
  R_X(a) = #{1<=n<=X: n reaches a}/floor(X).

This constructs the limits directly and strengthens the earlier
fixed-target density statement. The constants are independent of a, so
targets may vary with X. The result does not assert that r_a is small
when a varies. It is uniform convergence of the target-indexed function,
not total variation convergence of whole orbit-value sets.

The exact argument works for any passage predicate. Let F_H(n) be the
first ordinary odd state <=H, or infinity if no entry occurs. If n
reaches a, either the landing itself reaches a or F_H(n)=F_H(a). Thus
for any source law with passage law q,

  0 <= P(n reaches a) - sum_(odd b<=H) q(b) 1_(b reaches a)
    <= q(F_H(a)) <= maxatom(q).

This includes even and cyclic targets and nonentry. It assumes no
independence between landing and future behavior. The earlier flow
note's Section 2 supplies nu_H, with TV error O((log Y)^(-c)) for odd
source intervals [Y,2Y), Y>=H^alpha, alpha=1.001, and maximum atom
delta_H=O((log H)^(-c)), including infinity. Choosing H=floor(Y^(1/alpha))
gives a target-uniform Cauchy estimate for every larger source scale Z.
Dyadic mixing and initial valuations transfer it to positive sources.
The initial-halving discrepancy for any single target lies among the
starts 2^j a and is bounded uniformly by 1+floor(log_2 X) counts.

For each fixed H this also gives the finite-mixture formula

  0 <= r_a - sum_(odd b<=H) nu_H(b) 1_(b reaches a)
    <= nu_H(F_H(a)) <= delta_H, uniformly in a.

The mixture retains the actual seed orbits. Certifying all seeds up to
one tested floor gives a bound outside their finite orbit union, but
does not certify arbitrarily large floors or yield a numerical analytic
error constant. No general decay along divergent orbits follows.

New `lean/PassageApproximation.lean` imports only CollatzContradiction.
It constructs a noncomputable first-passage mark and checks eleven
theorems: first-entry existence and uniqueness; finite/nonentry mark
characterizations; reachability transitivity; suffix transport; nonentry
after a hit; landing-hit inclusion; the passage comparison; early-hit
mark equality; and its odd-floor specialization. Standard axioms only
(propext, Classical.choice, Quot.sound, or subsets), without sorry,
native evaluation, extra axioms, or warnings. The analytic convergence
and rates are not Lean theorems. The noncomputable mark does not decide
whether an arbitrary orbit ever enters.

New `verify_uniform_predecessor_approximation.py` compiled the new module
afresh with Lean4.33.1, commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6, in an isolated temporary
directory. Only CollatzContradiction was reused from the validated
`/tmp/collatz-killed-operator-build` cache, checking compiler version and
source, object, and log hashes. Default reproduction builds both modules
sequentially. No external PLD modules were rebuilt.

The independent exact Python replay followed all 2048 original source
orbits through their first repeat, obtaining a closed universe of 4457
reachable targets (maximum value 1276936). It checked source cutoffs
32,128,512,2048 and ten predicates, including empty and partial-entry
sets. Across those 40 population/predicate comparisons it passed:

- 17828 initial-halving target bounds;
- 27200 landing-orbit inclusion checks;
- 1469630 early-hit passage-mark equalities;
- 178280 target histogram comparisons.

Both finite-population target vectors vanish outside the complete closed
universe, so those comparisons cover every possible target for the
represented populations. This is a finite replay, not an asymptotic or
universal convergence certificate. Records and two Lean logs are under
`results/uniform-predecessor-approximation/`; the verification record
has 11 dependency hashes. It also revalidated all 14 hashes in the
preceding flow record and all 12 in the density written-review record.
README and ATTEMPT link the new result; prior analytic notes and their
records were not modified in this turn.

NEXT: uniformity alone does not bridge the remaining gap. In a hypothetical
divergent component of density lambda>0, choose a forward target a_(j_X)
beyond all meeting points of its finitely many starts <=X and with
a_(j_X)>X. Then R_X(a_(j_X)) equals that component's proportion up to X,
so both it and r_(a_(j_X)) can tend to lambda. First-passage uniformity
therefore supplies no smallness at such targets. A separate estimate
must rule out the possible divergent seed orbits in the finite mixture,
or establish r_1=p_1=1; nontrivial cycles also remain unexcluded.
No staging, commits, or Git writes were performed.

## 2026-10-12: unused branch mass and the reciprocal-density barrier

The full proof/disproof goal remains active and unresolved. The previous
turn was progress: its passage comparison and uniform-density deduction
were saved and verified within their stated scopes. This turn examined
whether the inverse density flow could force mass toward a finite cycle.
No complete proof, positive counterexample, or external blocker was found.

New `docs/DENSITY-BRANCH-LEAKAGE.md` makes the remaining density comparison
precise. On a hypothetical divergent Syracuse orbit b_j, discard the first
state if needed so that all b_j are odd and not divisible by three. Put
v_j=3b_j+1 and u_j=2v_j. The exact nonperiodic parent partition gives
r_(v_j)=r_(b_j)+r_(u_j); the following halving segment can add further
branches, so r_(b_(j+1))>=r_(b_j)+r_(u_j). All these densities are positive
by the already replayed external PLD theorem. Since r_(b_j) increases to
the component density lambda, the written consequences are

  sum_j r_(u_j) <= lambda-r_(b_0),
  sum_j rho_j <= (lambda-r_(b_0))/r_(b_0),
  product_(j<N)(1+rho_j) <= lambda/r_(b_0),
  rho_j = r_(u_j)/r_(b_j).

Thus a divergent component would require summable relative increases.
A bound rho(b)>=kappa/(1+log b), for all sufficiently large nonperiodic
odd b not divisible by three, would exclude divergence: Syr(b)<=2b
gives log b_j<=log b_0+j log 2, making those contributions nonsummable.
The bound is not proved. In particular divergence would force
liminf_j (1+log b_j) rho_j=0. This condition does not address cycles,
where the nonperiodic parent partition fails.

The finite-path packing bound supplies an obstruction to a tempting
weaker route. With sigma=H_2(log_3 2)<19/20 and s>sigma,

  sum_(j: b_j>=R) b_j^(-s)
    <= 256 R^(sigma-s)/(1-2^(sigma-s))  (integer R>=1).

This is a dyadic sum of the existing bound for distinct orbit values,
valid on any hypothetical divergent orbit. In particular sum_j 1/u_j is
finite. Even granting a target-uniform absolute lower bound r_a>=c/a
would therefore give only summable lower contributions at unused branches.
A scalar sequence d_(j+1)=d_j+c/u_j stays bounded on a sufficiently late
tail, illustrating that these inequalities alone do not contradict one
another. That sequence is not an actual Collatz density construction.
The same summability issue affects relative polynomial bounds with an
exponent s>sigma. A nonsummable cumulative relative estimate is needed.

A current primary-source search found and inspected Renato Augusto
Tavares, arXiv:2608.27617v1 (27 August 2026),
`https://arxiv.org/html/2608.27617`, on Wirsching's predecessor-density
program. It describes the c/a lower bound as the program's target and
leaves its condition (star 3), approached by Conjecture 2, open. Its new
theorems were not adopted as inputs or replayed here. Even the proposed
stronger lower bound would not close the above summation argument.
The existing written joint-mixing adaptation was also reread; no new
gap or new verification claim resulted, and those sources were unchanged.

New `verify_density_branch_leakage.py` builds the complete ordinary
forward graph of sources 1..524288, then aggregates distinct-source
weights through its acyclic part. The only remaining cycle is {1,2,4}.
The graph contains 1137753 vertices, maximum value 24648077896. A separate
direct replay for all starts 1..4096 took 311850 ordinary steps and
matched all 1137753 graph target counts, including zeros. The exact
parent partition was checked for all 1137750 noncycle vertices at
cutoffs 4096,8192,65536,524288: 4551000 checks in total.

The fixed example b=3077, v=9232, u=18464 has counts at X=524288:
206048 used-branch sources, 39 unused-branch sources, and 206088 sources
reaching v (including v itself). The exact finite ratio is 39/206048,
below 1/1000. At X=65536 the two branch counts are 25511 and 6; at
X=8192 they are 3263 and 0. The example converges. These observations
show finite branch imbalance, not an asymptotic upper bound on r_u/r_b,
nor a disproof of every possible logarithmic balance constant.

Verifier session 80826 finished successfully; the final record is
`results/density-branch-leakage/verification.json`, dated
2026-10-12T16:18:31.609227+00:00, with 11 dependency hashes. It revalidated
the preceding flow, uniform approximation, and finite-path packing
records (14,11,12 hashes respectively). No new Lean theorem or Lean
compilation is claimed. The old nonperiodic partition supplies the
kernel input; density limits, the logarithmic criterion, and the
summability argument remain written deductions. There is no live
process to resume. README and ATTEMPT now link this audit.

NEXT: an absolute predecessor-density improvement alone is not the
missing step. Investigate arithmetic or conditional information that
forces a nonsummable total of relative unused-branch masses, or a
different direct route to r_1=1. Do not replace actual natural-density
ratios by the recorded finite ratios without error bounds. Divergent
orbits and nontrivial positive cycles remain unexcluded. No staging,
commits, or Git writes were performed.

## 2026-10-12: an explicit density countermodel with ordinary even halving

The full Collatz proof/disproof goal remains active and unresolved. The
previous branch-density turn was progress, and this turn tests which
properties can force its missing relative inequality. No actual Collatz
counterexample, complete proof, or external blocker was found. There is
no live process to resume; verifier session 92289 finished successfully.

New `docs/DENSITY-COUNTERMODEL.md` gives an explicitly DIFFERENT map F.
Its even branch is n/2, and F(1)=4, F(4)=2, F(2)=1. Its odd branch is
changed; for example F(3)=14, whereas ordinary Collatz C(3)=10. Keep
this distinction prominent. This is a counterexample only to a proposed
deduction from general density/passage/packing properties.

Odd states are g_m=4m-3 and d_m=4m-1. For non-power m, their odd index
map removes the highest binary one, m -> m-2^floor(log_2 m). At powers,
the g-index halves toward one, whereas the d-index doubles forever.
Ordinary odd steps insert powers of two so that every target still has
at most one odd parent in addition to its even parent. The exact clocks
and special g-index-one handling are in the source and note.

Every start whose odd part is 1 mod 4 reaches the known cycle; every
start whose odd part is 3 mod 4 escapes. Both sets have density 1/2.
The escaping spine b_k=4*2^k-1 obeys F(b_k)=2*b_(k+1) and F^2(b_k)=b_(k+1).
The minimum law is p_1=1/2 and p_(b_k)=2^(-k-2), with no other atoms.

The written predecessor densities are explicit. For odd targets:

  r_(g_(2^k)) = 2^(-k-1),
  r_(d_(2^k)) = 1/2 - 2^(-k-2),
  r_(4m-c) = 2^(-k-2) for 2^k < m < 2^(k+1), c in {1,3}.

For a=2^v q with q odd and q's index in binary level k:

  r_(2q)=r_q; r_4=1/2;
  r_(2^v)=2^(1-v) for v>=3;
  r_(2^v q)=2^(-k-v) for v>=2 and q!=1.

These come from single residue classes or their complements among odd
source indices, with at most one excluded source. The even-target formulas
use a residue characterization of all possible incoming odd parents,
not an assumed exchange of an infinite union with a density limit.
Conditioning on initial valuations gives the same natural densities.
In particular every target has r_a>=1/(2a), and the target-uniform
finite-count error is <=8*(1+floor(log_2 X))/X.

First odd passage below H>=7 is explicitly periodic among odd sources
above H. For type c, use h=floor((H+c)/4), q=2^floor(log_2 h), Q=2q,
and z=m mod Q. A nonzero residue lands at z if z<=h, else z-q; zero
lands at q in the g component and never enters in the d component.
Convert indices back with 4z-c. A period P<=4H gives a limiting law
with maximum atom <=8/H, including infinity, and TV error <=4H/Y for
uniform odd sources in integer intervals [Y,2Y), Y>H. Full positive
sources have the same limit because even halving changes no passage mark.
This is stronger stabilisation than the earlier written Collatz input,
yet escape has density 1/2 in this comparison map.

Every orbit has at most ten distinct values per dyadic band: the odd
levels strictly descend before the terminal cycle or escaping spine,
each ordinary descent spike is <4 times its odd start, and a halving
block contributes at most one even value per band. The explicit spine
adds at most two values per band. Thus an arbitrary length-L integer
interval contains <=10*(log_2 L+2) distinct orbit values. Also r_a<=8/a
outside the escaping odd spine and its doubled targets; only finitely
many of those can reach a fixed target. This proves decay inside each
fixed predecessor basin while r_(b_k) increases to 1/2 along escape.

At merge 2*b_(k+1), the unused even parent is u_k=4*b_(k+1). Its density
is 2^(-k-3), and r_(u_k)/r_(b_k)=1/(b_k-1). Hence even the global lower
bound r_a>=1/(2a) coexists with summable relative branch contributions
and failure of any positive logarithmic relative lower bound along this
spine. This map does not preserve the actual Collatz odd-parent congruence
or r_a=0 at multiples of three, so it is not a countermodel to all of the
project's arithmetic statements.

New `lean/DensityCountermodel.lean` has fourteen kernel theorems: even
halving, the three known cycle edges, a positive spine bound, its one-
and two-step identities, iteration addition and both parity formulas,
nonarrival at one, a power lower bound, unboundedness, and the explicit
disagreement with C at 3. All report only standard axioms (or none).
No native evaluation, sorry, warnings, or extra axioms remain. The
density, passage, orbit classification, parent classification, and packing
arguments are written, not claimed as additional kernel proofs.

New `verify_density_countermodel.py` compiled the module afresh using
Lean4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Only CollatzContradiction was reused after checking the cached compiler
and source/object/log hashes. Default reproduction builds both modules
sequentially. The finite replay passed:

- 512 inverse-parent targets and 393984 forward source checks;
- 8192 classified sources and 8437760 exact target-membership comparisons;
- 8192 rational density-formula targets, with parent flow checked at
  the 8189 noncycle targets;
- 129 explicit spine parameters;
- 504 first-passage residue classes and 1152 interval spot checks;
- the recorded rational finite-density and total-variation bounds.

The direct traces terminate at the known cycle or a symbolic escaping
tail proved by the new Lean module. No timeout is treated as escape or
nonentry. Records and two Lean logs are under `results/density-countermodel/`.
The final record passed at 2026-10-12T16:53:27.940017+00:00 and has nine
dependency hashes. A notation-only accidental comma in the earlier
branch note's subscript was removed; that record and the new record
track the corresponding hash updates with explicit provenance. No
mathematical statement or executable check changed in that correction.

NEXT: focus on the actual 3n+1 odd-parent arithmetic, including the
zero-density multiples-of-three property and unit preservation after
odd steps, rather than deriving the relative inequality from the general
properties refuted here. The comparison-map formulas cannot be imported
as formulas for actual Collatz densities. Both divergent ordinary Collatz
orbits and nontrivial cycles remain unexcluded. No staging, commits, or
Git writes were performed.

## 2026-10-12: actual inverse congruences and the finite-clock gap

The follow-up examined the actual odd-parent restrictions and the sibling
map b -> 4b+1. No relative density lower bound was obtained. Smaller-source
coalescence and bidirectional ranks were checked against the existing
sections 9–14 and 20–24 of APERIODIC-ATTEMPT; do not restart the excluded
fixed-horizon or finite-affine searches. No new external theorem was
adopted from this turn's literature searches.

New files:

- `docs/DENSITY-TIME-TRUNCATION.md`
- `lean/DensityTimeTruncation.lean`
- `verify_density_time_truncation.py`
- `results/density-time-truncation/{verification,replay}.json` and two Lean logs.

For ordinary C, the exact two-step parents of a are 4a, and at most one
additional source: (2a-1)/3 if a%3=2, or 2*((a-1)/3) if a%6=4.
These optional cases are mutually exclusive. The recursive inverse-list
length f_k(a), at time 2k, is periodic modulo 2*3^k. Under a shift by
2*3^k*q, its primary child shifts by 2*3^(k-1)*(12q), and its optional
child by 2*3^(k-1)*(2q). This supports the kernel induction.

Kernel evaluation of all 1458 residues proves f_6(a)<=38 for every a.
The target 364 attains 38 with a separately checked duplicate-free list.
Composition gives, for every k and target a,
  # {n : C^(2k)(n)=a} <= 2^(k mod 6) * 38^(k/6).
The exact formal cardinality statement bounds every finite distinct
source list; the inverse enumeration supplies a finite cover. Seventeen
kernel theorems passed with only standard axioms. The finite certificates
use `decide`, not `native_decide`. No added axiom or admitted proof.

Written clock corollary: at j=12q+s, 0<=s<12, the exact-time fibre has
at most 2^ceil(s/2)*38^q sources. Summing over j<=T gives fewer than
195*38^(T/12) sources reaching one target by T, uniformly in the target.
A fraction p>0 among starts through X therefore requires
  T >= (12/log 38)*log(p*X/195),
with coefficient approximately 3.29889093291 for the natural logarithm.
This is a necessary lower bound, not a sufficient time to converge or
reach a growing set. Improving the finite block maximum alone would only
improve this lower bound; it would not solve the missing termination step.

The new written density result uses the previously established written
uniform target approximation delta_X=sup_a|R_X(a)-r_a| -> 0, the written
component law, and external PLD positivity. For epsilon>0 choose delta_X
<epsilon. Then every target with r_a>=epsilon lies on one of the finitely
many complete forward orbits of starts 1..X. Outside finitely many prefix
values these form finitely many divergent tails; cyclic parts are finite.
On each divergent tail r_a tends to its component mass lambda_C. Hence
the positive accumulation values of r_a as a->infinity are exactly the
divergent component masses. In particular,
  lim_A sup_(a>A) r_a = lambda_div,
where lambda_div is the largest divergent component density, or zero
if none exist. Positivity and summability of all component masses make
a nonzero supremum a maximum. Global r_a -> 0 would exclude divergence
but allow other cycles. It has not been proved.

Let R_(X,T) count sources hitting a by time T, and
Delta_X(T)=sup_a(R_X(a)-R_(X,T)(a)). At fixed X, this defect is eventually
exactly d_X, the largest sampled fraction in one divergent component.
The lower bound holds for EVERY finite T: a late common target beyond
all sampled T-prefixes receives every source from that component.
For the upper bound, eventually the finite orbit sets of all sampled
cyclic sources have been covered. A missed target then belongs to just
one divergent component. The threshold is not supplied as a usable bound.

Thus the two iterated limits are
  lim_X lim_T Delta_X(T) = lambda_div,
  lim_T lim_X Delta_X(T) = lambda_* = max_C lambda_C.
For fixed T, the finite-fibre bound makes sup_a R_(X,T)(a) -> 0,
which proves the second equality. If full Collatz were true, the two
limits would be 0 and 1. A clock below (1-eta)*(12/log38)*log X leaves
defect tending to lambda_*. Existence of ANY clock with Delta_X(T(X))->0
is equivalent to no divergent positive orbit under the density inputs
and PLD. This is not a construction of that clock or a proof of its
existence. It does not exclude nontrivial cycles.

The verifier passed at 2026-10-12T17:26:43.837589+00:00, with thirteen
artifact/dependency hashes. It validated eleven hashes from the uniform
predecessor record and twelve from the written density record. Only the
CollatzContradiction dependency was reused after matching compiler and
source/object/log hashes; the new module was compiled afresh in 7.51s.
The compiler is the pinned Lean 4.33.1, commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The replay passed:

- 2184 residue fibres by ordinary one-step inversion, 28632 source entries;
- 546 residue lifts, including quotients above 2^65;
- 455 complete forward fibres at roots 0..64, times 0,2,...,12;
- 349511 forward source enumerations, with 3961386 ordinary steps;
- 95 all-depth composition checks through 36 ordinary steps;
- 4096 complete known-cycle paths, with 311850 distinct path entries
  counted separately per source;
- 93224 target comparisons across 24 finite-clock populations.

The sample cutoffs are 256,1024,4096 and their complete orbit-cover
times are 127,178,237. Their eventual defect is zero; no divergent sample
is asserted. The density limits, the spectrum, and the interchange-of-
limits analysis remain WRITTEN, not Lean theorems. The external PLD
source was not rebuilt. No current verifier or Lean process is live.

NEXT: the remaining task needs an upper estimate on the mass persisting
beyond a finite clock, or a relative unused-branch estimate, or a new
arithmetic argument. The target-uniform density limit alone supplies
neither; interpreting its finite source sample as finite-time support
would already assume away divergence. Nontrivial cycles remain a second
unresolved case. The full goal stays active. No Git writes were made.

## 2026-10-12: a typical logarithmic clock for the actual global minimum

The follow-up retained passage times while telescoping the existing
WRITTEN natural-density passage laws. It gives a new written consequence
conditional on the same unformalized Proposition 4.1, not an independent
validation of that proposition and not a proof of Collatz. No novelty is
claimed. New files are:

- `docs/CLOCKED-MINIMUM.md`
- `lean/ClockedMinimum.lean`
- `verify_clocked_minimum.py`
- `results/clocked-minimum/{verification,replay}.json` and two Lean logs.

For each positive n, M(n)=min_t C^t(n) exists and is attained at some
finite time tau_M(n), even if n diverges afterward. Every finite population
therefore has a finite common minimum-attainment clock T_B. Its existence
uses well-ordering, not convergence; no computable bound is supplied.
First ODD passage is a strict record low in the ordinary path, so entry
at time i with landing b gives M(n)=M(b), tau_M(n)=i+tau_M(b). Do not
claim that every previous ordinary state exceeds the floor: at source
85 and floor 31, odd landing 1 occurs at time 9, but even 16 is already below
the floor at time 5. Those earlier values still exceed the landing.

The first version of the argument used n0=floor(log x/(10 log2)), the
existing entry bound by n0 Syracuse steps, and the upper valuation tail
S_n0 <=(201/100)n0 outside a power-small event. Its Chernoff certificate
is the exact inequality
  101^100 * 201^201 < 100^100 * 202^201.
With r=202/201, the tail is at most q^(n0/100), where q is the ratio of
the two sides. Ordinary passage time is at most
L(x)=301 log x/(1000 log2). A test on the landing's remaining minimum
time uses g(infinity)=0, with source nonentry already charged to the
exceptional event. Nonentry is NOT inferred to imply a late minimum.

For alpha=1001/1000, descend Y_i=Y^(alpha^-i), shared floors
x_i=Y^(alpha^(-i-2)), until Y_J in [B,B^alpha). Clock sums give
E(Y,K log Y+T_B) <= C (log B)^(-c), where
  K=301000/(1001 log2)=433.817389917660... <435.
The rational checks use log2>53056/76545>693/1000. This proves the
coarse 435 log n upper clock in natural density. The later sharper
argument in Section 6 retains the clock spent by BOTH sources:

Put d=log(4/3), kappa=3/d=10.428178490346623.... For each fixed eta>0,
the ordinary first odd passage time from U_y to floor x is within
eta log x of kappa log(y/x), except with probability O_eta(x^-c_eta),
uniformly for y in [x^alpha,x^(alpha^2)]. Tao's Proposition 1.9 and
Lemma 2.2 were rechecked at https://arxiv.org/html/1909.03562v7.
Uniform residues mod 2^(3n0) give the required valuation law; a union
of Chernoff bounds gives |S_j-2j|<=h log x for every j<=n0 outside
a power-small event. Until first Syracuse entry k, exact logarithms give
  log N_j = log n - d*j - (S_j-2j)*log2 + e_j,
  0<=e_j<=j/(3x),
because all previous ODD states exceed x. Compare j=k and k-1 to
bound k, then use ordinary time k+S_k. Choose h in terms of eta.
No stochastic assertion after this first passage is needed.

Couple landing marks using their TV distance, then lift to full source
marginals by conditional distributions given each mark. When marks
match and both clocks are good,
  tau_M(n)-tau_M(m)=I_x(n)-I_x(m),
so centered times tau_M(U_y)-kappa log y and tau_M(U_z)-kappa log z
differ by at most 2 eta log x. No independence or new joint clock/landing
mixing claim is used. For D_y(w)=P(|tau_M(U_y)-kappa log y|>w), this gives
  D_y(w+2 eta log x)<=D_z(w)+C_eta(log x)^(-c).
At the final scale the centered times are bounded by the finite constant
W_B=T_B+kappa*alpha*log B. Summing clocks gives
  D_Y(W_B+2 eta log Y/(alpha*(alpha-1)))<=C_eta(log B)^(-c).
Fix eta sufficiently small for a requested epsilon, then let Y->infinity
first and B->infinity second. Odd dyadic decomposition and the initial
even-halving identity prove the written conclusion
  #{2<=n<=X: |tau_M(n)/log n-kappa|>epsilon}=o(X).
The initial even valuation a contributes only the fixed centered shift
a*(1-kappa log2); truncate large a before taking the density limit.

For a fixed positive target a, first hitting time tau_a on its actual
predecessors differs from tau_M by bounded constants depending on a:
  tau_M(n)-tau_M(a) <= tau_a(n) <= tau_M(n)+V_a.
Here V_a is the largest first hitting time of a from the finitely many
m<=a that actually reach it. If a is visited before the minimum the upper
bound is immediate; otherwise begin at that minimum. Thus a fixed target's
density captured by c log n, or the population clock c log X, tends to
zero for 0<=c<kappa and to r_a for c>kappa. Finite target profiles follow.
The case c=kappa and an effective convergence rate are NOT determined.

For Delta_X(T)=sup_a(R_X(a)-R_(X,T)(a)), the written conclusion is now
  Delta_X(floor(c log X)) -> lambda_*   if 0<=c<kappa,
  Delta_X(floor(c log X)) -> lambda_div if c>kappa.
Above kappa, choose an intermediate minimum clock and cover the finitely
many cyclic tails from minima<=B. Divergent targets receive at most the
largest sampled divergent-component fraction d_X, and a late common
target always gives the lower bound d_X. Below kappa, each FIXED target's
clocked proportion tends to zero; choose fixed targets with r_a arbitrarily
close to lambda_*, and use sup_a R_X(a)->lambda_* for the upper bound.
This avoids claiming a uniform vanishing bound on clocked proportions.

Since log(4/3)>2/7, kappa<10.5<11. Hence the computable finite-clock
proportion of starts through X reaching 1 by floor(11 log X) tends to p_1.
External PLD makes full Collatz equivalent to this specific limit being 1.
It remains unknown: a typical minimum clock does not force the minimum
to be 1, and the optimal uniform defect may still be lambda_div>0.

The Lean module has 22 kernel theorems, including minimum existence,
finite-population clocks, strict record entry, exact first-minimum suffix
transport, uniqueness, and the equality s+j=t+i for two sources meeting
at record times i,j with first minimum times s,t. It also proves finite
minimum-time equivalence with hitting 1 for an ALREADY CONVERGENT start.
The analytic concentration, real logarithms, infinite sums, and all density
limits remain WRITTEN. Only standard axioms or none are reported; no
native evaluation, sorry, warnings, or extra axioms were introduced.

Final verification passed at 2026-10-12T18:11:02.855342+00:00. The new
module compiled afresh in 1.541s with pinned Lean 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Only CollatzContradiction was
reused after validating compiler/source/object/log hashes. The manifest
has 13 artifact/dependency hashes, all revalidated, and validates 13 prior
time-truncation hashes and 12 prior written-density hashes. Finite replay:

- 8192 complete known-cycle trajectories, with 684579 distinct path entries
  counted separately per source;
- 57344 first-record/minimum-time checks and 57344 coupled clock checks;
- 436408 target-before-or-after comparisons;
- 480 exact one-sided and 640 exact centered probability inequalities;
- 129 rational geometric clock sums and 771 ordinary budget comparisons;
- 8192 nonentry marks at the empty floor 0, not inferred from timeouts.

The exact finite maximum minimum times at cutoffs 64, 256, 1024, 4096, 8192
are 112, 127, 178, 237, 261; all those sources reach the known cycle. These
finite data do not certify an asymptotic error, rate, or divergent orbit.
The external PLD source was not rebuilt. The final verifier exited 0;
there is no live build to resume. README and ATTEMPT now link the result.

NEXT: the finite clock is now concrete, but its limiting convergence
fraction p_1 remains unidentified. Further work must constrain component
mass or use new 3n+1 arithmetic; merely improving the logarithmic time
coefficient, or treating attainment of a minimum as convergence to 1,
cannot settle the goal. Nontrivial cycles remain a separate obstruction
when studying divergence alone. The full goal stays active. No staging,
commits, or Git writes were performed.

## 2026-10-12: reflected coalescence and the actual source interval

The preceding clock turn is classified as progress: it supplied a
conditional written typical minimum clock and 22 exact kernel lemmas,
while leaving the convergence density p_1 unknown. This turn tested
whether complete-period adjacent coalescence could constrain that mass.
It found an exact limitation of the proposed statistic, not the missing
density estimate. The full Collatz goal remains active and unresolved.

New artifacts:

- docs/PREFIX-COALESCENCE-AUDIT.md
- lean/ReflectedCoalescence.lean
- verify_prefix_coalescence.py
- results/prefix-coalescence/verification.json and replay.json
- results/prefix-coalescence/CollatzAffine.log and ReflectedCoalescence.log

Let U_+ be the shortcut map and U_- its odd-offset-minus counterpart;
both halve even inputs and fix zero. Let w count odd inputs in k steps.
The kernel induction proves, whenever n+m=2^k*q,
  U_-^k(n)+U_+^k(m)=3^(w_-(k,n))*q,
  w_-(k,n)=w_+(k,m).
The current states have equal parity until the remaining factor of two
is exhausted, and the odd +/-1 offsets cancel in their sum. Specializing
to n=r, m=2^k-r gives reflection of endpoints and odd counts on the full
residue interval. The bijection r -> 2^k-1-r therefore identifies the
adjacent weighted coalescence masks of the two maps at EVERY depth.
Both endpoint agreement and equal odd counts are required for the
all-progression identity supplied by CollatzAffine.affine.

The kernel also proves that U_- traps 5 in the cycle 5,7,10 and never
reaches 1, whereas U_+^4(5)=1. Identical whole-period coalescence counts
alone do not select the basin containing one. This does not rule out
all coalescence methods and does not transfer external plus-map PLD to
the minus map. The counts through k=20 match OEIS A398792, which already
records the sign symmetry; no novelty is claimed. Primary comparison:
https://oeis.org/A398792. The first twenty counts are
  0,0,1,3,8,18,39,82,170,351,721,1476,3012,6130,12450,25241,
  51105,103358,208840,421643.

For F_X(k)=X^-1 #{1<=n<=X: U_+^k(n) in {1,2}}, every shortcut step
uses at most two ordinary steps. The earlier ordinary finite-hit bound
<195*38^(T/12) per target therefore implies the WRITTEN unconditional
bound
  F_(2^(6q))(6q) <= 390*(19/32)^q -> 0.
The same argument extends to every k=6q+s, 0<=s<6, with an absolute
constant factor. This counting consequence of a previous kernel bound
is not a new Lean theorem about real limits.

In contrast, the preceding WRITTEN density and clock arguments give
  F_X(ceil(11 log X)) -> p_1 > 0.
Sandwich ordinary first hits of 1 by floor(11 log X) below this shortcut
cycle-entry fraction, and eventual hits of 1 above it; positivity uses
external PLD. The parity period at this clock is between
X^(11 log2) and 2*X^(11 log2), so the actual source interval occupies
Theta(X^(1-11 log2)), with exponent approximately -6.62462. Averaging over
that whole period does not estimate the much shorter initial interval.
The required estimate remains
  #{n<=X: U_+^ceil(11 log X)(n)>2}=o(X).
Together with existing inputs it would settle Collatz, but this turn
does not prove it. No existence of a divergent orbit is inferred.

Fresh verification passed at 2026-10-12T18:45:01.853783+00:00 with
pinned Lean 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. CollatzAffine compiled afresh
in 1.840s and ReflectedCoalescence in 0.439s. All seven new theorem
reports use standard axioms or none, with no native evaluation, sorry,
warnings, or extra axioms. The final record contains 12 artifact hashes,
all independently revalidated, and validates 13 hashes from each of the
clocked-minimum and time-truncation records. The verifier exited 0;
there is no live build or verification job to resume.

Independent exact finite replay checked:

- 2097170 reflected endpoint/odd-count identities;
- 2097150 reflected adjacent mask comparisons, through depth 20;
- ordinary first-one times for starts through 65536, with 142216 stored
  time rows checked by the exact step and strict decrement;
- shortcut first-{1,2} times for those starts, with 104146 such rows;
- independent direct trajectories for 4096 starts in both maps,
  totaling 307751 ordinary and 201676 shortcut steps;
- clocks at thirteen populations X=2^j, j=4..16, decided using exact
  rational upper/lower bounds on log 2 rather than floating point.

At X=65536, the ordinary floor clock is 121 and captures 41607 sources;
the shortcut ceiling clock is 122 and captures 62444. The largest entry
times in that finite interval are respectively 339 and 213. These are
finite known-cycle data, not certified asymptotic errors or rates.

The external PLD explicit coefficient construction was read locally:
b=2^80, choose a large target-dependent seed r>=16^b, m=132*r*C+1,
eta=9*(2/3)/(16*3^m), and c_a=eta/(32*r). It supplies no established
relative sibling-density estimate. No external source was rebuilt.
The public natural-density page advertises a 599-file Lean package at
https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/.
That package was NOT downloaded, replayed, or adopted. Our passage
premise and analytic consequences remain explicitly WRITTEN.

NEXT: retain the initial-interval location and actual 3n+1 arithmetic
when seeking control of p_1 or component masses. Do not replace the
needed initial-interval estimate by a full parity-period average, or
infer a density zero-one law from 2-adic Haar ergodicity. Neither this
audit nor the known coalescence sequence establishes density one.
README and ATTEMPT link the audit and its reproduction command. No
staging, commits, or Git writes were performed.

## 2026-10-12: sparse odd-output swaps retain the density inputs

The preceding coalescence turn is classified as progress: seven kernel
lemmas and exact finite data ruled out a specific inference from full
parity periods to the needed source interval. This turn tried to derive
the missing relative branch bound using actual inverse congruences.
The new evidence is a stronger comparison map: the residue restrictions,
unit-target positivity, zero density at multiples of three, and the
existing passage inputs still do not force convergence. The exact odd
parent formula at EVERY target remains an essential available distinction.
The full goal is active, with neither a proof nor a counterexample for C.

New artifacts:

- docs/SPARSE-COLLATZ-PERTURBATION.md
- lean/SparseCollatzPerturbation.lean
- verify_sparse_collatz_perturbation.py
- results/sparse-collatz-perturbation/verification.json and replay.json
- results/sparse-collatz-perturbation/CollatzContradiction.log and
  SparseCollatzPerturbation.log

Define A_j=(4^(3j+8)-1)/3, so A_0=21845 and A_(j+1)=64*A_j+21.
Let B_j=(2*A_(j+1)-1)/3; B_0=932067. We have A_j=5 mod12,
B_j=3 mod4, and A_j<B_j<A_(j+1). For t>=0, let pi_t exchange
A_j and B_j for j>=t and fix everything else. The altered map is
F_t(n)=C(pi_t(n)). Its changed input set has at most
2*(1+floor(log_64 X)) members through X. It agrees with C below A_t.
The Lean definition uses classical choice of a unique index; a finite
geometric search computes it, separately checked in Python.

The ordinary formulas are F_t(A_j)=2*A_(j+1), F_t(B_j)=4^(3j+8).
Even halving and 1,4,2 remain unchanged. The kernel proves
  F_t^(2k)(A_t)=A_(t+k),
  F_t^(2k+1)(A_t)=2*A_(t+k+1),
and never-one for this path or any source that reaches A_t. The displayed
values tend to infinity. By contrast C(A_t)=4^(3t+8), so A_t itself
is an explicitly convergent actual-Collatz start. This is NOT a positive
counterexample to C. The F_0 replay preserves every checked trajectory
from 1..64, whose largest ordinary state is 9232<A_0. Any prescribed
finite collection of trajectories is preserved by choosing a larger t.

The exact inverse formula, also kernel checked, is
  F_t(n)=a iff n=2a OR (a=4 mod6 AND n=pi_t((a-1)/3)).
Hence the allowed ordinary odd images, their uniqueness, and the
two-parent maximum remain exactly as for C. The shortcut odd parent
is pi_t((2a-1)/3), allowed precisely when a=2 mod3. Nevertheless its
VALUE differs at swapped images. For 3|a the kernel proves
  F_t^k(n)=a iff n=2^k*a.
The predecessor density there is zero by written dyadic counting.

Unit-target PLD is inherited by an exact inclusion, without the written
natural-density premise. Under the ORIGINAL C, the set of all powers
of two and all A_j, B_j, 2*A_j is forward invariant. Every c>1 with
c=1 mod12 lies outside it. Thus original paths reaching c avoid every
modified input before that hit and have the SAME hitting time under F_t.
For any positive unit a, choose e in 6..11 with 2^e*a=4 mod9 and
c=(2^e*a-1)/3. Then c>1, c=1 mod12, and F_t^(e+1)(c)=a by one
unchanged odd step and e halvings. The kernel proves
  P_c^C subset P_a^(F_t).
External PLD at this original unit c proves positive lower density at
every modified-map unit a. At a=1 it gives positive lower density of
convergence; at a=A_t it gives positive lower density of escape. No
exact fraction is asserted. Existence of modified-map natural densities
uses the additional written passage theory, not PLD alone.

WRITTEN stability of the large-floor passage input: sample odd n from
[y,2y), with x^alpha<=y<=x^(alpha^2), alpha=1.001. On the old-map
good event, first odd passage below x takes at most T=4*n0 ordinary
steps, n0=floor(log x/(10 log2)); its failure probability is O(x^-c0).
Until the first modified input the two paths coincide, and a modified
odd value <=x is already a landing, before its changed outgoing step.
Any discrepancy therefore hits a modified input above x by old time T.
All old states lie below B=2*y*4^T, with log B=O(log x). Only O(log x)
modified inputs lie there. At most 2^(T+1)-1 positive sources hit any
one target by T, and 2^T<=x^(2/5). Thus the coupling error is
  O(x^-c0)+O((log x)*x^(2/5-alpha))
  = O(x^-c0)+O(x^(-3/5)).
This transfers nonentry and uniform TV stabilization, with constants
independent of t. The clocks coincide on the coupled good event too.
It compares GROWING floors and nearby source scales, not fixed-small-
floor limiting laws or eventual basin probabilities. The asymptotic
claim remains WRITTEN and conditional on the existing C passage input.

For each FIXED shortcut depth k, only O_k(log X) sources through X
can encounter a modified input, using the same inverse-fibre union
bound and the old upper envelope 2^k X. Thus all fixed-length shortcut
parity words retain density 2^-k. This is not infinite-path randomness.
Orbit packing with the old sigma<1 also persists in writing: an F_t
path is a C prefix followed by either the explicit geometric escape or
halving into the known cycle. The additional distinct values contribute
O(1+log L) in any length-L interval.

With target densities r'_a supplied by the transferred passage theory,
the escaping odd spine satisfies the exact nonperiodic partition
  r'_(A_(j+1))=r'_(A_j)+r'_(4*A_(j+1)).
The unused/used ratios are summable, while log A_j=O(j+1). Consequently
a uniform lower ratio kappa/log A_j with kappa>0 fails in this system.
Such a relative bound cannot follow from the shared density, passage,
packing, and inverse-congruence properties alone. Every odd step on
the explicit escaping tail uses a modified input: sparsity among source
integers gives no control of concentration along an individual orbit.

Final verification passed at 2026-10-12T19:23:30.975017+00:00. The
new module contains 44 theorem declarations, with 20 main theorem roots
explicitly audited. Fresh sequential builds used Lean 4.33.1, compiler
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6:
CollatzContradiction 0.486s, SparseCollatzPerturbation 0.886s.
Only propext, Classical.choice, Quot.sound (or subsets) occur. No native
evaluation, sorry, warning, or new axiom is present. The final manifest
has 12 artifact/dependency hashes. The verifier also revalidated all
389 source/object/log triples from the COMPLETED external PLD replay
without rebuilding it, and the preceding audit's 12 artifact hashes.
All verifier processes are terminal with exit 0; nothing is live to resume.
The record's later written_scope_review adds the explicit odd-step
growth-bound limitation and refreshes only the note's hash; compiled
and finite-check artifacts are unchanged and were not rerun for that edit.

Exact finite scope:

- 384 large-index swap cases, 3072 support cutoffs through 1024 bits,
  and 768 explicit escaping-path states;
- 1048592 forward sources, compared against inverse formulas at 65536
  ordinary targets and 32768 shortcut targets;
- 16404 safe-ancestor paths, 18196 safe-target occurrences, and 252473
  unchanged safe-prefix states;
- classification of starts through 262144, using 568838 state rows
  checked by strict time decrease to either one or a proved spine;
- independent direct traces for 4096 sources, totaling 307751 steps;
- 786432 source-step comparisons for shortcut prefix coupling and
  exact finite histogram/union-bound inequalities.

At cutoffs 64,1024,16384,65536,262144 the classified escaping counts
are 0,0,1,26,123, respectively. These are finite altered-map data, not
estimates of its eventual density and not exceptional actual-Collatz
starts. No timeout is treated as an infinite orbit.

The public natural-density page and the 2026 Wirsching-program preprint
were read as scope checks; neither supplied a new adopted theorem.
The 599-file external natural-density package is still NOT downloaded
or replayed, and our analytic passage premise remains written.

NEXT: an actual-Collatz exclusion must use the exact odd-parent values
or an equally strong property that this sparse perturbation violates.
Do not infer the relative logarithmic branch lower bound from the shared
properties, finite parity statistics, or positivity alone. The original
map's upper odd-step growth bound is also violated at the upward swaps;
this construction does not test an argument that uses that bound in an
essential way. No p_1=1 estimate was obtained. README and ATTEMPT link
the result. No staging, commits, or Git writes were performed.

## 2026-10-12: weighted loss accounting for the actual Collatz formula

The preceding turn made progress: the sparse-perturbation record's twelve
hashes were revalidated before continuing. Its comparison-map result is
not an actual counterexample. This turn returned to C(n)=3n+1 for odd n
and derived an exact finite accounting identity, then a conditional
weighted escape diagnostic. The full goal remains ACTIVE and unresolved.

New artifacts:

- docs/WEIGHTED-DISSIPATION.md
- lean/WeightedDissipation.lean
- verify_weighted_dissipation.py
- results/weighted-dissipation/verification.json and replay.json
- results/weighted-dissipation/CollatzContradiction.log and
  WeightedDissipation.log

Write x_j=C^j(n), W_0=1, and multiply W by 3*x_j/(3*x_j+1) at each
odd input, leaving it unchanged at even inputs. The exact loss then is
ell_j=W_j/(3*x_j+1) at odd inputs, zero otherwise. For EVERY finite
prefix, including repeated cycle traversals,
  W_T + sum_(j<T) ell_j = 1,
  W_T = n*3^(odd inputs)/(2^(even inputs)*C^T(n)).
The Lean module defines integer numerator A, denominator B, and a
common-denominator loss L, proves A+L=B, positive denominators/numerators,
concatenation, and the affine identity with recursively defined slope
products. Reading those products as powers of three/two is written.
Positive returns necessarily include an odd input, have A<B, and their
weights repeat geometrically. The known ordinary cycle has A=3,B=4.
There are nineteen theorem declarations and eighteen audited main roots.

WRITTEN, using the existing finite-path packing estimate: W_infinity
exists by monotonicity. It is zero on every eventually periodic orbit
and satisfies exp(-8192/3)<=W_infinity<=1 on every divergent orbit.
The latter uses the reciprocal sum over DISTINCT odd orbit values.
Do not apply that packing estimate to infinitely repeated cycle visits.

Define mu_n on positive odd targets plus a separate infinity symbol by
putting every loss ell_j at x_j and placing W_infinity at infinity.
Finite telescoping plus monotone summation makes this a probability
measure. At any time i,
  mu_n = prefix_loss_measure + W_i(n)*mu_(C^i(n)),
so TV(mu_n,mu_(C^i(n)))<=1-W_i(n). For first ODD passage below H,
the prefix loss is <=(8192/3)*H^(-1/20), independently of its duration.
Only prior odd inputs need exceed H; intermediate even values may not.

CONDITIONAL WRITTEN on local natural passage Proposition 4.1: the
natural averages X^-1 sum_(n<=X) mu_n converge in TV at a logarithmic
rate to a countably additive probability measure mu. The nearby-scale
coupling and telescope work for probability-valued observables. A fixed
reference mu_n may have INFINITE support, but its finite heads are tight;
completeness in TV therefore still preserves mass one. Initial halving
does not change mu_n. No new external density premise is adopted.

For odd N, w_N(n) is its first-hit weight, zero when unreachable.
B_N=1 for nonperiodic N, and B_N=1/(1-beta_N) on a cycle, where beta_N
is its full-cycle weight. Exact pointwise geometric summation gives
  mu_n(N)=B_N*w_N(n)/(3N+1).
The TV limit supplies natural weighted means D_N=mean(w_N); partial
summation gives the same logarithmic means. In particular
  d + sum_(N positive odd) B_N*D_N/(3N+1) = 1,
  d = mean(W_infinity).
The series interchange uses TV, not only individual-coordinate limits.
At N=1, B_1=4 and the charge is D_1, not D_1/4. Positivity gives
D_1>0 and hence d<1. If Lambda_div is the TOTAL density of divergent
starts, exp(-8192/3)*Lambda_div <= d <= Lambda_div. External PLD means
any divergent orbit forces Lambda_div>0. Thus d=0 is equivalent to
universal eventual periodicity, but d=0 remains UNPROVED. This does
not exclude additional cycles or establish full Collatz.

CONDITIONAL WRITTEN on the prior ordinary clock theorem, with
kappa=3/log(4/3): mean W_floor(c log X) tends to 1 for c<kappa and to
d for c>kappa, for both population and individual log clocks. The
critical coefficient and an effective error remain undetermined.
Below the clock, omit early hits of finitely many small odd targets and
the minimum-law tail; a repeated prefix without a small hit would be a
cycle entirely above the floor and belongs to that tail. This cycle
exception is required before using distinct-prefix packing. Above the
clock, first reach the global minimum in time c' log n, kappa<c'<c;
W_t(m)->W_infinity(m) uniformly over the FINITE set m<=H, without
classifying those orbits. Tightness of minima then finishes the limit.

For fixed T, C^j(n)>=n/2^j gives
  1-W_T(n)<=(2^T-1)/(3n),
so lim_T lim_X mean(W_T)=1 while lim_X lim_T mean(W_T)=d<1.
This noncommutation persists even if all positive starts converge.

Verification passed at 2026-10-12T19:53:36.591815+00:00. Fresh sequential
Lean 4.33.1 builds (compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
took 0.488s for CollatzContradiction and 0.268s for the new module.
The eighteen audited roots use only standard propext, Classical.choice,
and Quot.sound, or subsets. No native computation, sorry, new axiom,
or warning occurred. Fifteen artifact/dependency hashes are recorded.
Prior records' 12 finite-path, 13 clocked-minimum, and 12 density-law
hashes were checked. The completed 389-module external PLD build was
not rerun. The later written-scope review refreshes only the new note's
hash after adding sample counts and the consequence d<1; builds and
finite replay are unchanged. All jobs are terminal with exit zero.

Independent exact rational checks:

- 2048 complete paths to the known cycle, 138104 forward prefixes;
- 1092 reverse integer recursions, 1019 concatenations;
- 4352 geometric cycle repetitions with visit multiplicity;
- 106345 full-measure cocycle coordinate comparisons;
- 5120 passage TV/product inequalities, 2196 first-hit charge coordinates,
  and 28 finite charge partitions;
- 436800 source-clock pairs at cutoffs 64,256,1024,4096,16384,65536,
  including 1920 independent direct Fraction comparisons.

At X=65536, coefficients 4,8,11,16 give ordinary clocks44,88,121,177
and mean weights approximately .92162543,.57855998,.38637200,.11060250.
The finite means have exact rational enclosures of width <=2^-48.
The clocks' floors are bounded by rational atanh-series intervals for
log 2. None of these finite intervals bounds the asymptotic error or
determines d. Sample infinite measures only use completely verified
paths into 1,4,2; no timeout was classified as escape.

External context reviewed, NOT adopted: Lucas Valbuena's public
collatz-two-coordinate-obstruction README and paper/tao-basin-densities.tex
describe uniform reciprocal predecessor bounds, stationary traces,
an occupation lower bound with divergent excess, and an inverse-path
clock. The manuscript explicitly leaves the occupation upper bound open.
The source downloaded to /tmp/collatz-tao-basin-densities.tex has SHA256
fa4e6c790002bdbb32c1679eb0b833574e110f0462f16a0e2303594137822850.
Its claimed formal bundles were not downloaded, replayed, or imported.
The local proof above uses only the already recorded written premises
and the previously replayed target-dependent PLD theorem. Do not treat
the public uniform c/N claim or its claimed audits as a new local input.

NEXT: a concrete remaining target is to prove mean W_floor(11 log X)
goes to zero for the ACTUAL map, or prove the full charge series equals
one. Both are open, and finite decay at chosen clocks is insufficient.
The conservation identity alone cannot force loss of all weight: the
packing estimate explains precisely how an escaping path could retain
a positive product. Seek an actual-map estimate on this finite mean,
not another claim that identifying the infinity atom removes it. README
and ATTEMPT link the result. No staging, commits, or Git writes occurred.

## 2026-10-12: stopped odd-count mass and the coalescence tail

The preceding goal turn made progress: all fifteen weighted-dissipation
hashes were revalidated before this follow-up. This turn tested a concrete
route to the missing mean d=0, using exact balanced adjacent coalescence
and dyadic refinement. It produced an unconditional all-depth lower
bound that prevents the simplest summable-error argument. Full Collatz
remains unresolved and the goal remains ACTIVE.

New artifacts:

- docs/COALESCENCE-TAIL.md
- lean/CoalescenceTail.lean
- verify_coalescence_tail.py
- results/coalescence-tail/verification.json and replay.json
- results/coalescence-tail/CollatzAffine.log and CoalescenceTail.log

For the ACTUAL shortcut map, Delta_H(r)=wt H r-wt H(r+1). Adding
the next source bit 2^H preserves the first H odd counts and flips
both time-H endpoint parities, since the affine slopes 3^wt are odd.
Thus the next gap either holds for both children, or is Delta_H+1
and Delta_H-1 with equal multiplicity. This remains valid at the
boundary r=2^H-1: the affine theorem permits r+1=2^H.

Define G_H=abs(Delta_H) until its first zero at time >=1, and keep
G zero thereafter. Delta_1 is always +/-1. The two children of every
depth-H node, H>=1, have G-values summing to twice the parent's value.
The kernel proves ALL-DEPTH identities
  sum_(r<2^H) G_H(r) = 2^H,
  sum_(s<2^(H-1)) G_H(2s+e) = 2^(H-1), e=0,1.
Also 0<=G_H<=H, and balanced coalescence (equal endpoint AND equal
odd count) forces G_H=0. Consequently the full-period unmerged
fraction is at least 1/H, separately for each initial parity. These
are universal integer theorems, not finite-count extrapolations.
The kernel also verifies odd-count periodicity, balanced periodicity,
and persistence of balanced coalescence with time.

Stopping is essential. For the actual pair (1,2), the signed odd-count
gaps at depths 1,2,3 are [1,0,1]. The raw absolute gap can reactivate
and does not have conserved mean. G stays zero after depth two.

WRITTEN: the coherent uniform-bit/Haar law gives a balanced fusion
time T with P(T>H)=1-p_H. The harmonic tail implies E T=infinity,
also conditioned on the first bit. This does NOT say P(T=infinity)>0,
does not use a uniform probability on all positive integers, and does
not imply any actual positive orbit escapes. It remains compatible
with p_H tending to one; no external theorem asserting that limit is
adopted here.

WRITTEN stronger bound: orient the initial gap to +1 and generate
active increments and holding bits with two independent fair-coin
stacks. Activity is determined before the next bit, and active input
orientation preserves conditional fairness. At most H-1 active steps
have occurred by depth H. Survival of a simple walk for H-1 steps
therefore ensures G_H>0. Reflection/telescoping gives
  1-p_H^(e) >= P(G_H>0|e)
             >= binom(H-1,floor((H-1)/2))/2^(H-1), e=0,1,
of order H^(-1/2). This coupling and binomial formula are NOT Lean
formalized. Python only checks their finite instances through H=20.

WRITTEN sufficient criterion for d=0: write w(n)=W_infinity(n),
f(n)=w(n)/n and h_k(x)=2^k*f(floor(2^k*x)) for 1<=x<2. The weight
cocycle gives f(n)=3^(wt H n)/2^H * f(U^H n), so balanced adjacent
starts have equal f. Since w(2n)=w(n), even dyadic children exactly
retain the parent's h-value. Odd children also do so when (2n,2n+1)
eventually balance. Let B_k be the fraction of n in [2^k,2^(k+1))
whose even pair never balances. The actual changed-cell measure is
at most B_k/2. If sum B_k is finite, Borel--Cantelli makes h_k
eventually EXACTLY constant almost everywhere. Its limit has countable
range. Existence of the prior conditional natural mean d of w gives,
by partial summation, integral_a^b h_k -> d*log(b/a). Bounded convergence
identifies that limit with d/x. For d>0 the latter cannot have countable
range almost everywhere; hence summability would force d=0.

No such summability was proved. At any finite depth H<=k+1 the dyadic
even-input interval samples whole even residue periods exactly, giving
B_k<=1-p_H^(0). Each such upper-bound VALUE is at least 1/(k+1), so
these certificates cannot be summable over k. This is NOT a lower
bound on B_k or on the actual weight-change measure. Pairs unmerged
at H can balance later, and zero infinite weights can agree without
balanced coalescence. H>k+1 returns to the proper-source-subinterval
problem in the earlier audit. Even proving d=0 would leave additional
cycle exclusion before full Collatz.

Verification passed at 2026-10-12T20:35:20.537311+00:00. Fresh sequential
Lean 4.33.1 builds used compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6, taking 0.382s for the affine
import and 0.516s for the new module. Twenty-three main roots were
audited; their dependencies are propext/Quot.sound or subsets, with
orbit_snoc using no axioms. No warnings, native computation, sorry,
or added axiom occurred. Twelve new artifact/dependency hashes are
recorded. The previous coalescence record's 12 hashes and weighted
record's 15 hashes were validated. No external replay was restarted.

Independent finite checks:

- 1,048,575 affine parity-flip pairs;
- 1,048,574 local stopped-mass identities;
- 2,097,150 pointwise gap bounds over all periods through depth 20;
- 826,010 balanced child-persistence checks;
- 48,151 direct integer pair paths, without affine recursion;
- 456 direct lifted paths at nonzero quotients 1,3,29,2^20.

At depth 20, each parity half has 524288 residues and stopped-gap
mass 524288. Positive stopped gaps occur for 133209 even and 122214
odd representatives; balanced counts are 289565 even and 132078 odd,
total 421643 as in the earlier independent enumeration. The complete
unmerged fraction is 626933/1048576. The written walk lower bound is
46189/262144, while the kernel harmonic bound is 1/20. All jobs are
terminal with exit zero.

NEXT: seek a bound on ACTUAL weighted dyadic changes (or an equivalent
finite-clock mean on the actual source interval), not a summable claim
for whole-period noncoalescence. The lower bound above closes that
specific shortcut but does not determine d. The original targets of
zero escaping mass and other-cycle exclusion remain open. README and
ATTEMPT link the new proof and reproduction command. No staging,
commits, or Git writes were performed.

## 2026-10-12: actual dyadic coalescence defects inside the known basin

The preceding goal turn made progress, with 23 audited kernel roots for
the complete-period tail. Its twelve hashes and all fifteen weighted-loss
hashes were revalidated before this follow-up. This turn strengthened
the route audit: under the already replayed positive-lower-density theorem
at one, the ACTUAL eventual-unbalanced dyadic fractions B_k are themselves
nonsummable. The weighted refinement criterion remains open. Full Collatz
is unresolved and the goal remains ACTIVE.

New artifacts:

- docs/DYADIC-COALESCENCE-DEFECTS.md
- lean/DyadicCoalescenceDefects.lean
- verify_dyadic_coalescence_defects.py
- results/dyadic-coalescence-defects/verification.json and replay.json
- seven fresh local build logs in that results directory

For a start known to reach one, define its arrival grade g(n)=t-2a,
where t is shortcut arrival time and a its odd count. The earlier grade
theorem makes this independent of the chosen arrival. Define the auxiliary
V(n)=2^g(n)/n on this basin and zero outside it. V is NOT W_infinity:
W_infinity vanishes on the entire known basin, while V is positive there.
Even steps preserve V. At an odd input before FIRST arrival, n>=3, so
  V(n)=(3n+1)/(4n)*V(U n) <=(5/6)*V(U n).
Thus 0<V(n)<=(5/6)^a<=1. The new kernel module proves the integer
strict prefix envelope
  3^(wt t n)*2^t*U^t(n) <=10^(wt t n)*n,
for positive prefixes avoiding one before time t. This avoidance cannot
be omitted: the odd input one does not have the strict factor 5/6.

The existing dyadic envelope, now specialized in a new kernel theorem,
gives t<=L+2A for any arrival from n<=2^L with a<=A. The kernel also
proves that endpoint plus the complete parity word determine the source,
and checks word length, binary entries, and odd count.

WRITTEN counting: encode the arrival length t and its at most A
one-positions, padded by zeros, using positions 1..t. With t<=L+2A,
this is an injection into (L+2A+1)^(A+1) tuples. Hence the number of
sources <=2^L with at most A odd inputs before first arrival is at most
that polynomial. No classification of other starts is used. This also
proves the natural mean of V is zero, by first fixing A and letting the
source cutoff grow, then letting A grow.

A binary refinement is called safe in the Lean module if it goes to
2n, or to 2n+1 when (2n,2n+1) eventually balances at a common time
and odd count. Kernel grade transport proves: a safe child of a
convergent root converges, with grade increased by one. Consequently
an uninterrupted safe descendant n of a fixed convergent root m at
depth k has grade g(m)+k and lies in [2^k*m,2^k*(m+1)). Thus
  V(n)>c_m=2^g(m)/(m+1)>0.
Choose A_m with (5/6)^(A_m+1)<=c_m. Its first-arrival odd count is
at most A_m, uniformly in depth. The tuple bound then shows there
are only polynomially many safe descendants versus 2^k binary choices.
The probability of remaining safe forever from any convergent root
is zero. The count and probability limits are written, not Lean formalized.

At root one c_1=1/2 and A_1=3. A separate KERNEL theorem proves the
stronger finite statement: n<2^(k+1), g(n)=k, and a FIRST arrival imply
a<=3. The proof yields 6^a<2*5^a, while 2*5^a<=6^a for a>=4.
Thus uninterrupted safe descendants from one number at most (k+8)^4
at depth k; their fraction is bounded by min(1,(k+8)^4/2^k).
This does not assert that an unsafe child fails to converge.

WRITTEN actual-interval consequence: let n_k(x)=floor(2^k*x) for
uniform x in [1,2), and let D_k be the event that the next bit is 1
AND the pair (2n_k,2n_k+1) never balances. Its measure is B_k/2,
where B_k is the fraction defined in the previous coalescence-tail note.
On S={only finitely many D_k}, all sufficiently late refinements are
safe. If such a path later visits a convergent prefix, it is then a
forever-safe chain from a convergent root. Section 3 makes each such
binary cylinder event null; the countable union over prefixes is null.
Thus on S the known-basin indicators of n_k tend to zero almost surely.
Dominated convergence gives
  limsup q_k <= P(D_k infinitely often),
where q_k is the known-basin fraction in [2^k,2^(k+1)). Positive lower
natural density delta at one implies limsup q_k>=delta. The replayed
external PLD theorem supplies delta>0, so the first Borel--Cantelli
lemma yields sum B_k=infinity. This uses NO natural-passage premise,
no natural-density existence, and no external coalescence-density-one
claim. If full Collatz holds, q_k=1 and the defects occur infinitely
often almost everywhere, while all actual infinite weights are zero.

This rules out the unweighted summability premise itself, not merely
the preceding whole-period upper-bound method. The prior implication
from sum B_k finite to d=0 remains logically valid but has a false
premise under the replayed input. The smaller actual weighted-change
sets could still be summable. A forward pointer in COALESCENCE-TAIL.md
and its document-only hash review record this development; no earlier
kernel theorem or finite replay changed.

Verification passed at 2026-10-12T21:00:26.609704+00:00. Fresh sequential
Lean 4.33.1 builds used compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Build times were 0.346s
CollatzPacking, 0.478s CollatzContradiction, 0.197s FirstPassagePacking,
0.212s FinitePathPacking, 0.923s EqualWeightFibres, 0.628s
CoalescenceGrades, and 0.298s DyadicCoalescenceDefects. Eighteen main
roots use standard propext/Classical.choice/Quot.sound or subsets;
grade_one has no axioms. No warnings, native computation, sorry, or
added axiom occurred. Twenty-two artifact/dependency hashes are recorded.
The prior records' 16 grade, 12 tail, and 15 weighted-loss hashes were
checked. All 389 external PLD module source/object/log hashes and its
lake manifest were revalidated. The completed external package and
its third-party caches were not rebuilt; this is the same adopted PLD
input, used only at one. All jobs are terminal with exit zero.

Finite checks:

- 524288 complete first-arrival integer bounds;
- 262144 doubling-grade identities and 311 leading-grade odd caps;
- 190 non-root safe descendants of one in the census;
- 4096 independent direct first-arrival paths and 205771 prefix bounds;
- 142 independently reversed parity-word certificates;
- 96 finite low-odd-count bounds and 944 direct Fraction comparisons;
- 379 safe leaf checks across roots 1,3,5,13,27 through depth 12.

At binary depth 18, there are 19 uninterrupted safe descendants of one
among 262144 possibilities. This finite count is not extrapolated to
an all-depth exact formula; the proved written bound is polynomial.
The auxiliary V mean there is approximately 0.00429495; exact rational
enclosures have width at most 2^-48. These values are NOT estimates of
d or W_infinity. All sampled starts explicitly reach one.

NEXT: actual weighted defects must exclude the many grade defects inside
the known basin. The unweighted Borel--Cantelli proxy is now ruled out.
Seek an actual-weight or finite-clock estimate that uses this distinction;
do not infer positive escaping mass from persistent unweighted defects.
Both zero escaping mass and other-cycle exclusion remain open. README
and ATTEMPT link the result and reproduction command. No staging,
commits, or Git writes were performed.

## 2026-10-12: quantitative auxiliary grade-weight moments

The preceding turn is classified as progress: it ruled out the actual
unweighted dyadic summability premise, with eighteen audited kernel roots.
This turn first returned to the weighted occupation and inverse-density
approaches. The exact inverse recursion still did not supply a uniform
upper bound over growing targets or a sharp logarithmic occupation bound.
The cached public basin manuscript was reviewed as context only: its
claimed inverse-linear floor, Green trace, and occupation assertions were
not replayed or adopted. No uniform C/N upper bound was proved or refuted.
The substantive new result is instead an unconditional power bound for
the auxiliary grade weight; it does not bound the remaining escape mass.

Added:

- docs/GRADE-WEIGHT-MOMENTS.md;
- lean/GradeWeightMoments.lean;
- verify_grade_weight_moments.py;
- results/grade-weight-moments/verification.json and replay.json;
- three fresh local Lean build logs in that result directory.

For the shortcut path x_t=U^t(n), with a_t odd inputs, define
  V_t(n)=2^t*x_t/(4^a_t*n).
An even step preserves V_t; an odd input x multiplies it by
(3x+1)/(4x)<=1. At x!=1 this is at most 5/6. Positive infinite paths
have infinitely many odd inputs, so the WRITTEN limit is the previously
defined arrival-grade V on the known basin, and zero on every orbit
never reaching one, including hypothetical other cycles and divergence.
Once one is reached the shortcut cycle preserves V_t exactly.

KERNEL integer moments: with 2^t*x_t=3^a_t*n+b_t, put
E_t=4^(t-a_t), P_t=3^a_t*E_t, Q_t=b_t*E_t. The new module defines
these recursively without rational arithmetic and proves their identities,
periodicity, envelope, and cross-multiplied monotonicity. The two next-bit
children sum to (7P,5E,7Q+2^t E). Over 0<=n<2^t it proves exactly
  sum P_t=7^t, sum E_t=5^t, 3*sum Q_t+7^t=10^t.
Periodicity permits the positive representatives 1..2^t instead.
All thirteen audited roots use standard propext/Quot.sound, with
Classical.choice also in the child and moment roots. No native evaluation,
warnings, sorry, or new axioms occur in the successful fresh builds.

WRITTEN quantitative deduction: V_t=P_t/4^t+Q_t/(4^t*n). If
c_t=Q_t/4^t then 0<=c_t/n<=1 and
sum c_t=((5/2)^t-(7/4)^t)/3 over the positive period. Split sources
at the real Y=(8/5)^t. The correction sum is at most Y+(sum c_t)/Y.
Consequently the mean of V_t on 1..2^t is at most
  (7/8)^t+(4/5)^t+(1/3)*(25/32)^t <= (7/3)*(7/8)^t.
Nonnegativity and monotonicity then give, for every integer X>=1,
  mean_(n<=X) V_T(n) <= (14/3)*X^(-eta),
  eta=log_2(8/7)=0.192645...,
whenever T>=ceil(log_2 X). The same bound holds for V_infinity.
This controls the actual initial interval, is uniform over all later
times, and uses no passage/density assumption or external PLD. The real
source split, powers, and limits are written, not additional kernel claims.
The associated dyadic amplitudes V(floor(2^k*x)) are summable for almost
every x in [1,2), by the integral bound and Tonelli. Their normalized
refinements have finite total amplitude variation; this does NOT imply
summability of the sets on which their exact values change.

The shortcut correction weight satisfies W_t=n*3^a_t/(2^t*x_t), hence
  V_t*W_t=(3/4)^a_t.
Small V_t gives no upper bound on W_t. V is positive on every convergent
start and can have zero mean even if full Collatz holds. Do not call the
new power bound a decay theorem for escape or for nonconvergent density.

A further WRITTEN criterion uses the actual escape refinements
h_k=2^k*W_infinity(floor(2^k*x))/floor(2^k*x). Under the prior natural
component law and external PLD, existence of a divergent orbit makes
the natural density lambda of divergence lie strictly between zero and
one. For any set E of natural density lambda, its dyadic-prefix indicators
converge weakly against L1 tests to lambda. Testing the set of paths with
only finitely many visits shows that set is null when lambda>0; apply the
same argument to the complement when lambda<1. Thus almost every binary
path switches between divergent and nondivergent prefixes infinitely
often. The uniform positive gap for W_infinity gives a squared h-increment
at least exp(-16384/3)/4 at every such switch. Therefore any divergent
orbit would force sum_k |h_(k+1)-h_k|^2=infinity almost everywhere.
A finite integrated squared-variation bound would exclude divergence,
but NO such bound is proved. The unconditional amplitude estimate above
is for V, not W. This criterion also leaves other cycles untouched.

Verification passed at 2026-10-12T21:35:23.422954+00:00 with pinned
Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Fresh
sequential build times were 0.372s CollatzAffine, 0.476s CoalescenceTail,
and 0.354s GradeWeightMoments. Fourteen new artifact/dependency hashes
were independently revalidated. The verifier also revalidated 22 dyadic,
12 coalescence-tail, and 15 weighted-dissipation hashes. It did not
rebuild external PLD or third-party modules; none is needed for the new
unconditional bound. All verification jobs have exited zero.

Independent finite replay checked:

- 2097150 affine data rows and the same number of positive-source weights;
- 1048575 paired next-bit moment identities;
- all twenty complete-period moment triples through depth 20;
- 41878 direct residue paths and 41858 exact Fraction dualities;
- 384 nonzero-quotient lifted data rows;
- 4096 first-arrival paths, 205771 monotonicity steps, and 101980 strict
  pre-arrival odd steps;
- 49152 known-cycle plateau steps.

At depth 20 and cutoff 1048576, the finite mean V_20 is enclosed between
0.06947364531946555 and 0.0694736453194691, with exact rational endpoints
and width below 2^-48. This is a finite-time auxiliary mean, not the
terminal V mean and not an escape estimate. The all-depth rate follows
from the identities and source split, not extrapolation of this number.

NEXT: return to actual W_infinity, or another estimate controlling p_1.
The auxiliary moment contraction has factor 7/8; its exact duality does
not transfer that contraction to W. A finite integrated squared-variation
bound is sufficient for excluding escape under the existing conditional
inputs, but no upper bound is currently available. Sharp occupation
control, vanishing escape mass, and exclusion of other cycles remain open.
The goal stays active. README and ATTEMPT include the result and command.
No staging, commits, credentials, installations, or Git writes occurred.

## 2026-10-13: actual escape-weight refinements and real-scaling rigidity

The previous turn is classified as progress: thirteen kernel roots and
the written initial-interval power bound quantified the auxiliary V, while
explicitly leaving the actual W uncontrolled. This turn returned to W.
It obtains finite-offset energy bounds, disproves two overly strong
contraction ideas, and removes an analytic premise from the sufficient
limiting-energy criterion. The needed bound itself is still unproved.
The full positive-integer Collatz goal remains active.

Added docs/ESCAPE-WEIGHT-REFINEMENTS.md,
lean/EscapeWeightRefinements.lean, verify_escape_weight_refinements.py,
and results/escape-weight-refinements/{verification,replay}.json with
three fresh local build logs. README and ATTEMPT include the new note
and reproduction command. Older checked source files and manifests were
not modified.

For shortcut x_t=U^t(n), odd count a_t, write
W_t(n)=n*3^a_t/(2^t*x_t), f_t=W_t/n. Define, for x in [1,2),
  n_k=floor(2^k*x),
  H_(s,k)(x)=2^k*f_(s+k)(n_k)=3^a_(s+k)/(2^s*x_(s+k)).
The integer offset s is fixed while k indexes binary refinement.
KERNEL even/odd path formulas yield the following WRITTEN rational
relations: the even child equals the parent exactly; the odd child is
3*2^k*f_(s+k)(3n_k+2). Both values lie in [0,1]. They are not a
martingale. With parent a and odd child b, the conditional squared
increment is (b-a)^2/2=(b^2-a^2)/2-a*(b-a); the drift has both signs.

KERNEL reciprocal affine moments: 2^t*x_t=3^a_t*n+b_t. Define
D_t=3^(t-a_t), Q_t=b_t*D_t recursively with integers. The two next-bit
children sum to (4D_t,6Q_t+2^t D_t). At every depth, over one period,
  sum D_t=4^t, 2*sum Q_t+6^t=8^t.
The scaled affine identity and periodicity are proved as well. Thus,
WRITTEN, c_t=b_t/3^a_t=Q_t/3^t has period 2^t and total
((8/3)^t-2^t)/2 over that period. Since 1-W_t=c_t/(n+c_t)<=c_t/n,
the actual-annulus mean L_(s,k) of 1-W_(s+k) satisfies
  L_(s,k) <= (1/2)*(8/3)^s*(2/3)^k.
For s>=1 the annulus lies inside one period; for s=0 it is a translated
whole period. In particular, for EACH FIXED s, H_(s,k)->1/x almost
everywhere and in L2 as k->infinity. No limit uniform in s follows.

WRITTEN energy: e_(s,k)=integral |H_(s,k+1)-H_(s,k)|^2,
E_s=sum_k e_(s,k). Compare H_(s,k) with g_k=2^k/n_k. The baseline
odd-child jump is <=2^(-k-1), and its deficit is <=1-W_(s+k).
Using the three-term square inequality gives
  e_(s,k) <= (3/8)*4^-k + (7/4)*(8/3)^s*(2/3)^k,
  sum_(k>=K) e_(s,k) <= (1/2)*4^-K + (21/4)*(8/3)^s*(2/3)^K.
Also e_(s,k)<=1/2, since even children do not change. Taking K=3s
gives E_s<=3s/2+23/4. This is an unconditional fixed-offset bound for
the ACTUAL W. Its linear dependence on s is insufficient for the needed
limiting-energy argument.

An actual infinite family rules out uniform decay of individual jumps.
For j>=1 set
  n_j=8*(64^j-1)/9, q_j=3n_j+2,
  k_j=6j-1, t_j=k_j+6=6j+5, A_j=3^(3j-1).
KERNEL formulas, with the divisible seed constructed for every j, give
  U^(t_j-2)(n_j)=A_j+1, odd_count=3j+1,
  U^(t_j-2)(q_j)=1, odd_count=1,
  2^k_j<=n_j<2^(k_j+1).
The first five steps from n_j reach 2^(6j-2)+1, then an exact affine
lift of the known cycle supplies the remaining path. q_j reaches a power
of two in two steps and halves to one. No long-term convergence claim is
made for ALL n_j. Only the stated finite trajectories are used.

At s=6 the odd child of n_j has normalized value 27/64. The parent is
9A/(16(A+1)) for even j, and 27A/(16(3A+5)) for odd j. A kernel
two-step bound for odd A>=9 yields, after written rational division,
  parent-minus-odd-child >= 27/512,
and the difference tends to 9/64. Thus maximum individual jumps do not
vanish even at fixed offset six. Their exhibited half-cells have summable
length, so this does NOT refute a uniform INTEGRATED energy bound.

The energies themselves are not nonincreasing in s. Exact finite rational
enclosures through k=12, combined with the WRITTEN tail bound for s=0,
prove E_0<1/7 and E_16>1/4. The certified upper/lower values used are
approximately 0.129820327955 and 0.258372418074. The latter is already
a finite partial sum; the former includes every later level via the
geometric tail. This disproves monotone energy contraction, not a larger
uniform bound or a bounded subsequence.

WRITTEN real-scaling rigidity removes the prior natural-passage premise
from the escape criterion. Let a(n) in {0,1} be U-invariant, and suppose
a(floor(2^k*x)) converges a.e. on [1,2). Its bounded measurable limit A
extends to all positive x with A(2x)=A(x). There is L1 convergence on
compact subintervals. Even-child invariance gives
||a(2*floor(2^k*x)+1)-a(floor(2^k*x))||_1
 =2||a_(k+1)-a_k||_1 ->0.
By the exact odd rule the first label is a(3*floor(2^k*x)+2).
Map each parent cell linearly with slope one into its corresponding
third cell. This map S_k has disjoint images, uniformly tends to 3x,
and has bounded pullback of L1 errors. Continuous approximation of A
therefore gives A(x)=A(3x) almost everywhere. In log_2 coordinates A
is periodic and invariant under irrational rotation log_2(3); Fourier
uniqueness makes it constant zero or one. L1 control of partial annuli,
not just complete annuli, then gives ordinary natural density zero or one.

Apply this to the divergence indicator. The previous WRITTEN packing
bound gives W_infinity>=exp(-8192/3) on divergence and W_infinity=0
elsewhere. A binary switch of the indicator costs at least
exp(-16384/3)/4 in squared normalized W increment. Thus finite squared
variation almost everywhere gives indicator stabilization. The rigidity
argument supplies density zero or one WITHOUT the natural-passage law.
If a divergent orbit existed, replayed PLD would give positive lower
density both to its predecessors at a unit target and to the known basin
of one, excluding both zero and one. Finite limiting energy would
therefore exclude escape using PLD and packing alone. The same rigidity
can be used for the indicator of failure to reach one, but no summability
bound for that stronger indicator is proved either.

For each fixed k, H_(s,k)->h_k=2^k*W_infinity(n_k)/n_k as s->infinity.
Fatou shows that liminf_(s->infinity) E_s<infinity would suffice for
finite integrated limiting energy. It is enough to find a bounded
subsequence at offsets tending to infinity; a supremum bound over all s
is stronger than needed. NEITHER is proved. Other positive cycles remain
unexcluded even if escape were removed.

The primary operator papers were reviewed at
https://arxiv.org/html/2106.11859v9 and
https://arxiv.org/html/2303.03203v1 . Their unweighted coefficient operator
does not equal the weighted 1/2,3/2 operator for f_t. The Hardy fixed-point
argument cannot be applied to f_infinity merely because f_infinity<=1/n.
Nonzero W_infinity is itself not square summable along a doubling ray.
No new operator theorem or other external result was adopted or replayed.

Exploratory prototypes /tmp/collatz_escape_energy.cpp and
/tmp/collatz_escape_energy_sample.cpp produced floating-point energy
data in the corresponding .csv files. The first enumerated through
level 19; the second used a fixed pseudorandom seed at larger levels
through 60. These estimates motivated investigating bounded energy, but
are NOT certificates for any uniform bound or asymptotic behavior.
Both prototype jobs exited zero. The exact new verifier supersedes their
finite scope for all quantitative claims made in the note.

Fresh verification passed at 2026-10-13T00:20:50.567988+00:00 with
Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Sequential
builds took 0.360s CollatzAffine, 0.447s CoalescenceTail, and 0.492s
EscapeWeightRefinements. All twenty-one audited roots use only standard
propext/Classical.choice/Quot.sound or subsets, with no warnings, native
evaluation, sorry, or new axioms. Sixteen artifact/dependency hashes were
independently revalidated. Prior 14 grade-weight, 15 weighted-dissipation,
and 22 dyadic-defect hashes were revalidated. The external PLD record is
hashed and reused; its already replayed 389 modules and third-party
caches were not rebuilt this turn. All verification jobs are terminal.

Exact finite replay checked 524286 reciprocal affine rows, 262143 paired
moment identities, all eighteen complete-period moment pairs, 18825
independent direct paths, and 258 nonzero quotient lifts. It checked
128 jump-family members and 4092 independent two-step bounds. Energy
checks cover offsets 0,4,8,16,32,48,64 through level 12, with 114681
weight enclosures, 57337 binary energy cells, 665 independent Fraction
cells, and 91 mean-loss bounds. Enclosures use scale 2^60, not floats;
floating-point numbers are display-only. The all-depth tail and rigidity
argument remain written, not additional Lean claims.

NEXT: pursue a bounded subsequence of E_s at arbitrarily late offsets,
or a direct limiting-energy bound. Do not infer it from finiteness at
each fixed offset or from exploratory O(1)-sized samples. A martingale
argument, monotone contraction in s, and uniformly small individual
jumps are unavailable as stated. The exact drift term in the energy
identity is a possible next quantity to control on average. No escape
exclusion, other-cycle exclusion, staging, commits, installations,
credentials, or Git writes occurred. The goal remains active.

## 2026-10-13: coalescence energy caps and their unavoidable growth

The preceding completed refinement turn is progress: it gave twenty-one
kernel roots, actual-weight bounds, and a stronger written rigidity
criterion. The intervening drift, time-average, and weighted-operator
investigations did not establish the needed bounded subsequence. The
current milestone is progress: it supplies a sharper valid energy bound
and proves that a proposed method of improving it cannot remove its
growth. Full positive-integer Collatz remains unresolved and active.

Added docs/COALESCENCE-ENERGY-CAPS.md, lean/CoalescenceEnergyCaps.lean,
verify_coalescence_energy_caps.py, and results/coalescence-energy-caps
with verification/replay JSON and four fresh local build logs. README
and ATTEMPT include the result and reproduction command. Prior checked
modules, notes, and manifests were preserved.

Write p_H^(0) for balanced coalescence of even adjacent residues at
depth H, and q_H=(1-p_H^(0))/2. KERNEL persistence, refinement data
equality, and exact repeated-period counts on every dyadic source
annulus give the WRITTEN energy cap
  e_(s,k) <= q_H for every s>=0 and 1<=H<=k+1.
The depth is limited by the actual source period, not by the potentially
much longer evaluation time. The even child equals the parent; balanced
pairs have exactly equal odd-child data as well. Other jumps have square
at most one. No infinite-time fusion assumption is used.

A new independent direct census through depth twenty, without the old
high-bit lift recursion, reproduces all prior parity-conditioned counts:
  p_20^(0)=289565/524288, q_20=234723/1048576,
  sum_(H=1..19)q_H=699653/131072.
These are Python finite checks, not kernel evaluations of a million
residues. All-depth source transport is separately kernel proved.

KERNEL J(s)=ceil(121s/50) satisfies 121s<=50J<121s+50 and
  2^(3s+J(s)) <= 3^(s+J(s)).
The proof uses 2^271<=3^171 and fifty exact remainder cases, all kernel
decide, without native_decide. It follows WRITTEN that
(8/3)^s*(2/3)^J<=1. Split the energy at K=19+J, sum the first nineteen
caps, use q_20 for the next J levels, and apply the prior geometric tail:
  E_s <= (699653/131072)+(234723/1048576)*J(s)+T_19,
  T_19=(1/2)*4^-19+(21/4)*(2/3)^19.
The exact additive constant after bounding J is approximately 5.5641463,
giving E_s <= (28401483/52428800)*s+6 <= 0.542*s+6.
This improves the earlier 1.5*s+5.75 bound for sufficiently large s,
but is still insufficient for the limiting-energy criterion.

The WRITTEN obstruction concerns the strongest levelwise certificate
from these two estimates, not the actual energy:
  B_s=sum_k min(q_(k+1), (3/8)*4^-k+(7/4)*(8/3)^s*(2/3)^k).
For k<=2s the tail expression exceeds 1/2, so the minimum is q_(k+1).
The old kernel harmonic bound gives B_s >= (1/2)*sum_(j<=2s+1)1/j.
The old WRITTEN walk comparison sharpens this to
  B_s >= (2s+1)*binomial(2s,s)/4^s-1/2 ~ 2*sqrt(s/pi).
The central-binomial finite-sum identity is written and independently
checked on 257 finite cases. Thus B_s and its Cesaro means diverge even
if exact coalescence counts at EVERY depth were available. This does
NOT show E_s diverges. Actual unmerged weights can be small or zero.
Next work must retain those weights, or add information beyond these
caps and this tail; deeper full-period counts alone cannot suffice.

For any fixed H, the same argument bounds limsup E_s/s by (121/50)*q_H.
If an additional theorem establishes p_H^(0)->1, this would imply
E_s=o(s), still insufficient. That coalescence limit was not adopted.
The cited Said Duran/Gao pages at Zenodo records 23003524 and 23003500
were inaccessible through the web tool; no source was downloaded or
replayed and no external result was added. The already cached basin
manuscript remains unadopted. The unrelated OpenAI multiplicative
two-point-correlation result was not used.

KERNEL even-pair obstruction: the first POSITIVE time of equal odd
counts for 6,7 is eleven; the endpoints are then 2,1 and both counts
are five. The pair never has equal endpoints at a common clock, hence
is never balanced, although both starts reach one. For every q>=0,
the pair 2048q+6,2048q+7 has its first positive count equality at eleven
with endpoints 243q+2,243q+1 and counts five. Its stopped gap is zero
but its noncoalescence indicator is one. This one residue class is
1/1024 of even inputs modulo 2048. Eternal nonfusion is asserted only
for q=0. Equal-count absorption cannot replace actual fusion in a cap.

WRITTEN exact drift formulation: the ordinary partial-sum limit
  D_s=lim_m sum_(k<m) integral H_(s,k)*(H_(s,k+1)-H_(s,k))
exists, since the finite energy identity telescopes and fixed-offset
H_(s,k)->1/x in L2. It satisfies E_s=1/2-W_s(1)^2-2D_s.
Absolute convergence of the drift series is not asserted. A lower bound
on D_s along arbitrarily late offsets, or bounded Cesaro energy means,
would suffice for the existing bounded-subsequence criterion; both
remain unproved. Other positive cycles remain a separate open gap.

Fresh verification passed at 2026-10-13T07:39:26.462211+00:00 on pinned
Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Builds
were sequential: CollatzAffine 0.370s, CoalescenceTail 0.444s,
EscapeWeightRefinements 0.495s, CoalescenceEnergyCaps 0.221s. All seventeen
new roots have standard axioms only, with no native evaluator, sorry,
warnings, or added axioms. The new record has sixteen artifact hashes;
twelve coalescence-tail and sixteen actual-refinement hashes were also
revalidated. Subsequent note-only formula-formatting corrections and a
non-strict decimal comparison did not change code or theorem statements;
the record explicitly refreshes that one documentation digest.

Finite checks: 20,971,540 exact shortcut updates; 2,097,150 adjacent
residue comparisons; 4,103 first-return lifts including 2048-bit inputs;
4,096 base-pair clocks; 24,570 independent rational refinement cells at
offsets 0,7,16,32,64,128 and levels 0..11; 1,024 cutoff instances; and
257 walk-tail sum identities. All jobs exited zero. No installation,
credentials, staging, commits, or other Git writes occurred.

Exploratory follow-up after this certificate (NOT incorporated into its
verified scope): /tmp/collatz-first-count-return-moments.json contains
exact finite prefix-tree moments of endpoint separation at the first
positive equality of odd counts. Through depth twenty, conditioning on
an initial even input, the returned mass is 391079/524288, absolute
distance moment 364626/524288, and squared-distance moment
2700594/524288. The latter already exceeds one. Initial-odd values are
402074/524288, 740776/524288, and 4593136/524288 respectively.

A second exploratory state aggregation in
/tmp/collatz-count-return-state-moments.json matched those prefix data.
Until count equality, orient the lower-count endpoint as x and write
the higher-count endpoint as y=3^d*x+c, d>=1. The two fair endpoint
parities give these transitions:
  c even: (d,c/2), (d,(3c+1-3^d)/2);
  c odd:  (d+1,(3c+1)/2), (d-1,(c-3^(d-1))/2).
Initial states are (1,2) for an even pair and (1,-1) after swapping an
odd pair. At d=0 the signed offset is the return separation. The tested
invariant c<=3^d-1 gives c<=0 at return. The aggregated finite even
absolute-distance numerator already exceeds its probability denominator
at depth 27: 68790693/67108864. This calculation stopped both branches at
its planned 400000-state threshold and exited 0; their last recorded
moment rows are at depth 28.
It is not a verified all-depth moment or contraction result. Retaining
only unweighted separation moments looks inadequate for the desired
energy bound; any further use needs an exact bridge and actual weights.

Potential next algebraic input: U(n)+1=3^(n mod 2)*(floor(n/2)+1).
If y+1<=P*(x+1), then floor(y/2)+1<=P*(floor(x/2)+1).
Together these preserve y+1<=3^d*(x+1) while the count difference d
stays nonnegative, proving the observed endpoint order at first return.
This was derived on paper only in this follow-up, not added as a new
kernel theorem or used to claim an energy estimate. The missing weighted
cancellation, escape exclusion, and remaining-cycle exclusion are open.

## 2026-10-13: summable ordered drift and the remaining count reversals

The preceding turn is classified as progress: it established the sharper
energy caps and a verified obstruction to using those caps with the old
tail to get bounded energy. This turn is also progress. It controls an
infinite part of the ACTUAL weighted drift, and proves why the same
pointwise charge cannot cover its complement. Collatz is still unresolved;
the active goal is neither completed nor blocked.

Added docs/ORDERED-WEIGHT-DRIFT.md, lean/OrderedWeightDrift.lean,
verify_ordered_weight_drift.py, and results/ordered-weight-drift with
verification/replay JSON and four fresh local build logs. README and
ATTEMPT include the result and reproduction command. Older checked
source files, notes, and manifests were preserved.

For positive n, put f_t=3^a/(2^t*x_t) and z_t=3^a/(2^t*(x_t+1)).
KERNEL U(x)+1=3^(x mod 2)*(floor(x/2)+1). The WRITTEN fractions give
two decreasing sequences: f loses f/(3x+1) on odd inputs and zero on
even inputs; z loses f*x/((x+1)(x+2)) on even inputs and zero on odds.
For n_k=floor(2^k*x), write A_(s,k)=2^k*f_(s+k)(n_k)=H_(s,k),
Z_(s,k)=2^k*z_(s+k)(n_k), and g_k=2^k/n_k. Both refinements copy
their even children. They satisfy 0<Z<=A<=g<=1 on the source annulus.

Call the pair 2n,2n+1 ordered through T when its odd member's count b_i
has never fallen below its even member's count a_i for 1<=i<=T.
KERNEL all-depth propagation gives Y_T+1<=3^(b_T-a_T)*(X_T+1).
It also proves Y_T<=X_T at the first positive return of equal counts,
without identifying count equality with fusion. The exact cross product
then gives, WRITTEN, A*(A-B)_+<=A^2/(X+1), where B is the odd child
and X the parent endpoint. This is bounded by
  3*(A_(s,k)-A_(s+1,k))+2*(Z_(s,k)-Z_(s+1,k)).
The kernel checks the reciprocal cross inequality and the elementary
denominator bounds used here.

KERNEL shifted affine correction: R_t=Q_t+2^t*D_t, with the earlier
D=3^(t-a), Q=b*D, has period 2^t and satisfies
  D_t*2^t*(x_t+1)=3^t*n+R_t,
  2*sum_(n<2^t)R_t(n)+6^t=3*8^t.
WRITTEN source-annulus bounds give finite deficits
  M_s=sum_k integral(g_k-A_(s,k)) <= J(s)+3/2,
  Mtilde_s=sum_k integral(g_k-Z_(s,k)) <= J(s)+9/2,
where J(s)=ceil(121s/50) uses the previously checked cutoff. The ordered
negative drift N_ord_s is at most (3/2)*(M_(s+1)-M_s) plus
Mtilde_(s+1)-Mtilde_s. Thus its first S offsets sum to at most
(5/2)*J(S)+27/4 < (121/20)*S+37/4. This estimate is valid but is
superseded by the stronger summable bound below.

KERNEL positive-offset transitions: in an ordered downward refinement,
write Y=3^d*X+c. Initially (d,c)=(1,2). Odd parent steps keep that
state. The first even parent step gives (1,1). Subsequent even steps
alternate (d,1)->(d+1,2) and (d,2)->(d,1). An odd step after the first
even gives Y'<=3^d'*X', so closes the negative difference. KERNEL
unshifted order persists while the count difference remains nonnegative.
The WRITTEN induction therefore confines every ordered downward cell
at parent time t to a parity word 1^L 0^(t-L).

KERNEL exact count: precisely k+1 residues at depth k have a parity word
consisting of an initial odd run followed by even steps; the same count
holds on [2^k,2^(k+1)). Two next-bit children have opposite final
parities. The count recurrence is c_(k+1)=c_k+1, since appending zero
keeps every admissible prefix while appending one keeps just the unique
all-odd prefix. This is an all-depth proof, not a census extrapolation.

WRITTEN source clock: a positive n in that annulus with word 1^L0^(t-L)
satisfies 2^t*U^t(n)+2^L=3^L*(n+1) and 2^L divides n+1. Hence L<=k+1,
2^t<2^(3k+3), and t<=3k+2. For t=s+k, any ordered downward cell thus
requires s<=2k+2. Since A*(A-B)_+<=1, its integrated level contribution
is at most (k+1)/2^(k+1). Nonnegative sums give the strongest new bound
  N_ord_s <= 2 for all s,
  sum_(s>=0) N_ord_s <= sum_k (2k+3)*(k+1)/2^(k+1) = 14.
Also N_ord_s <= (K+2)/2^K for K=max(0,ceil(s/2)-1). It tends to zero
exponentially. The classification induction, height deduction, and real
summation are WRITTEN, using the new finite-step and counting kernels.
No PLD, passage law, or other external input is used for this estimate.

The full fixed-offset drift series is now shown WRITTEN absolutely
convergent: the earlier geometric bound makes sum_k sqrt(e_(s,k))
finite, and Cauchy--Schwarz bounds each absolute drift integral by that
square root. The old note only asserted ordinary convergence, which
remains true. This is not a bound uniform in s.

N_rev_s is the complementary negative drift from cells whose odd-count
order has reversed at some earlier or current clock. The energy identity
gives E_s<=1/2+2*N_ord_s+2*N_rev_s. Thus bounded Cesaro means of N_rev
along an unbounded sequence of offset counts would suffice for the prior
bounded-energy-subsequence criterion and, using prior packing and the
replayed external PLD, exclude escape. This estimate is OPEN. It is a
sufficient criterion, not asserted necessary: positive drift might also
cancel an unbounded negative part. Other positive cycles remain open.

KERNEL n=37,k=5,s=6 has reversed pair counts 5,4 and endpoints 5,2;
its downward values are 243/320 and 81/128. Both sources reach one.
A KERNEL specialization of the earlier jump family gives a stronger
WRITTEN obstruction to an immediate parent-loss estimate. For even j>=2,
  n=8*(64^j-1)/9, k=6j-1, s=6, Astar=3^(3j-1),
the parent endpoint is the odd number (Astar+1)/4, its count is 3j+1,
and the odd child's count at the matched pair clock is three. The parent
value P=9*Astar/(16*(Astar+1)) and child B=27/64 satisfy
  P*(P-B)/(P-A_(7,k))
    =9*(Astar-3)*(3*Astar+7)/(256*(Astar+1)) -> infinity.
The shifted parent loss is exactly zero. P*(P-B)->81/1024 while the
unshifted loss tends to zero. Thus NO fixed multiplier of the two
immediate parent losses bounds all reversed downward cells. The family
half-cells have summable lengths, so this does not refute an INTEGRATED
bound. No universal eventual behavior of that family is asserted.

Fresh verification passed at 2026-10-13T14:22:16.286386+00:00 on pinned
Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. All
31 audited new roots use standard axioms only, with no warnings, sorry,
native evaluator, or new axioms. The four builds were sequential.
Sixteen hashes in each of the preceding refinement and energy-cap
records were revalidated. No external replay or installation was needed.

Independent exact checks covered 1048576 adjacent pair clocks, 805599
ordered endpoint/cross-product checks, 6820 first positive count returns,
32770 ordered negative parity/height checks, 524287 shifted affine rows,
524287 annulus parity rows, 405 nonzero quotient lifts, all moment and
one-turn counts through depth 18, 200606 rational refinement/time-loss
cells, 157635 ordered time charges, 2156 annulus deficit bounds,
97 cumulative budgets, 64 even-indexed jump-family members, and 1024
cutoff/constant checks. Integrated finite sums use rational enclosures
at scale 2^64; floats are display-only. These checks do not establish
any late-offset bound on N_rev. Every verification job is terminal.

The external basin repository's current README was reviewed through
the web tool, including newer stationary-density claims. None was
replayed or adopted, and none is an input to the new result.

NEXT: control the actual reversal contribution over source intervals,
or its cancellation with positive drift. Do not revisit the ordered
part as though it were still an unbounded error. A uniform pointwise
charge to the parent's next time step is impossible by the family above.
Earlier unweighted first-count-return distance moments are also not
contractions; any induced-pair estimate must retain the actual weights.
The full Collatz goal remains active. No staging, commits, credentials,
installations, or other Git writes occurred.

## 2026-10-13: persistent reversals require averaging across source cells

This follow-up is progress, not completion of the Collatz goal. It proves
a stronger obstruction to the parent-loss approach and records a precise
remaining averaging question. Escape and additional cycles remain open.
The prior ordered-drift result and its verification record were preserved.

Added docs/REVERSAL-PERSISTENCE.md, lean/ReversalPersistence.lean,
verify_reversal_persistence.py, and results/reversal-persistence. README
and ATTEMPT link the result and reproduction command. Eight new kernel
roots use standard axioms only. No new external theorem was adopted.

KERNEL, for all h,x, with a=wt(h,x), y=U^h(x):
  3*2^h*y+3^a <= 3^a*(3x+2^h),
  2^h*(y+1) <= 3^a*(x+2^h).
WRITTEN these give W_h(x)>=3x/(3x+2^h-1), z_h(x)>=1/(x+2^h).
For a parent value P at endpoint X and its shifted value Z=PX/(X+1),
after h more steps the cumulative parent charge satisfies
  3*(P-P_h)+2*(Z-Z_h) <= 3P*(2^h-1)/X.
It tends to zero whenever 2^h/X tends to zero, not only at fixed h.

Use the prior family, even j>=2:
  n=8*(64^j-1)/9, k=6j-1, R=3^(3j-1), X=(R+1)/4.
At s=6 its parent is P=9R/[16(R+1)] and its odd child B=27/64.
Set H=3j-5. KERNEL: for every 0<=h<=H, 4*2^h<=X,
the actual parent at offset 6+h is >=1/2, the actual odd child is
<=27/64, and the history includes a count reversal. The parent lower
bound and child ceiling are checked as integer cross products of actual
orbit/weight expressions, not just arithmetic on assumed endpoints.

WRITTEN each such cell has negative product >=5/128 and square gap
>=25/4096. The 3j-4 consecutive offsets therefore have accumulated
negative drift >=5*(3j-4)/128. Yet the entire future parent charge
telescopes to at most 3P+2Z<45/16, regardless of the parent's eventual
behavior. No uniform multiplier can charge a cell's accumulated drift
to all that parent's future losses; it would have to exceed (3j-4)/72.
Also no fixed lookahead charges the initial jump, whose negative product
tends to 81/1024. Even the displayed linear-in-bit-length horizons fail
to charge the initial jump, since 2^H/X tends to zero. Thus replacing
the failed immediate charge with a bounded block is insufficient.

The guaranteed persistence rectangles have total source/offset measure
sum_(m>=0)(6m+2)/2^(12m+12)=2q(1+2q)/(1-q)^2, q=2^-12, finite.
This is only the measure of the stated finite horizons. It is NOT a
proof of all-time integrability of this family's contribution. These
obstructions still do not disprove an averaged source-interval bound.

Precise OPEN sufficient estimate: let L_(s,k) be the sum of
3*(A_(s,k)-A_(s+1,k))+2*(Z_(s,k)-Z_(s+1,k)) over all parent sources
2^k<=n<2^(k+1), multiplied by the half-cell length 2^(-k-1).
If N_rev_(s,k)<=C*L_(s,k) uniformly, the earlier deficits give
sum_(s<S,k)L_(s,k)<=(5/2)*ceil(121S/50)+27/4. Together with the
ordered total <=14, this yields the WRITTEN conditional conclusion
limsup_S (1/S)*sum_(s<S)E_s <= 1/2+121C/10. This would feed the prior
escape criterion, but no such C is proved and other cycles remain open.

Independent exact finite annulus checks support C=8 only on
0<=k<=10, 0<=s<=96. They certify that C=6 already fails at k=5,s=46,
where the exact ratio is approximately 6.607568163248772. Decisions
use fractions and rational enclosures at scale 2^64; decimals are
display-only. This is not evidence of a verified all-level constant.

Fresh verification passed at 2026-10-13T15:10:45.976999+00:00 on
pinned Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
All five local modules were freshly compiled sequentially. The eight
new roots use only propext/Quot.sound; no warnings, sorry, native
evaluation, or extra axioms. All 16 prior ordered-drift hashes were
revalidated. New independent checks cover 528384 endpoint clocks,
36876 retained-half comparisons, 64 family members and 12224 persistent
offset cells, 198559 rational annulus cells, and 1067 finite C=8 bounds.
The first replay reached all checks but hit Python's decimal-digit limit
when serializing huge exact sum denominators. Cumulative family sums
were changed to exact rational enclosures, and the full replay passed.
This was a reporting-size issue, not a failed mathematical inequality.

Uncertified exploratory files, NOT inputs to the result:
/tmp/collatz-reversal-average-charge.cpp and its two CSV outputs scan
floating normalized weights through k=20,s=1024. The levelwise maximum
ratio there decreases from 6.607568 at k=5 to about 1.02274 at k=20.
There is no all-level estimate. /tmp/collatz-time-area-samples.py and
its JSON sample 2000 sources at each bit length 20,40,80,160,320,640,1280.
Exact integer trajectories but floating weight sums give mean all-time
per-level energies approximately 3.47,4.32,5.77,7.44,8.54,10.39,10.15;
all samples reached {1,2}, with an explicit two-step geometric tail.
These samples are not a uniform bound, nor a proof about untested sources.
Do not mistake time summability at every cell for an easy substitute:
it would already force equality of the limiting adjacent weights.

The external basin manuscript and quadratic-cylinder-energy manuscript
were browsed again for quantitative coalescence or occupation input.
No newly reviewed claim was replayed or adopted. Zenodo 23003500 and
the GitHub formal-periodic-census directory/README remained inaccessible
through the web tool. The former source's almost-sure inverse-height law
explicitly lacks the expectation/occupation upper bound needed to close
its separate route. Its Haar stationary-density claims concern a
different measure from actual integer trace values.

NEXT: attack the whole-source averaging estimate or signed cancellation.
Do not retry immediate, fixed-block, or cell-by-cell total-future loss
charges: the new all-parameter family rules them out. The ordered part
is already summable. All verification jobs have terminated; no agents,
installations, staging, commits, or credentials were involved.

## 2026-10-13: count-return control and sublinear actual energy

The previous reversal-persistence turn was progress and its fourteen
recorded hashes were revalidated at this turn's start. This turn makes
further progress: a new WRITTEN probability argument bounds repeated
count-gap restarts and gives actual energy E_s=O(s^(4/5))=o(s).
This is not bounded energy, escape exclusion, or a solution of Collatz.
The full goal remains active; no blocked condition has been declared.

Added docs/COUNT-RETURN-CONTROL.md, lean/CountReturnControl.lean,
verify_count_return_control.py, and results/count-return-control.
README and ATTEMPT describe the result and reproduction command.
The twelve kernel roots are arithmetic inputs. The stopping-time,
fractional-moment, finite-set, probability, and real-energy proofs are
WRITTEN, not completely Lean formalized. No external coalescence theorem
was assumed, installed, or replayed, and no novelty claim is made.

The probability law is Haar-uniform binary input, equivalently uniform
complete residue periods. After any exposed prefix, both endpoints are
odd affine functions of the remaining Haar input. Each marginal next
parity is fair; the pair is dependent. Countably partitioning by finite
prefixes gives the same property at an almost-surely finite stopping time.
These are not probabilities uniformly sampling all positive integers.

KERNEL exact unstopped gap accounting: the two next-bit absolute gaps
sum to twice the current absolute gap, plus two exactly when the current
gap is zero and the endpoint parities differ. Thus the normalized
full-period first moment increases by the departure-from-zero probability.
This includes all restarts, unlike the old stopped-gap identity.

WRITTEN uniform first positive count-return tail:
  Pr(tau>H) <= 16 H^(-1/5), for every starting separation D>0.
While counts differ by d>=1, orient Y=3^d X+c. The lower-count endpoint
X is conditionally Haar. Holding for h steps is equivalent to
  (3^d-1)X+c == 0 mod 2^h.
If v=nu_2(3^d-1), this event has probability <=min(1,2^(v-h)).
KERNEL 0<3^d-1<2^(2d), so v<=2d-1. The expected clock until the next
active gap step is <=v+2<=2d+1, uniformly in c. The active gap is a
simple symmetric walk absorbed at zero. Up to m active steps it has
physical expected clock <=3(m+1)^2 and survival <=2/sqrt(m+1).
Markov with m=floor(H^(2/5)) yields the displayed tail and proves the
first return is finite almost surely. An initial even separation returns
after one step; an odd one departs to absolute gap one.

WRITTEN stopped moment, with all stopping justified rather than inferred
from fixed-time bounds: U^t(X)=lambda_t X+B_t,
lambda_t=3^a/2^t, B_(t+1)=m_t B_t+epsilon_t/2. Marginal parities are
independent fair bits. At alpha=1/2, r_alpha<31/32 gives E B_t^alpha<=16.
For beta=1/16, Holder on dyadic events 2^(j-1)<tau<=2^j gives
E[B_tau^beta; event] <=64*2^(-j/20). The tau=1 contribution is <=2;
sum 2^(-j/20)<50, so E B_tau^beta<=3202 for either endpoint, uniformly
in D. The nonnegative supermartingale lambda_t^beta and optional stopping
give E lambda_tau^beta<=r_beta<509/512. At equal counts the slopes agree,
so the new separation D' satisfies the WRITTEN drift inequality
  E[(D')^(1/16) | D] <= (509/512) D^(1/16)+6404.
No independence between the two corrections is used.

WRITTEN finite expected number of count-return cycles:
take V(D)=D^(1/16), R=1093120^16<2^336. Outside D<=R, the drift is
at most -1, so expected return cycles to that finite set are <=V(D).
KERNEL prescribed descent transitions: for even D choose both even to
get D/2. For odd D choose the lower endpoint even to obtain count gap one
and c=(3D+1)/2; keep choosing both even until c is odd, then choose the
lower-count endpoint odd. This first count return has D'=(c-1)/2<=
(3D-1)/4. Thus prescribed returns decrease separation by factor <=3/4.
From D<=R, 1344 returns suffice for fusion, using <=338 bits per return.
The success probability is >=2^(-454272). After an attempt, expected
V is <2186070. Including the next visit to D<=R, each attempt has
expected length <=2187414 return cycles. Conditional success is uniformly
positive, so from adjacent starts the expected number N of return cycles
until balanced fusion is bounded by
  C_star = 2187414 * 2^454272.
This enormous explicit constant is finite; no numerical optimization is
claimed. The integer comparisons for all constants are kernel checked.

WRITTEN consequences:
  E|a_t(x)-a_t(x+1)| <= C_star for every complete-period depth t;
  1-p_H <= 21*C_star*H^(-1/5).
For the latter, E min(tau,H)<=21H^(4/5) uniformly at each return. Whether
cycle j is needed is determined before it starts. Conditional expectation
and Tonelli therefore bound E sum_(j<=N) min(tau_j,H) by
21*C_star*H^(4/5); on T>H this sum is >=H. This avoids any independence
assumption about return times or the number of returns. Conditioning on
either first parity doubles these bounds. The existing H^(-1/2) lower
bound and infinite physical mean coalescence clock are compatible.

Apply the old KERNEL actual-annulus cap e_(s,k)<=q_(k+1), where
q_H=(1-p_H^even)/2, plus its WRITTEN geometric tail. For
J(s)=ceil(121s/50), the new WRITTEN actual energy bound is
  E_s <= (105/4)*C_star*J(s)^(4/5)+23/4.
Thus E_s=o(s), without adopting any new external result. The old
0.542s+6 bound remains much better at practical offsets because C_star
is huge. Neither estimate supplies a bounded-energy subsequence.

Fresh verification passed at 2026-10-13T15:49:07.064642+00:00 using
pinned Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Four local modules were freshly compiled sequentially. All twelve new
roots use standard axioms only; no warnings, sorry, added axioms, or
native evaluation. The sixteen energy-cap and fourteen reversal-persistence
hashes were revalidated. No previous source or manifest was rewritten.

Independent exact checks: 131056 actual pair residue paths, 208 complete
state distributions for initial separations 1..16 through depth 12,
25 exact raw-gap recurrences through depth 24, 216189 state nodes,
270072 holding-prefix/congruence comparisons, 1320 exact congruence counts,
and actual balanced-fusion witnesses for every separation 1..8192. Those
witnesses use 173305 prescribed bits and 86026 strictly descending return
cycles in total; maximum witness clock 33 and return count 19. They were
recomputed as actual integer orbits, not only as offset-state transitions.
The full adjacent depth-24 law has raw gap mass 32206350, restart mass
421301, and balanced mass 6966495 over denominator 16777216. Finite checks
do not substitute for the all-depth probability proof.

Uncertified exploration retained in /tmp/collatz-full-gap-moments.json
(initial even branch, state aggregation through 29 further clocks) and
/tmp/collatz-full-gap-samples.json (5000 random state paths, seed
2026101302, through 32768 clocks). The samples suggested bounded mean
restart count and motivated the fractional-moment argument; neither file
is an input to the new theorem or verification record.

NEXT: use the uniform FULL count-gap moment and return-separation moment
to control the actual weighted reversal contribution, or its signed
cancellation, across source intervals. Do not treat the old stopped-gap
mean-one identity as if it included restarts. Optimizing the unweighted
coalescence exponent alone cannot establish bounded energy: the earlier
cap-plus-tail obstruction still applies. Full escape and cycle exclusion
remain open. All checks are terminal; no agents, staging, commits,
installations, credentials, or other Git writes were used.

## 2026-10-13: actual-annulus logarithmic height coupling and return transport

The preceding count-return turn was progress; its fourteen recorded
hashes were revalidated before use. This turn is progress as well: it
transfers the full count-gap control to actual real endpoint heights,
adds a cumulative return-separation budget, and identifies the exact
arithmetic-progression factor in a prospective weighted-energy transfer.
The full Collatz goal remains active and unresolved.

Added docs/ANNULUS-HEIGHT-COUPLING.md, lean/AnnulusHeightCoupling.lean,
verify_annulus_height_coupling.py, and results/annulus-height-coupling.
README and ATTEMPT link the result and reproduction command. Twelve
new kernel roots cover integer height and count identities. Logarithm,
threshold, probability, and cumulative-return consequences are WRITTEN.
No new external theorem or package was used.

Let t>=1, N=2^t, m=N+2r for 0<=r<N/2, X=U^t(m), Y=U^t(m+1),
and a,b their odd counts. These are actual even/odd refinement pairs
at source level k=t-1 and offset zero, not arbitrary later clocks.
Set u=X/3^a, v=Y/3^b. The KERNEL normalized-height comparison gives,
after WRITTEN division,
  mean |u-v| <= (2/3)^t,   u,v>=1.
It uses the earlier exact correction moment
2*sum_(n<N)Q_t(n)+6^t=8^t. The checked integer form is
  2^(t+1)*sum_(r<N/2)|h_t(N+2r+1)-h_t(N+2r)| <= 8^t,
where h_t(n)=3^(t-a_t(n))*U^t(n). Height lifts add the same 3^t*q
to both scaled endpoints, so the gap transports exactly to the annulus.
The individual difference is bounded by the two nonnegative affine
corrections plus the source increment; the correction moment cancels
the remaining source-increment term in the complete even/odd sum.

WRITTEN log comparison, because u,v>=1:
  mean |log(Y/X)-(b-a)*log(3)| <= (2/3)^t.
The earlier full-gap bound conditioned on even input yields
  mean |log(Y/X)| <= 2*C_star*log(3)+(2/3)^t.
Equivalently, integrate over all logarithmic height thresholds z the
probability that exp(z) lies between X and Y; that total disagreement
has the same uniform bound. This gives an actual height-coupling budget.
It does not claim future weight is a monotone function of height.

KERNEL signed count mean is exactly one: mean(b-a)=1 on every such
actual annulus. Hence WRITTEN
  |mean log(Y/X)-log(3)| <= (2/3)^t.
Meanwhile the earlier written coalescence rate gives probability
log(Y/X)!=0 <=42*C_star*t^(-1/5), tending to zero. These logarithmic
differences are therefore NOT uniformly integrable, even though their
first absolute moment is bounded. For every 0<theta<1, Holder gives
mean |log(Y/X)|^theta=O(t^(-(1-theta)/5)). Do not replace the first
moment bound by first-mean convergence; its signed limit is log(3).
None of this lower-bounds actual refinement energy.

Additional WRITTEN return budget under the Haar binary law: let D_j
be the separation at count-return cycle boundaries, D_0=1, with N
cycles until fusion. Applying the earlier drift with absorption at zero
and telescoping deterministic truncations gives
  E sum_(j<N) D_j^(1/16) <= (512/3)*(1+6404*C_star).
Also log(1+D)<=16D^(1/16), so the total expected logarithmic separation
cost over all these returns is finite. This is NOT asserted for a
finite uniform integer interval followed indefinitely past the end of
its source bits. The distinction between those laws remains essential.

Exact return transport: if r,r+1 first have equal counts a at clock tau
and endpoints x0,y0, then for every q>=0 their lifted endpoints are
  X(q)=3^a*q+x0, Y(q)=3^a*q+y0.
With lambda=3^a/2^tau and f_h(n)=3^a_h/(2^h U^h(n)), the difference
at clock tau+h is lambda*(f_h(X(q))-f_h(Y(q))). For source annulus
[A,2A), A=2^K,K>=tau, a fixed even prefix has q=Q..2Q-1, Q=A/2^tau.
Put M=3^a Q=lambda*A. Its normalized squared contribution is
  lambda*M*sum_(q=Q..2Q-1) G_h(3^a*q+x0)^2,
where G_h(x)=f_h(x)-f_h(x+y0-x0).
The endpoint sample is one progression of spacing 3^a inside an interval
of length M. To recover the binary branch factor 2^(-tau) by interval
averaging requires paying for that spacing. Trivial inclusion instead
retains lambda, larger by 3^a. The note gives an explicit unproved
progression-versus-interval inequality, while also warning that this
inequality alone would not settle the other transport and tail issues.

An independent exact finite witness shows substantial progression bias.
For tau=10,r=200,a=4, first-return endpoints are 17,16. At Q=1 the
progression samples 98,97, with containing interval 98<=x<179. At
continuation clock h=128,
  81*(f_128(98)-f_128(97))^2 /
     sum_(x=98..178)(f_128(x)-f_128(x-1))^2
  =10453976883/926254009 >11.
All 82 sources 97..178 are checked to lie in {1,2} by this clock. Thus
even a factor of eleven fails for this finite progression comparison.
It does not exclude every possible uniform constant, and it is NOT the
earlier, different whole-annulus parent-loss inequality with tested C=8.

Fresh verification passed at 2026-10-13T16:27:34.956994+00:00 on
pinned Lean 4.33.1, commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Five local modules were built
sequentially; the twelve new roots use standard axioms only, without
warnings, sorry, extra axioms, or native computation. The previous
count-return record's fourteen hashes were checked without modifying it.
Independent exact checks cover 524287 actual even-annulus pairs through
clock 19, 284 quotient lifts, nineteen full mass/count identities,
5540 first-return prefix-tree edges and 245 first-return prefixes,
960 exact lifted weight factorizations, 384 progression-energy transports,
and the 82 cycle endpoints in the finite bias example. Floating logarithm
table columns are diagnostic only and make no verification decisions.

Exploratory /tmp/collatz-return-progression-late-ratios.json computes
late-even-clock ratios for 64 nonfused prefixes using known-basin arrival
grades. Its largest observed ratio motivated the independently replayed
h=128 example above; the exploratory file is not a proof input. No claim
of an all-prefix progression bound is made.

NEXT: control the actual weighted progression averages, possibly after
aggregating several returned residues, using the available total return
cost. The bounded logarithmic height coupling covers the source-bit
boundary only and cannot by itself propagate to arbitrary later clocks.
Do not silently turn a ternary progression into an interval average or
replace bounded first moments by uniform integrability. The actual
energy bound remains O(s^(4/5)); bounded energy, escape exclusion, and
additional-cycle exclusion remain open. All jobs are terminal; no agents,
installations, credentials, staging, commits, or other Git writes occurred.

## 2026-10-13: square-root count-return clock and the remaining sampling gap

The preceding actual-annulus height-coupling turn was progress, and its
fifteen hashes were authenticated. This turn is progress too: it improves
the WRITTEN clock and energy exponents, strengthens the return-separation
moment range, and gives an all-parameter obstruction to a raw image-column
bound. Collatz remains unresolved, and the full goal remains active.
No unchanged blocker was declared.

Added docs/COUNT-RETURN-CLOCK.md, lean/CountReturnClock.lean,
verify_count_return_clock.py, and results/count-return-clock. README and
ATTEMPT include the result and reproduction command. Fifteen new kernel
roots are arithmetic inputs; the probability, real-energy, moment, and
raw image-density deductions are WRITTEN. The prior source files and
verification records were authenticated without modification.

WRITTEN uniform first positive count-return tail, for every separation D>0:
  Pr(tau>H) <=7/sqrt(H), H>=1.
Even D has tau=1. For odd D, the first step gives absolute count gap one.
At a nonzero gap d, orient Y=3^d X+c with X conditionally Haar. The prior
congruence gives expected wait to the next active step <=v(d)+2, uniformly
in c. The exact valuation is v(d)=1 for odd d and 2+nu_2(d) for even d.
KERNEL cofactors prove 3^u=3 mod8 for odd u, then
3^(2^(j+1)u)-1=2^(j+3)*q with q odd, and nondivisibility by the next power.
Decomposition of d and the valuation interpretation are written.

Count multiples of powers of two to get
  B(n)=sum_(d=1..n) nu_2(d)=sum_(r>=1) floor(n/2^r)<=n,
  C(n)=sum_(d=1..n)(v(d)+2)=3n+floor(n/2)+B(n), 2C(n)<=9n.
The repeated-halving bound and integer cost bound are kernel checked;
the finite double-sum interpretation is written.

Stop the embedded active simple symmetric walk, starting at one, when
it hits 0 or K. Its upper-exit probability is 1/K, and expected visits
to d before exit are G(1,d)=2(K-d)/K<=2, 1<=d<K. The kernel checks the
cross-multiplied finite Green equations, boundaries, and cap. The finite
walk interpretation and uniqueness are written. Conditioning before
each holding wait and using Tonelli gives, including the initial step,
  E sigma_K <=1+sum_d G(1,d)(v(d)+2)<=1+2C(K-1)<=9K-8.
No independence of holding times and subsequent exit events is assumed.
Then Pr(tau>H)<=1/K+(9K-8)/H. Set K=floor(sqrt(H)/3)+1 to obtain
7/sqrt(H). This replaces the earlier, weaker H^(-1/5) bound without
changing that prior authenticated proof or its constants.

WRITTEN consequences using the existing C_star=2187414*2^454272:
  E min(tau,H)<=14sqrt(H),
  Pr(balanced fusion clock T>H)<=14*C_star/sqrt(H).
Conditioning on either first input parity doubles the latter bound.
Predictable cycle gating and the existing E N<=C_star justify the sum
of truncated waits; no independent-cycle assumption is used. The old
central-binomial lower bound has the same H^(-1/2) order. Infinite mean
physical coalescence time is still consistent with these estimates.

With the existing actual-annulus cap and J(s)=ceil(121s/50),
  E_s <=28*C_star*sqrt(J(s))+23/4 =O(sqrt(s)).
The old 0.542s+6 bound still has a much smaller practical constant. The
coalescence-cap-plus-tail certificate now has matching square-root upper
and lower orders. This is NOT a square-root lower bound for actual E_s.
Further improvement to bounded actual energy needs the weights or signed
cancellation, not a better power in unweighted coalescence alone.

WRITTEN stronger return-separation budget: for every 0<beta<1/3,
  E sum_(j<N) D_j^beta <infinity.
Choose 3beta<alpha<1. Fixed-time alpha moments of the affine correction
B_t are bounded by M_alpha=2^(-alpha-1)/(1-r_alpha), r_alpha<1. On a
dyadic stopping block, Holder plus the new return tail gives decay
2^(-j(1-3beta/alpha)/2). Thus E B_tau^beta<=B_beta<infinity uniformly
in starting separation, and optional stopping gives
E lambda_tau^beta<=r_beta<1. Consequently
  E[(D')^beta|D]<=r_beta D^beta+2B_beta,
  E sum_(j<N) D_j^beta <=(1+2B_beta*C_star)/(1-r_beta).
No endpoint result at beta=1/3 is proved, and this budget is under the
Haar binary law, not indefinite continuation of a finite integer interval.

WRITTEN raw image-coefficient obstruction, independently checked on
finite family members: choose v_m odd in 1..127 with
3^m v_m=125 mod128; r_m=2^(m+1)v_m-2; tau=m+8; a=m+5. Parent parity
word is 0, then m ones, then 0011111; child word is 1, then m ones,
then 0110110. After the initial and common-odd steps, X=128z+124,
Y=384z+374. The seven-step suffix returns first to equal counts at
endpoints 243z+242 and 243z+238. Their separation is four, while
  lambda=3^a/2^tau=(243/256)*(3/2)^m ->infinity.
The larger base endpoint is (3^(m+5)*v_m+601)/128. This family is not
among the fifteen new Lean roots; its all-parameter proof is written.

For nonfused even first-return prefixes, the raw ternary density
K_H(z)=sum_(tau<=H)lambda*1_(z=x0 mod3^a) has Haar integral
sum2^(-tau)<=1/2 by prefix freeness. Its increasing limit is integrable.
But the displayed family makes its essential supremum unbounded, and
also makes the raw positive-integer columns unbounded using the q=1
annulus lifts. A simple constant column bound therefore cannot repair
the earlier progression transfer. This does NOT disprove a bound for
actual weighted gradients, which can offset a large coefficient.

Fresh verification passed at 2026-10-13T16:57:55.756923+00:00, pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. One new
standalone module was freshly built, fifteen roots use standard axioms
only, and there were no warnings, admitted proofs, or native evaluation.
The prior count-return, energy-cap, and height-coupling records had
14, 16, and 15 hashes authenticated respectively; their builds were
reused rather than repeated.

Independent exact finite replay: 8192 coefficient valuations, 352
structured dyadic odd cofactors, 65536 valuation/cost mass identities,
197376 holding congruence counts with 16448 exact wait expectations,
384 rational finite-walk systems, 14012 Green equations, 132 stopped
clock envelopes, 98304 actual stopped residue paths in 24 full-period
laws, 65536 exact squared horizon comparisons, and 516 actual lifts
of the expanding return family. No floating decisions were used.

Exploration before the new argument: /tmp/collatz-return-image-columns.json
scanned raw columns through first-return depth 22, and
/tmp/collatz-return-max-slope.json found the displayed family's pattern
through depth 24. Those exploratory float tables are not proof inputs;
the family was separately replayed using exact integers. A web review of
https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/main/paper/tao-basin-densities.tex
looked at the external masked quadratic-cylinder energy criterion. Its
E'_K uses canonical inverse-word densities at integer targets, not this
project's dyadic E_s. No bridge between the energies, new external theorem,
or external replay was adopted. Sublinear bounds on our E_s do not satisfy
that other criterion automatically.

NEXT: use the strengthened return-separation budget with the actual
weighted progression samples or signed cancellation. Raw image columns
cannot have a uniform constant bound; ternary Haar integrability does
not control positive-integer trace samples. The coalescence-only energy
certificate already has its square-root growth order, so do not try to
obtain bounded energy merely by optimizing its constants or tail power.
Bounded actual energy, full escape exclusion, and additional-cycle
exclusion remain open. All jobs have terminated. No agents, installations,
credentials, staging, commits, or other Git writes were used.

## 2026-10-13: return-image logarithmic moments and finite integer sampling

The previous square-root-clock turn was progress; its eleven recorded
hashes were revalidated at this turn's start. This turn is progress too:
it proves a WRITTEN logarithmic-moment bound for return-image densities
and transfers its truncated version to finite integer intervals. This
provides positive sampling control after the raw coefficient obstruction.
It does not settle the pairing with actual future gradients. The full
Collatz goal remains active and unresolved; no blocked condition applies.

Added docs/RETURN-IMAGE-BOUNDS.md, lean/ReturnImageBounds.lean,
verify_return_image_bounds.py, and results/return-image-bounds. README
and ATTEMPT include the result and reproduction. Twelve kernel roots
supply arithmetic. Integration, convexity, logarithms, Holder estimates,
and all infinite probability consequences remain WRITTEN.

Use nonfused first positive count-return prefixes i for adjacent even
sources, with clock tau_i, even residue r_i, common count a_i, endpoints
x_i,y_i, and separation D_i=|x_i-y_i|>0. Let p_i=2^(-tau_i), the
UNCONDITIONAL binary prefix mass, so sum p_i<=1/2. Put
  lambda_i=3^a_i/2^tau_i,
  F_i(z)=3^a_i * 1_(z=x_i mod3^a_i),
  K_beta(z)=sum_i p_i D_i^beta F_i(z).
F_i has ternary additive Haar integral one. M_beta=integral K_beta is
finite for 0<=beta<1/3 by the prior written return-separation moment.
K_(beta,H) retains only tau_i<=H. The density is periodic for every finite
H and includes all integer representatives of each cylinder; requiring
an additional allowed source quotient only reduces its positive columns.

WRITTEN joint first-return moment:
  sum_i p_i D_i^beta (1+tau_i)^alpha <infinity
whenever beta>=0, alpha>0, and 3beta+2alpha<1. The clock tail gives
E(1+tau)^q<infinity for q<1/2. For beta>0 choose
beta/(1-2alpha)<beta'<1/3, then apply Holder using the beta' separation
moment and q=alpha beta'/(beta'-beta)<1/2. No independence is assumed.
For beta=0 use the clock moment alone. Also
  ||K_beta-K_(beta,H)||_1 <=C_(beta,eta) H^(-eta)
for every 0<eta<(1-3beta)/2; beta=0 permits eta=1/2 directly.

WRITTEN logarithmic moment: Phi_alpha(t)=t(log(1+t))^alpha is convex
for alpha>0. With Mbar_beta=max(1,M_beta), apply finite-mixture Jensen
to weights p_iD_i^beta/Mbar_beta and add unused weight at zero, then use
monotone convergence. The result is
  integral K_beta [log(1+K_beta/Mbar_beta)]^alpha <=A_(beta,alpha),
  A_(beta,alpha)=(log3)^alpha sum_i p_iD_i^beta(1+tau_i)^alpha<infinity.
Thus K_beta is in L(log L)^alpha for 3beta+2alpha<1. This is NOT an
L^p bound for p>1 or an essential-supremum bound.

The moment gives an explicit modulus of absolute continuity on a Haar
set A of measure delta>0:
  integral_A K_beta <=Mbar_beta sqrt(delta)
     + A_(beta,alpha)/[log(1+delta^(-1/2))]^alpha.
Ternary cylinder averaging P_L fixes each F_i with a_i<=L. Since
otherwise tau_i>L, its L1 contraction and the truncation tail give
  ||K_beta-P_L K_beta||_1<=2C_(beta,eta)L^(-eta).
These are ternary Haar assertions; the finite-integer result below is
separate. Do not confuse this uniformly integrable image-density family
with the non-uniformly-integrable endpoint log-height differences from
the earlier annulus note. They have different values and sampling laws.

KERNEL cubic child identity: 3^a_(t+1)(r)+3^a_(t+1)(r+2^t)=4*3^a_t(r),
and complete-period cubic mass is 4^t. Parent parity words give a binary
prefix tree, because each source-prefix split has opposite new endpoint
parities. Giving its even/odd branches tilted weights 1/4 and 3/4, the
prefix-free stopped mass satisfies sum_i 3^a_i/4^tau_i<=1. Thus
  sum_(tau_i<=H) lambda_i<=2^H.
The abstract pruned-tree integer inequalities and cubic identities are
kernel checked; their probability/word interpretation is written.

KERNEL endpoint comparison: orbit_t(r)<2*3^a_t(r) for r<2^t, via the
previous shifted retention bound. For the equal-count pair this gives
D_i<2*3^a_i. Therefore, in WRITTEN real powers,
  sum_(tau_i<=H)lambda_i D_i^beta<=2^beta(2*3^beta)^H.
The kernel also checks an integer floor counter's discrepancy
|q*count-M|<q. Its identification with the number of representatives of
one residue in an interval is elementary written counting, independently
replayed by direct enumeration.

For any interval I of M>=1 nonnegative integers, WRITTEN division and
summation give the actual finite-integer bound
  |mean_I K_(beta,H)-sum_(tau_i<=H)p_iD_i^beta|
       <=2^beta(2*3^beta)^H/M.
Applying the pointwise convex-mixture bound before counting gives
  mean_I K_(beta,H) [log(1+K_(beta,H)/Mbar_beta)]^alpha
       <=A_(beta,alpha)
          +2^beta[(H+1)log3]^alpha(2*3^beta)^H/M.
For beta=0 and H=floor((1-epsilon)log_2 M), epsilon fixed in (0,1),
these are uniform logarithmic moments on the actual finite intervals.
For general beta use H=floor(c log M), c<1/log(2*3^beta). This improves
on a Haar-only mass bound but retains the essential truncation error.
It is invalid to fix M and pass H to infinity in these estimates.

An explicit unweighted version does not use the huge C_star constant:
  integral K_0[log(1+K_0)]^(1/4) <80,
  mean_I K_(0,H)[log(1+K_(0,H))]^(1/4)<82
whenever 2^H(H+1)<=M. This permits H=log_2 M-log_2 log_2 M+O(1).
The associated finite-interval mass above coefficient R is at most
82/[log(1+R)]^(1/4). The exact rational root comparisons give
E(1+tau)^(1/4)<356/5 and (log3)^(1/4)<11/10, so the Haar bound is
<3916/50<80. The logarithm comparison uses the written inequality
exp(4/3)>1+4/3+8/9=29/9>3. Seven exact constant comparisons accompany
the finite verifier; the real steps remain written.

Fresh verification passed at 2026-10-13T17:40:34.195980+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Six modules
were freshly built sequentially; all twelve new roots use standard
axioms only, with no warnings, admitted proofs, or native evaluation.
The prior clock, height, and persistence records had 11, 15, and 14
hashes authenticated respectively without rewriting the prior records.

Independent exact replay: 32767 actual cubic-child/endpoint comparisons,
15 full-period masses, 75562 first-return tree edges, 2494 first-return
prefixes (2478 nonfused) through depth 18, 17 pruned-tree identities,
51 finite integer-power column bounds, 30240 direct interval residue
counts, 12 exact ternary projection comparisons covering 2125764 residue
values, and 160 truncated-density interval comparisons covering 174840
integer values. The finite integer-power checks at powers 1 and 2 test
counting algebra, not infinite separation moments of those powers.
No floating arithmetic was used in the verification decisions.

Exploration only: /tmp/collatz-annulus-charge-scan.rs and its CSV scan
whole-annulus reversal drift/parent-loss ratios through k=18,s=512 using
floating weights and checked u64 orbit arithmetic. The largest observed
ratio remains about 6.607568 at k=5,s=46 (the old exact witness). At k=18
the largest observed ratio is about 1.039756 at s=81. These new larger
ranges are NOT certified C=8 inequalities; the earlier exact certified
rectangle remains k<=10,s<=96. The scan's finite-level energy peaks
near 0.702683 at s=50 through level 18, but does not bound omitted levels.
The process terminated; no job is left running.

External reading used primary sources: Tao's 2020 post
https://terrytao.wordpress.com/2020/01/25/equidistribution-of-syracuse-random-variables-and-density-of-collatz-preimages/
and the recent archimedean almost-boundedness preprint
https://arxiv.org/html/2609.33018v1 . No new external theorem or estimate
was adopted, replayed, or used in the new result. The latter's announced
almost-boundedness conclusion would not itself supply the weighted
progression comparison or full convergence.

NEXT: exploit the new logarithmic-moment control in the actual pairing
with [f_h(x)-f_h(x-D_i)]^2, or find a direct bound for that pairing.
Its continuation clock and endpoint interval depend on the prefix.
Neither Haar L(log L) integrability nor the truncated finite-interval
bound allows replacing it by an interval energy with a fixed constant.
The actual energy bound remains O(sqrt(s)); bounded energy, escape
exclusion, and additional-cycle exclusion remain open. All jobs are
terminal; no agents, package installs, credentials, staging, commits,
or other Git writes occurred.

