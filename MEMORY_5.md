# Collatz project memory — archive part 5 of 8 (2026-10-14 to 2026-10-15)

Archived verbatim from MEMORY.md on 2026-11-21 when the file was split
for size. Contents: the return-ladder handoff: the top-of-file memory as it stood on 2026-10-15, before the October 21-26 work.
Original MEMORY.md lines 5978-7411.

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_4.md](MEMORY_4.md). Newer part: [MEMORY_6.md](MEMORY_6.md).

---

The preceding return-ladder handoff (2026-10-15):

Thirty-one new kernel roots determine bounded-even inverse minima at
repeated actual visits to 20 modulo 27, and prove arbitrarily long finite
windows where every fixed inverse budget is ineffective. The broader
ancestry, cap/residual and cycle gaps remain. Full Collatz is unresolved.

The latest note is docs/MINIMUM-RETURN-LADDER.md, with
lean/MinimumReturnLadder.lean, verify_minimum_return_ladder.py, and
results/minimum-return-ladder/.

ACTUAL RETURN PREFIXES, KERNEL:
For odd R>=3, n_R=8^R-5, x_i=9^i*8^(R-i)-5 for 0<=i<=R,
b_i=(3x_i+1)/2=3^(2i+1)*2^(3(R-i)-1)-7 for 0<=i<R.
The shortcut word (OOE)^R gives C^(5i)(n_R)=x_i and prefixMinimum
at clock 5R equal to n_R. Every clock t<5R has residue 20 modulo 27
iff t=5i+2 with 1<=i<R. There are R-1 visits at 7,12,17,...,5R-3.
The underlying block has affine fixed point -5; finite positive lifts
do not give an ordinary positive realization of the infinite word.

EXACT INVERSE MINIMUM, KERNEL:
Backtrack(e,o,b,p) is the inductive relation of all legal inverse
shortcut words, with e even and o odd operations. Kernel ordinary
semantics: C^(e+2o)(p)=b. For 0<=r<=i<R and odd R:
min_{e<=r,o,Backtrack(e,o,b_i,p)} p = x_(i-r).
The universal lower bound and attaining path are both kernel, with
no unformalized finite-word optimization hidden in the statement.
The attaining word has r even, 2r+1 odd inputs; ordinary clock 5r+2.
This minimum equals n_R iff r=i; it exceeds n_R if r<i. Any inverse
path to p<=n_R requires at least i even inputs, regardless of its budget.
For every fixed r,L,B, the kernel chooses odd R=2(r+L+B+3)+1 and n_R>B,
so visits i=r+1..r+L have every r-budget predecessor strictly above n_R.
At r=1, the first visit recovers n_R; all remaining visits are above it.
For r>=2, earlier i<r visits are outside this theorem. Budgets r>i remain
unproved; do not interpret these statements as unrestricted ancestry.

COMPANION MECHANISM, KERNEL:
Start inverse positive p=b_i with negative magnitude m=7. Even inverse
doubles p,m; odd inverse changes p to (2p-1)/3, m to (2m+1)/3. For e<=i:
5<=m<=7*2^e, o<=2e+1, d=2e+1-o,
2^d(m-1)<=4*3^d and 3^o(p+m)=2^(e+o)(b_i+7).
The ternary factor forces companion integrality until o=2i+1. At that
boundary, e=i,m=5,p=n_R; n_R divisible by 3 blocks another odd inverse.
After cancellation, 2^d(p+m)=3^d(x_(i-e)+5).
If d=0, m=5 gives exact equality. Otherwise 3^d/2^d>=3/2 and the kernel
buffer 14*2^e<=8^(e+1)+10 controls the possible negative offset.
The companion uses Nat arithmetic on magnitudes; no negative orbit premise.

AXIOM-FREE EXAMPLES:
R=3: n=507,x1=571,x2=643,b1=857,b2=965; first visits at clocks 7 and 12,
prefix minimum at 15 is 507. At b2, budgets 0,1,2 give minima 643,571,507.
R=5: n=32763,hit4=78725. Arrivals at 1 from 507,857,965,32763 are
35,28,23,160; first-arrival minimality is separately Python checked.
No convergence theorem for every odd R is proved.

VERIFICATION 2026-10-14T22:41:48.423658Z:
28 fresh sequential Lean 4.33.1 builds, 15.927 seconds, 31 roots, 60 hashes;
all 58 prior first-target hashes authenticated. No native finite axiom.
Independent complete sources/targets 1..65536, budgets 0..4:
327680 minima comparisons, 589710 shortcut / 917276 ordinary steps,
1568932 forward minimum visits. Strict improvements by budgets 1,2,3,4:
10922,3033,1130,918. Forward paths stop before the fifth even input;
these are bounded-word minima, not global minima or a convergence interval.
35 actual family prefixes: all odd R=3..65 plus 129,257,1025;
12495 ordinary steps, 7497 shortcut steps, 12530 residue checks,
2534 block endpoints, 2464 target visits, 4928 coordinate checks.
8796 inverse minima; attaining paths use 187032 ordinary / 110460 shortcut steps.
All inverse budgets r<=i for R<=17; larger queries are scoped samples.
Complete companion DFS for all odd R=3..17, all i, all r<=i: 516 queries,
141333 nodes. Four kernel arrival witnesses replayed over 246 ordinary steps.

WRITTEN / NEXT:
The formulas give v3(b_i+7)=2i+1 and v3(4b_i+1)=3. These are written
valuation observations, separately replayed; they explain the boundary of
an external Sodelin valuation-13 ancestor selector, reviewed but not adopted.
GettysburgResearch's catalog was also reviewed only for finite-prefix scope.
No external proof or finite convergence bound enters the new kernel chain.
Next: investigate r>i or quantify useful inverse complexity along an unknown
least orbit; visiting 20 modulo 27 alone with fixed effort is not enough.
All sources vary with R; no divergent source or cycle has been found.
The goal remains active, without an external blocker. No agents or installs.
The user committed preceding work during this turn; preserve HEAD/index.

The preceding first-target milestone (2026-10-15):

Twenty-three new kernel roots constrain odd-block
exits near a least counterexample and prove an exact first-target
obstruction family. A written generalization shows that a hypothetical
least counterexample's first visit to 20 modulo 27 has itself as the
smallest zero/one-even predecessor. A useful later visit is unproved.
The positive-integer Collatz conjecture remains unresolved.

The preceding note is docs/MINIMUM-FIRST-TARGET.md, with
lean/MinimumFirstTarget.lean, verify_minimum_first_target.py, and
results/minimum-first-target/.

HALF-SOURCE COALESCENCE, KERNEL:
For q>0 and 3^k*q=4v+3, put p=2^k*q-1 and n=2p+1.
C^(2k+3)(p)=3v+2=C^(2k+4)(n). The identity holds at k=0;
the least-source application retains k>=1, making p positive.
If n=C^t(A) for a least counterexample A, then n>=2A+1.
Hence a value y<=2A with y=2^K*q-1, q odd, K>=2 must have
3^K*q=3 mod4: exactly one extra even shortcut step at the exit.
No K>=2 assertion for every y in the band, and no return theorem.
Different source clocks coalesce; no equal-time/weight claim.

EXACT FIRST-TARGET FAMILY, KERNEL:
K=6h+3, n_h=5*2^K-1, v_h=(5*3^K+1)/4,
b_h=3v_h-1, T_h=2K+3. Kernel: C^T_h(n_h)=b_h,
prefix minimum n_h, exact shortcut count K+1 odd among K+2 steps,
b_h=20mod27 and every earlier ordinary state avoids that class.
Every all-odd affine predecessor and every predecessor with one
extra even input is >=n_h; the displayed path attains n_h.
Complete zero/one-even word enumeration is a written assembly.
Kernel (h+1)(n_h+1)<=b_h+1 and h<n_h show unbounded relative
first-target heights. Sources vary; no divergent orbit is supplied.

LEAST SOURCE'S FIRST VISIT, WRITTEN GENERALIZATION:
For n+1=2^K*q, q odd, assume K>=2, 3^K*q=3mod4,
n!=2mod3 and n!=4mod9. Its first20mod27 visit is
b=(3^(K+1)*q-1)/4 at ordinary clock2K+3, with prefix minimum n.
The first completed odd pair avoids20mod27 precisely because
n!=4mod9; pairs indexed>=2 are8mod9, intervening odd images1mod3.
The remaining bridge states are1mod3. Since b20mod27, its pure
inverse chain is b,c=(3^K*q-1)/2. Doubling b adds no odd parent;
doubling c gives3^K*q-1 and its full odd-inverse chain ends at n,
because3 does not divide q. All other candidates are larger.
Thus the minimum over ALL zero/one-even inverse words is exactly n.
Existing least_mod4, least_not_two_mod3, least_not_four_mod_nine,
and the new least_initial_exit_constraint imply these hypotheses
for every hypothetical least A. Maximal factorization and the
general first-visit/minimum assembly are WRITTEN, not new kernel
roots. No sufficient-set occurrence theorem is needed for this
first visit. It cannot give a strict smaller-source contradiction.

AXIOM-FREE KERNEL EXAMPLES:
h0:39 first reaches101 atclock9; h1:2559 first reaches73811 at21.
All earlier residues are kernel checked. Arrivals at1 from
39,101,2559,73811 are34,25,115,94, respectively. Python separately
checks first-arrival minimality. No convergence theorem for all h.

VERIFICATION2026-10-14T22:17:16.827471Z:
27 fresh sequential Lean4.33.1 builds,14.570sec,23audited roots,
58hashes; all58 prior mixed-ancestry manifest entries authenticated.
No native finite axiom or new external proof premise.
Independent half-source rectangle:k0..64,q1..256,4160filteredpairs,
561600ordinary steps,8320paired/direct comparisons;16383integer
floor compatibility checks do not instantiate a least counterexample.
Familyh0..256:257prefixes,397065ordinary/198661shortcut steps,
199175inverse candidates,397322prefix residue checks.
Complete first-hit censusn1..65536:670655ordinary steps,5204distinct
targets,36257inverse candidates. Outcomes60949below-source,4551equal,
36reach1 first,0above-source,0unfinished atclock4096.
All65536profile/equality comparisons match; all4551profile paths
match the written clock, endpoint and minimum. The converse profile
characterization is FINITE ONLY. Four arrival witnesses replay268steps.
No unknown global minimum is assigned by these prefix censuses.

NEXT / EXTERNAL CONTEXT:
An ancestry contradiction must use a later useful visit, more inverse
even steps, or further constraints. Near-source exit inheritance alone
does not force enough returns. The old residual/cap and cycle gaps
remain. The Monks et al. primary sufficient-set paper and a public
Sodelin near-return note were reviewed for scope, with links in the
new note. Neither enters the new kernel proof dependencies.
No installations, credentials, agents, staging, or commits were used.
The goal remains active, with no external blocker.

The preceding mixed-ancestry milestone (2026-10-14):

Thirty new kernel roots construct actual one-extra-even predecessor paths whose improvement over the all-odd height barrier is unbounded. Constituent kernel arithmetic gives a reduced-residue criterion; its full optimization and target density 1/6 are written. The required occurrence below a least counterexample remains unproved. Full Collatz is unresolved.

The preceding note is docs/MINIMUM-MIXED-ANCESTRY.md, with
lean/MinimumMixedAncestry.lean, verify_minimum_mixed_ancestry.py, and
results/minimum-mixed-ancestry/.

GENERAL MIXED WORDS, KERNEL:
For a positive valuation word w with length l, sum s and numerator B,
2^s*b=3^l*p+B at odd b is an actual positive odd predecessor path,
using the existing MarkedPreimageAudit inversion. If b=C^t(A) for a
least counterexample A, then p>=A and 2^s*b>=3^l*A+B.
Global minimum splitting retains the finite prefix minimum explicitly.

ONE EXTRA EVEN INPUT, KERNEL:
If k>=2, j>=0, q,v>0 and 3^k*q+1=2^(j+1)*v, put
p=2^k*q-1, b=3^j*v-1. The path has k odd shortcut steps, one
EVEN-input shortcut step, then j odd shortcut steps. Kernel:
C^(2k+1+2j)(p)=b and the minimum of this ordinary prefix is p;
shortcut endpoint b and odd count k+j are checked separately.
m(p)=min(p,m(b)); a global root b makes p a root.
If any ordinary iterate of a least A equals b, A+1<=2^k*q.
The special path 8r+3 -> 9r+4 in five ordinary steps excludes
A=4 mod9 for a least counterexample (kernel).

UNBOUNDED IMPROVEMENT, KERNEL:
Binary lifting constructs a_j<2^j with 15*9^a_j+1 divisible by
2^(j+3). Set K_j=2(a_j+2^j)+1, v_j=(5*3^K_j+1)/2^(j+3),
p_j=5*2^K_j-1, b_j=3^(j+2)*v_j-1, T_j=2K_j+1+2(j+2).
Kernel gives the exact path, prefix minimum, exactly one even input,
p_j+2<2^(K_j+3), j<p_j, and
2^(j+3)(b_j+1)=3^(j+2)(5*3^K_j+1).
If 10h<=j, then h*3^(K_j+3)<=b_j+1. For j>=10 every all-odd
predecessor of b_j is at least p_j+2, whereas the mixed predecessor
is p_j. The existential theorem includes arbitrary source bound and
arbitrary improvement factor. The source varies; no divergent orbit.
WRITTEN: K_j odd implies 3|p_j. Its inverse basin is only a doubling
ray, so this family does not itself give positive branch density.

EXACT FINITE OPTIMIZATION AND WRITTEN DENSITY:
Let s=v3(b+1) and c=2^s*(b+1)/3^s-1, the smallest all-odd
predecessor. Before c, doubling an all-odd inverse point gives no odd
inverse parent (kernel arithmetic). At c write 2c+1=3^k*q with
3 not dividing q. Kernel: 2^k*q-1<c iff k>=2 iff c=4 mod9.
Assembling these statements into the minimum over all words with at
most one even input is WRITTEN, not a formal set-minimum definition.
The improved target set has natural density1/6 by a written disjoint
progression sum: b+1=3^s*q, q=5*2^(-s) mod9. The tail is inside
3^S|(b+1), so finite progression densities pass to the limit.
This is NOT the frequency on an individual orbit.

FINITE KERNEL WITNESSES (AXIOM-FREE):
j=0: p39 -> b152 at ordinary clock11, prefix minimum39; arrivals at
one from39 and152 at34 and23. j=4: K53,
p45035996273704959 -> b551968206708544316592375437 at119,
prefix minimum p, p+2<2^56 and3^56<=b+1. Arrivals at1 are751 and632.
Python also checks first-arrival minimality for all four sources.
All these actual global minima are1, not unknown nontrivial roots.

VERIFICATION2026-10-14T21:57:16.224949Z:
26 fresh sequential Lean4.33.1 builds,12.980sec,30 audited roots,
58 hashes; prerequisite manifests authenticate50,28,14 entries with
possible overlap. No native_decide or new external proof premise.
Independent inverse targets1..65536:98298 branches,10922 strict
improvements,76434 ordinary steps replaying those strict branches.
Independent forward sources1..65536 stop BEFORE a second even input:
196606 shortcut steps,202053 in-range endpoint visits. All131072
minimum comparisons agree, plus65536 residue criteria and17 exact
progression counts. These are bounded-word minima, not global minima
or a convergence interval. Modular lifting through128,13 complete
small exponent periods(8191 residues),11 family prefixes throughindex10
(12767 ordinary steps);7 exceed the all-odd height threshold.
Large-index modular/arithmetic checks do not construct huge sources.
Four kernel arrivals replayed1440 ordinary steps. All jobs terminal.

LIMITATIONS / NEXT:
A written bounded-extra-even envelope remains: if n+1<=2^d,d>=1,
any shortcut endpoint after at most r even inputs has endpoint+1
<=3^[2^r(d-1)+1]. Thus fixed r cannot reach arbitrary heights from a
fixed small source. The new unbounded improvement varies the source.
The actual least-orbit gap is: force an encountered target whose
mixed predecessor lies BELOW A, rather than merely below that target.
The Monks et al. primary paper arxiv1204.3904v2 supplies congruence
reachability and a strongly sufficient20mod27 class inside the improved
set, but no required relative height. Reviewed only for scope, not used
as a new kernel premise. Earlier cap/residual and cycle gaps persist.
No installation, credentials, agents, staging, commits, or Git writes.
The goal remains active, without an external blocker.

The preceding minimum-root predecessor milestone:

The latest note is docs/MINIMUM-ROOT-PREDECESSORS.md, with
lean/MinimumRootPredecessors.lean and verify_minimum_root_predecessors.py.

ACTUAL INVERSE TRANSPORT, KERNEL:
m(n)=min(m_t(n),m(C^t n)).
For k>=0,q>=1, a=2^k*q-1,b=3^k*q-1:
  m_(2k+t)(a)=min(a,m_t(b)); m(a)=min(a,m(b)).
If b is a global minimum root, a is too. A growing finite block alone
does NOT establish this global-root hypothesis.

For a root b=3q+2, p=2q+1 is a root with sigma(p)=b. Every positive
root a with sigma(a)=b has p<=a.
If consecutive roots a_j,a_(j+1)=b of a nonrepeating orbit have p<a_j,
the kernel proves p is absent from the ENTIRE original orbit.
This is an additional branch, not an exponential branching theorem.
Kernel: 3|p iff b=5mod9. Such p has only doubling predecessors
(existing shortcut inverse-basin kernel result and the same ordinary
one-step calculation), hence zero natural density by a written count.
Forcing these roots alone need not add positive basin density.

LEAST COUNTEREXAMPLE RESTRICTIONS:
If A is least and C^s(p)=C^t(A) for positivep, then A<=p (kernel).
Thus if C^t(A)=3^j*q-1, j,q>=1, then A+1<=2^j*q.
For A's attained-root sequence a_k:
  NOT 3^(k+1)|(a_k+1), allk>=0.
If k>=1 and3^k|(a_k+1), kernel suppliesq>0 with
  A=2^k*q-1, a_k=3^k*q-1, C^(2k)(A)=a_k.
In particular2^k|(A+1). This is an attainment witness, not evaluation
of the arbitrary chosen rootClock.
The first successor b is1mod3 or2b=3A+1; strictupper forces1mod3.
For largek with2^k>A+1, even3^k>a_k+1 follows from the old height
bound, so the valuation exclusion must not be overstated as a new
constraint on every arbitrarily late root.

HEIGHT BARRIER, KERNEL:
For q>0, 3^d<=3^j*q implies2^d<=2^j*q.
Hence ifA<2^d andb=3^j*q-1>=3^d-1, ALL such all-odd inverse
ancestors2^j*q-1 are already>=A. Increasingj alone cannot produce
a smaller predecessor at these target heights.
Withdleast such thatA<2^d, threshold3^d is within factor3 of
(A+1)^(log2 3); this real-power comparison is written.
NEXT ANCESTRY WORK: mixed parity inverse words that remain effective
above this height barrier, or a new quantitative branch estimate.

AXIOM-FREE FINITE EXAMPLE:
From27, clocks26and44 give155and167. Withterminalclock64,
suffix minima atclocks26and27 are155and167. Parent111->334->167
is below155 and absent fromall65prefix states;111isdivisible3.
These are finite suffix minima, NOT global roots.
Kernel arrivals at1:155at85,167at67,111at69. Python independently
checks first-arrival minimality. Allthreeglobalminimaare1.

VERIFICATION2026-10-14T21:38:59.046171Z:23fresh sequential
Lean4.33.1 builds10.929sec,21audited roots,50hashes,48prior hashes
authenticated. Doc-only review21:40:02.127598Z changes no tested code,
logs, or replay hashes. All computation certificates are kernel,
not native_decide; no new external proof premise.
Python:4243odd-block sourcepairs,33944finite transportchecks,
10428conditional finite ancestor cases; source paths422592steps,
target suffixes271552steps,75520independent initialshortcutpairs.
8192complete source prefixes throughclock128orfirst1:636520steps,
49152independent suffix-record comparisons,56014parentchecks.
3368off-path parent instances,235distincttriples;2118instances
have3-divisible parents,1250units. Not asymptotic density samples.
49532saturationchecks,49536next-power exclusions,41538height-barrier
comparisons are arithmetic only. Three kernel witnesses replayed221steps.

ROUTES RECHECKED:
The previous all-root count is broader than per-orbit packing, but its
exponentlog2(29/15) is weaker than the old per-orbit entropy exponent
H2(log3 2). Its root-index corollary is NOT the strongest known inrepo.
Polynomial target counts do not give sublinear-in-K masked energy at
targetcutoff3^K. The small-seed forward-orbit term stays uncontrolled.
Earlier branch-density flow already allows positive summable increments.
The Tavares arxiv2608.27617v1 primary page still leavesstar3/Conjecture2
open; no claim from it was adopted. The external two-coordinate clone
remainscleanata7275d5a73814d3d9a400c6fe6577de9542b03a3, read-only.
No fresh external Lean replay or mathematical dependency was added.

The preceding minimum-root and cap-budget milestone:

The preceding note is docs/MINIMUM-ROOT-SPINE.md, with
lean/MinimumRootSpine.lean and verify_minimum_root_spine.py.

ACTUAL GLOBAL STRUCTURE, ALL KERNEL:
m(n)=min(n,m(Cn)); m(2n)=m(n);
m(2n+1)=min(2n+1,m(3n+2)).
A minimum root is a positive a with m(a)=a, equivalently no forward
descent below a. It need not be periodic. For sigma(a)=m(Ca),
a<=sigma(a), m(sigma(a))=sigma(a), 2sigma(a)<=3a+1, and 3 does not
divide sigma(a). Equality sigma(a)=a iff a has a positive-time return.

Set a0=m(n), a_(k+1)=sigma(a_k). Each root is attained on the original
orbit at an explicitly defined strictly increasing ordinary clock.
For a positive orbit with no eventual repetition,
  m(n)+4k<=a_k; 2^k(a_k+1)<=3^k(m(n)+1).
All roots >1 have residues7,11,15mod16; successors also avoid3,
giving residues7,11,23,31,43,47mod48. Do NOT apply the distinct least-
counterexample backward restrictions to all later roots.
No upper bound on the ordinary attainment clocks is supplied.

GLOBAL CAP CRITERION:
Delta(n)=m(Cn)-m(n)>=0; Delta(2n)=0.
Delta(n)>0 iff m(n)=n and n has no positive-time return.
This condition also allows a transient root before a hypothetical
larger cycle; positive cap is not a divergence certificate.
A_T(n)=sum_(t<T)Delta(C^t n)=m(C^T n)-m(n), and
  (exists B forall T A_T(n)<=B) iff n eventually repeats.
The same equivalence holds with bounded tail minima. Convergent
positive sources have all global caps zero.
Bounded caps universally are NOT proved, and would still leave
nontrivial cycles to exclude.

FINITE/GLOBAL DISTINCTION:
With terminal horizonT, finite suffix minima u_j=min_(j<=i<=T)C^i n
give total finite caps=C^T n-m_T(n), not the global identity.
Kernel: source1 has finite cap totals0,3,1 atT=3q,3q+1,3q+2 for everyq,
although its global total is always0. Fixed-edge caps settle to0 but
the moving finite sum oscillates.

ALL-ROOT POPULATION:
R_k counts actual roots in(2^k,2^(k+1)], r=29/15.
Kernel R_k<=2*r^(k+1)+(k+1)/2; same for finite no-descent counts at
anyT>=2(k+1), and actualR<=prefixR.
S_K=sum_(k<K)R_k/2^k and
E_K=116*(29/30)^K+(K+2)/2^K satisfy S_K+E_K<=118, E_K>=0.
Written comparison/limit: sum_(a>=1,m(a)=a)1/a<=119 including1.
Written count growth O(N^alpha), alpha=log2(29/15)<1, gives
a_k>=c*(k+1)^(1/alpha) for any nonrepeating root sequence.
This is still compatible with infinite sparse roots and exponential
upper growth; it is not a subunit minimum-tail mean.

Verification2026-10-14T21:10:53.643080Z:22 fresh sequential Lean4.33.1
builds10.470sec,52 audited roots,48 hashes,47 prior population hashes
authenticated. Doc-only review21:12:44.418201Z preserves all tested
code/log/replay hashes. No native finite axiom or new external input.
Python:65535complete shell sources2..65536,1966082ordinary steps and
65535independent exact-clock comparisons;65626finite cap telescopes,
1970655cap edges including90extra prefixes and a source1example.
Separate4096sources1..4096 all reach1 in307751ordinary steps, with
independent shortcut paths and320039witnessed zero-global-cap edges.
257consecutive envelope checks plus3large indices through4096 are
arithmetic only. Finite unfinished orbits are never assigned global minima.

NEXT: an independently useful actual residual or cap upper bound is
still missing. Sparse-root counting alone does not bound the sizes of
the basins feeding those roots. Investigate arithmetic beyond these
necessary root conditions, with both nonrepeating orbits and nontrivial
cycles still open. The full Collatz goal remains active, no blocker.

The preceding population-majorant milestone:

The preceding note is docs/MINIMUM-POPULATION-MAJORANT.md, with
lean/MinimumPopulationMajorant.lean and
verify_minimum_population_majorant.py.

NEW UNCONDITIONAL KERNEL BOUNDS:
Let r=29/15, k=floor(log2 N), and T>=2k. For every H and positive N,
  G_H(N)<=F_(H,T)(N)<=2*r^k+k/2.
At N=2^k, the sharper bound is r^k+k/4.
These apply to actual global minima, without assuming convergence.
The real power/sublinearity consequence is written; all displayed
rational inequalities and population assembly are kernel theorems.

PROOF: for shortcut odd-count a_k(n), define the integer word weight
W_k(n)=85^(k-a_k(n))*147^a_k(n), Q=120^k, M=2^k.
The exact numerator B_k satisfies M*U^k(n)=3^a*n+B_k(n).
Kernel: 3^a*Q^2<=M*W^2, W is M-periodic, and
  sum_(0<=n<M) W_k(n)=232^k.
The last-bit parity flip pairs children with weight sum232*W.
The reused binary-image theorem gives
  4*sum_(0<=n<M) B_k(n)=k*M^2,
so the mean rational affine correction B_k/M is exactly k/4.
The pointwise bound, with the actual correction retained, is
  M*Q*m_T(n)<=M*n*W_k(n)+Q*B_k(n).
Positive ranges1..M have the same mass as0..M-1. For N<=2M,
  2*Q*tailSum_(H,T)(N)<=4*N*232^k+Q*k*M.
At N=M the sharper left coefficient4 replaces2. This proves the
rational population bounds. No uncomputed global minimum is assigned
by finite replay; m<=m_T transfers the kernel upper bound directly.

Since V(N)>=r^k and (k+2)*120^k<=2*232^k, the kernel now proves
  0<=G_H(N)<=3V(N), also at N=0,
and the same upper majorant for all T>=2floor(log2 N).
Thus the prior adaptiveMean(H,L,N) majorant is unconditional as well.
The finite actual-global residual truncation and absolute-tail bounds,
and the adaptive occupation lower bound, no longer have an extra
population-majorant hypothesis. The infinite Green representation
still uses the written monotone/L1 assembly, not formal measure theory.
The least-counterexample residual diagnostic still requires an
independently small positive-residual majorant eta; that is NOT proved.

Final verification2026-10-14T20:49:42.733776Z:21 fresh sequential
Lean4.33.1 builds9.643sec,36 roots,47 hashes. Authenticated28 prior
critical-clock hashes and26 binary-image hashes (possibly overlapping).
Exact period enumeration:131071 residue/depth pairs,1966082shortcut
steps,17 weight masses and17 correction masses with17 binomial checks.
Pointwise majorant:196590 source/depth pairs,2883468shortcut steps.
Complete positive sources1..65536 through ordinary clock32:
2097152steps in EACH traversal order,1114112 matching prefix minima.
For H=0,1,16,64:262144 population bounds and262144 gauge comparisons,
68 sharper dyadic bounds. Separate adaptive PREFIX Green checks:
216 forward/backward depth comparisons and576 absolute-tail windows.
261 large-index scale/correction tests through4096 are arithmetic only.
No native finite axiom or new external mathematical premise.

Web review checked Tao's primary paper, arxiv1909.03562v5, theorem1.3
and remark1.4. Its almost-everywhere logarithmic-density statement
does not give the required uniform linear-tail bound; it is cited for
context only, not imported into any new proof. No novelty claim.

NEXT: seek actual signed/positive residual control strong enough for
the subunit budget, or exploit additional orbit arithmetic beyond a
single complete parity period. Improving this sublinear power bound
alone does not force the normalized mean below1 uniformly in N.
The Collatz goal remains active; no external blocker is present.

The preceding note is docs/MINIMUM-CRITICAL-CLOCK-LIFT.md, with
lean/MinimumCriticalClockLift.lean and
verify_minimum_critical_clock_lift.py.

Kernel constructive lift: a0=0, aj<2^j, and
  9^aj+7=2^(j+3)*qj.
Set a_(j+1)=aj if qj even, otherwise aj+2^j. The elementary induction
  9^(2^j)=1+2^(j+3)*(2cj+1)
proves the lift, without an external valuation theorem. Set
  Kj=2*(aj+2^j), Nj=2^Kj-1.
Then 2^(j+1)<=Kj<2^(j+2), log2_floor(Kj)=j+1, and
  3^Kj+7=2^(j+3)*q for some positive q.

For j>=2 the actual ordinary orbit from Nj has Kj initial odd
shortcut steps, three halvings, then j more odd shortcut steps.
The bridge 3^Kj-1=8*(2^j*q-1) stays above Nj; safety holds for K>=6.
At ordinary clock B=2*(Kj+j)+3 its endpoint is z=3^j*q-1, with
  m_B(Nj)=Nj, 3^(Kj+j)*Nj<=2^(Kj+j+3)*z.
A generic scaled-endpoint halving-buffer theorem gives
  2^T<=6^(Kj+j) => m_T(Nj)=Nj.
For H<Nj, the single diagonal source therefore gives tailSum>=Nj.
A strict budget at Nj forces 6^(Kj+j)<2^(T(Nj)), also kernel checked.
This gives mean>=1, NOT an unbounded critical-clock mean.

Kernel exact critical clock:
  criticalClock(L,N)=floor(log2(6^floor(log2(N+1))))+L.
At Nj it equals floor(log2(6^Kj))+L. For j>=max(2,L) it retains Nj.
For EVERY H,L,b there exists N>b whose tailSum at this clock is>=N.
At these cutoffs the usual floor(gamma*log2 N)+L is no larger.

WRITTEN real-log consequence, gamma=log2 6:
  T(Nj)>gamma*log2 Nj+gamma*log2 log2 Nj-2gamma
is necessary for the strict budget. This follows from log2 Nj<Kj
and log2 log2 Nj<log2 Kj<j+2. Therefore every clock
floor(gamma*log2 N+c*log2 log2 N)+L with fixed c<gamma fails at
all sufficiently large family cutoffs, for every fixed H,L.
The integer implication is kernel; the real-log comparison and
asymptotic assembly are written. Larger leading coefficients and
the full gamma log-log correction with arbitrary constant are NOT
excluded. No theorem of convergence for the infinite family is proved.

Closed axiom-free roots evaluate K2=14,K3=30 and prove Nj reaches1
at ordinary clocks159,449, respectively. Python first descents70,197
are separate minimality checks. These examples demonstrate compatibility
of the finite-prefix obstruction with eventual convergence.

Verification2026-10-14T20:29:58.476105Z:12 fresh sequential Lean4.33.1
builds6.055sec,21 audited roots,28 hashes,26 prior hashes authenticated.
Independent Python:1025 modular lifts/top-bit identities/block bounds;
8191small exponent residues;13actual prefix sources j2..14,
186810ordinary steps,186823prefix-time checks,208exact endpoints,
117shift inequalities. Largest actual source33966bits. Modular checks
at index1024 do NOT construct or census their enormous sources.
Separate9-source convergence replay80543steps, including608edges for
the two kernel witnesses. No native computation axiom or new premise.

NEXT: investigate larger cutoff-dependent clocks or an independent
bound on actual global residuals. The fixed-shift route now fails
even at the leading coefficient gamma; increasing that coefficient
or adding the full log-log term is not by itself a sufficient proof.
The full Collatz goal remains active, with no external blocker.

The preceding note is docs/MINIMUM-CLOCK-BARRIER.md, with
lean/MinimumClockBarrier.lean and verify_minimum_clock_barrier.py.
The previous turn's Green-kernel summability result remains valid.

For K,q>=1 the ordinary orbit from n=2^K q-1 satisfies
C^(2i)n=2^(K-i)3^i q-1 for0<=i<=K, with all intermediate values>=n.
Since2C(x)>=x, an endpoint>=2^s n cannot fall below n in s more
ordinary steps. Kernel:
  2^T<=6^K => m_T(2^K q-1)=2^K q-1.
In particular m_(5b)(2^(2b)q-1)=2^(2b)q-1, since32^b<=36^b.
These are finite prefixes, NOT divergent orbits.

Set T_L(N)=L+2floor(log2 N), with A_(H,L)(N) the mean of
m_(T_L(N))(n)1_(m_(T_L(N))(n)>H) over1<=n<=N.
At j>=1 let M=2^(4j+2L), Q=2^j,N=MQ=2^(5j+2L). T_L(N)=10j+5L.
All Q sources Mq-1,1<=q<=Q retain their initial minimum. For H<M-1,
  A_(H,L)(N)>=(Q+1)/2-1/M>=Q/2=2^(j-1).
The residue embedding, sum and population lower bound are kernel
checked. Thus for EVERY fixed floorH and shiftL, A_(H,L) is unbounded
overN. The corresponding strict finite-prefix tail budget fails.

More generally a strict budget at cutoff2^(d+1), with H<2^d-1,d>=1,
forces6^d<2^T (kernel). Writing gamma=log2 6, any valid strict budget
at all large dyadic cutoffs must have T(2^d)>gamma(d-1). An extra
clockL(N) above2log2 N must therefore exceed(gamma-2)d-gamma at2^d.
WRITTEN: with K=ceil(T/gamma), Q=2^(d-K), the same source class
gives F_(H,T)(2^d)>=(1/4)2^(d-T/gamma), oncefloor/endpoint conditions
hold. Hence every coefficient0<c<gamma in floor(c log2 N)+L yields
polynomially growing tail means. That earlier calculation alone does
not rule out coefficients>=gamma; the newer lift above addresses equality.

Kernel pointwise settling: A_(H,L)(N) decreases in L and eventually
equals actual G_H(N) at each fixedN, whether or not Collatz is true.
The proof uses a finite sum of attained minimum clocks; this is not an
effectively known time bound. Under full Collatz,G_H=0 at H>=1, so
the finite approximants would still fail uniform convergence over N.
Unconditionally, no difference A-G is assigned without knowing G.

WRITTEN residual consequence for H>=1: sinceT_L>=2log2N, the prior elementary
bound gives0<=A_(H,L)<=3V uniformlyL. Its clockless residual evaluates
each child with its OWN cutoff-dependent clock, not parent clock-1/-2.
Green unrolling yields A_(H,L)=E sum R_(H,L), so signed and positive
residual occupation are unbounded in N for every fixedL. For fixedN,
R_(H,L)->R_H and the6V envelope gives convergence in L1 of their
occupation difference. This convergence has no uniform-in-N rate.
The finite lower bound2^(j-1)-3rho^J V(N) on signed occupation is
kernel checked with the explicit majorant premise. The population
upper majorant and infinite assembly remain written.

Closed kernel witness: atH64,N1024,T20, the sources255,511,767,1023
alone contribute2556, so tail mean>=639/256. Their hitting clocks to1
are47,61,59,62, checked by kernel reduction without axioms. This is
a certificate for those four sources, not the entire interval.

Final verification2026-10-14T20:10:10.422631Z:11 fresh sequential
Lean4.33.1 builds5.426sec,30 roots,26 hashed files,24 prior hashes.
Exact Python:1596selected sources,501492ordinary prefix steps;
418large-family arithmetic cases,256dyadic clock thresholds;
131072complete sources throughclock35,4587520ordinary steps in each
traversal order,786432matching minima,22population bounds. The separate
1024source settling census has maximum first-one clock178. Huge
family cutoffs are arithmetic consequences, not interval censuses.

NEXT: estimate actual global residuals directly, or use extra clock
growing with cutoff beyond the necessary threshold. Do not try to
make these fixed-additive-shift approximants uniformly subunit.
No new external premise; full Collatz remains unresolved.

The preceding note is docs/MINIMUM-GREEN-KERNEL.md, with
lean/MinimumGreenKernel.lean and verify_minimum_green_kernel.py.
Put q=29/30,rho=1704/1711. For n>0,k=floor(log2 n),p=2^k,
  V(n)=q^k(p+14n)/15; V(0)=0.
Kernel: V>=1 at positive n, V<=n*q^k, and PV<=rho*V for every n>=2,
where Pf(n)=[f(n//2)+f(3((n-1)//2)+2)]/2 is the AUXILIARY source-cutoff
average, not an individual Collatz orbit. Two exact integer cell
inequalities include all odd/even rounding. 1-rho=7/1711.

WRITTEN population input from elementary finite parity:
  G_H(N)<=Nq^k+(2q)^k+(3/2)^k<=q^k(N+2p)<=3V(N),
for k=floor(log2 N), actual global minimum m, and
G_H(N)=mean m(n)1_(m(n)>H). It follows from m<=m_(2k); it assumes
neither Collatz nor the older analytic mixing. The population assembly
is written, NOT a new unconditional Lean theorem about G<=3V.

At floor H>=1, tau is the first auxiliary cutoff <=H. Generic kernel
finite bounds, for 0<=f<=3V and f=0 at the floor, give
  E[f(N_J)1_(tau>J)]<=3rho^J V(N),
  f(N)=E[f(N_J)1_(tau>J)]+E sum_(j<J,j<tau)(f-Pf)(N_j).
Nonnegativity improves |f-Pf|<=3V on active states, hence for all J,K
  E sum_(J<=j<J+K,j<tau)|f-Pf|(N_j)<=(5133/7)rho^J V(N).
The survival bound Pr(tau>J)<=rho^J V(N) also holds for H=1,2.

WRITTEN monotone convergence on the absolute sum, followed by L1
convergence, now justifies
  G_H(N)=E sum_(j<tau)R_H(N_j), R_H=G_H-PG_H,
with the same infinite absolute-tail bound. The signed truncation error
is between0 and3rho^J V(N). This closes the earlier expectation/sum
interchange gap at each fixed initial cutoff. It does NOT bound the
means below1 uniformly in N. V grows without bound. At linear weight
r=2 the general contraction formula becomes rho=1, so that endpoint
cannot be substituted into this argument.

For a hypothetical least counterexample A, kernel proofs give m(A)=A,
m(n)=1 for1<=n<A and EXACTLY G_(A-1)(A)=1. If its active residual is
bounded above by eta*V, eta>=0, the conditional finite kernel diagnostic
is 1<=[3rho^K+eta(1-rho^K)/(1-rho)]V(A). The written limit requires
  sup_(n>=A) max(R_(A-1)(n),0)/V(n) >=7/(1711V(A)).
This supremum need not be attained. No independent upper bound
contradicting it is known here. Defining R from G does not estimate G.

Verification passed 2026-10-14T19:46:20.762332Z:10 fresh sequential
Lean4.33.1 builds in4.666sec,34 new kernel roots,24 hashed files,
26 previous hashes authenticated. No native finite axiom. Python:
66696 exact gauge checks including1161 large cell/dyadic cases;
36 profile trees,468 forward/backward depth comparisons,3276 absolute
tail windows. Actual PREFIX census16589sources through clock28,
464492ordinary steps in each traversal order,248835 matching minimum
snapshots,49767 population bounds. Two synthetic profiles are separately
identified. Huge cutoff tests are arithmetic, NOT orbit censuses.
No global minimum is inferred from a finite alive prefix.

NEXT: estimate the actual positive/signed residual independently strongly
enough to force a uniform subunit budget. The integration issue is
closed; the missing Collatz estimate is not. No new external input.

The preceding result concerns the auxiliary fair cutoff chain, NOT an
individual Collatz orbit. Let F_T(N)=mean m_T(n)1_(m_T(n)>H), and
R_T(N)=F_T(N)-[F_(T-1)(a(N))+F_(T-2)(b(N))]/2, where a=N//2,
b=3((N-1)//2)+2. A lower/upper cutoff step consumes ordinary clock1/2.
Stop at cutoff<=H or remaining clock<=1. Exact finite unrolling gives
  F_T(N)=B_T(N)+S_T(N),
where B is the terminal mean and S the expected signed residual sum.

Kernel dyadic potential: ell(n) is binary length with ell(0)=0.
For n>=4, P^3 ell(n)<=ell(n)-1/8. Compare the eight leaves from
n<2^(k+3) to those of 2^(k+3)-1: one p-1, three3p-1, three9p-1,
one27p-1, p=2^k. Their total bit length is <=8k+23.
V=ell+Pell+P^2ell has PV<=V-1/8 and 0<=V<=3ell for n>=2.
Thus E sigma<=24ell(N), but
  E N_sigma=N-(1/2)E(number of even active cutoffs)>=N-12ell(N).
The clock-zero/one tail means are >=3N/8-H. Consequently the actual
finite-clock terminal contribution satisfies, for EVERY T,
  B_T(N)>=3N/8-(9/2)ell(N)-H  (H>=3,N>=2).
The auxiliary cutoff family can fail uniform integrability even though
the floor is reached almost surely. This is NOT a failure of actual
Collatz minimum uniform integrability.

At H4,N256, B_T>=103/2 for every T. Kernel-checked literal paths have
10971 ordinary edges and maximum floor-hit clock125 for all256sources.
Therefore F_T(256)=0 for EVERY T>=128, and S_T(256)<=-103/2 at every
such clock. The finite paths are checked with decide +kernel, with
generic soundness and monotonicity proofs; no native finite axiom.
Dropping the terminal term or seeking vanishing total error already
fails on this verified floor-reaching finite population.

The WRITTEN leading boundary law is sharper. With
  c_T=3/7+(-3/4)^T/14, c0=1/2,c1=3/8,
  c_T=(c_(T-1)+3c_(T-2))/4,
the local residual of c_T*n is c_(T-2)/2 at even cutoffs and
(c_(T-1)-c_(T-2))/4 at odd cutoffs, always of absolute value<=1/4.
The short-clock/floor terminal error is <=H+1, so
  |B_T(N)-c_T*N|<=H+1+6ell(N), uniformly in T.

Elementary finite-parity counting gives a WRITTEN bound independent of
the previous analytic mixing/tightness. For k shortcut steps, slope
A=3^j/2^k and affine correction B<= (3/2)^k-1. The parity words run
bijectively through residues mod2^k. Rational word weights
  e=17/24, o=49/40, q=(e+o)/2=29/30
satisfy e^2>=1/2, o^2>=3/2. Thus w=e^(k-j)o^j has w^2>=A and
min(1,A)<=w. For ordinary T>=2k, m_T(n)<=n*w+(3/2)^k, hence
  F_T(N)/N <= (1+2^k/N)q^k + (3/2)^k/N.
Choose k=min(floor(T(N)/2),floor(log_2 N)). Whenever T(N)->infinity,
F_(T(N))(N)=o(N). This is only an o(N^2) unnormalized tail SUM.
At any fixed H>=3, therefore B_(T(N))(N)/N->3/7 and
S_(T(N))(N)/N->-3/7. This coefficient is NOT the unknown mass b.
Leading cancellation does not imply the required unscaled F<1.

The same parity argument gives G_H(N)=mean m(n)1_(m(n)>H)=o(N)
for the actual GLOBAL minimum, with no analytic mixing premise.
For its CLOCKLESS unroll to depth J or floor, given epsilon choose K
with G_H(n)<=epsilon*n aboveK and M_K=max_(n<=K)G_H(n). Then
  E G_H(N_(tau wedge J)) <=epsilon*N+M_K*Pr(tau>J)->epsilon*N.
Let epsilon go to0: this terminal term does vanish. Exact clockless
unrolling therefore gives G_H(N) as the limit of finite expected signed
residual sums. Do NOT interchange expectation with an infinite random
sum without a separate integrability argument; the newer Green-kernel
result above now supplies one. Either control this
clockless signed residual or retain and cancel the finite-clock boundary.
The necessary subunit uniform tail estimate remains unproved.

The preceding cap audit retains the truncation of a finite prefix minimum at
its odd source. With g_H(y)=y 1_(y>H), define
  d_H(s,y)=g_H(y)-g_H(min(s,y)),
  D_(H,t)(X)=sum_(n=1..X) d_H(2n+1,m_t(3n+2)).
Here m_t includes all ordinary steps from0 through t. Kernel proofs give
  m_(t+1)(2n)=m_t(n),
  m_(t+2)(2n+1)=min(2n+1,m_t(3n+2)),
and d_H(s,y)=g_H(y) for s<=H, otherwise (y-s)_+.
Thus D decreases in t. Once D=0, every later D at the same H,X is0,
without any assumption about future convergence.

Let N>=3, a=floor(N/2), X=floor((N-1)/2), c=3X+2, H>=1,
F_t(M)=mean_(n<=M) g_H(m_t(n)),
delta_t(X)=mean_(n<=X) g_H(m_t(3n+2))-F_t(c). Then
  N F_(t+2)(N)+D_(H,t)(X)=a F_(t+1)(a)+X F_t(c)+X delta_t(X).
Both unnormalized population parities are kernel checked. Subtracting
the fair half-weighted children leaves
  R=(X/N)delta-D/N-Q,
where Q=(1/2-a/N)F_(t+1)(a)+(1/2-X/N)F_t(c)>=0.
The favorable cap is separate from the progression sampling error.

An actual small witness is H1, X1, N3, t4. The child tail values through5
are [0,0,3,0,2], the parent clock6 sum through3 is2, and the even child
is0. Thus delta=1, R=1/6 and D=0; ALL future D are0. The closed values
and cross-multiplied residual sign are kernel proved. They reject
uniform finite bounds by any nonnegative current or future cap charge
at this fixed floor/cutoff. They do not exclude past-cap charges,
signed time cancellation, eventual large-scale estimates, added boundary
terms, or separate bounds on actual infinite minima.

The independently replayed larger witness has H64, parent clock256,
tail clock254, source cutoff65536 (also65537). Its parent tail sum33999,
even child sum182, upper child sum100001 and progression sum33817
give zero cap and a positive fair residual. At N65536 this is
47479783/6442385408. The upper cutoff is98303 (98306 for N65537).
All 294918 minima at clocks254,255,256 through source98306 were
recomputed source by source after a separate time-major census.
The large finite values are Python, NOT kernel certificates; their
all-future zero-cap implication is the generic kernel theorem.
Since33999>32768, the dyadic half budget fails at H64,T(2^k)=16k,k16.
This does not refute the strict S<N budget at this cutoff or another
floor/clock, and no future minimum is assigned to an alive prefix.

Weighted layer-cake is exact: g_H(y)=H1_(y>H)+sum_(s=H..c-1)1_(y>s)
for y<=c. Even granting threshold-uniform discrepancy epsilon, summing
absolute errors only yields c*epsilon. Arbitrary fixed log-power
bounded-label errors therefore do not supply a linear weighted estimate
by this argument. A new finite-clock threshold mixing theorem is not
asserted. The next target is the whole signed residual or stronger
weighted progression control, not cap-only accounting.

The preceding rigidity result uses m(n)=min_t C^t(n), not the minimum at a finite
clock. The attained minimum satisfies m(m(n))=m(n). Therefore
  U(H)=sup_N mean_(n<=N) m(n)1_(m(n)>H)
is either zero or at least one: any minimum a>H is its own diagonal
source and contributes a at cutoff N=a. Even the pointwise-in-N
strict budget sum m(n)1_(m(n)>H)<N for every positive N forces all
minima <=H. A verified convergent floor H then gives full Collatz.
These implications are kernel checked and need no analytic mixing or
external predecessor theorem. The needed budget is NOT proved.

Replacing m by its finite-prefix upper bound m_T gives a kernel-checked
sufficient condition, for any proposed population clock T(N). All
source cutoffs must satisfy it. A written dyadic variant needs twice
the prefix-minimum tail sum at 2^k to be <=2^k for every k: the least
dyadic cutoff above a lies strictly below 2a. No prescribed clock is
asserted equivalent to Collatz, and finite sample success is insufficient.

UI of the actual minimum itself is equivalent to a global finite bound
on minima, hence to a finite collection of eventual cycles. Apply the
bound at every forward state to force repeated visits to a finite set.
This does not select the known cycle without verifying that floor.
Uniformly bounded first moments, or a finite moment of the limiting
minimum law, are weaker: an explicit separate map doubling powers of
two >1 and sending all other states to1 has mean minimum bounded by3
but escaping powers of two and limiting minimum law delta1.

For the earlier DensityCountermodel (NOT Collatz), half the sources
escape, even halving and the known 1,4,2 cycle are retained, and every
target has written predecessor density >=1/(2a). Its minimum labels
are 1 and v_k=2^(k+2)-1, with masses 1/2 and pi_k=1/(v_k+1).
Sources with label v are exactly 2^a(v+2(v+1)j), a,j>=0. Their finite
population probabilities are <=2/v<=3pi_k. Consequently, for any
nonnegative finite weight w, uniform minimum-level tail decay is
equivalent to sum_k w(v_k)/(v_k+1)<infinity. This includes m^p for
p<1 and even m/[log_2(m+1)]^q for q>1. At the endpoint and beyond
the corresponding means tend to infinity. At cutoff 2^L the exact
linear mean is L-1+2^(1-L), and each visible spine atom already equals
its limiting density. These are comparison-map deductions, not a
Collatz counterexample or a disproof of its desired moment bound.

The existing actual-Collatz logarithmic moments cannot be extrapolated
to the linear budget; constants depend on the exponent. Even proving
the nearly linear weights above would not close the route using those
properties alone. Additional 3n+1 arithmetic or the actual linear-tail
budget is still needed. No new external theorem is used in this step.

The preceding written deduction keeps both clock shifts through the entire
two-sided population recurrence. Set L=log(4/3), kappa=3/L, and
sigma^2=2(log 6)^2/L^3. At T_N(u)=floor(kappa log N+u sqrt(log N)),
  mean z_T -> b Phi(u/sigma),
  mean A_T/sqrt(log N) -> b[u Phi(u/sigma)+sigma phi(u/sigma)].
Phi and phi are standard normal CDF and density; b is the existing
nonconvergent lost-weight mass, not a landing state. Thus the critical
instantaneous limit, previously undecided, is b/2, and the critical
integrated coefficient is b sigma/sqrt(2pi). The old normalization by
log N still yields zero for every b and does not decide the conjecture.

Use the FAIR CUTOFF chain, not a probabilistic model of an individual
Collatz orbit. Lower/upper cutoffs consume ordinary clocks one/two.
At absorption below H, H/2<=N_tau<=H, E tau<=log(2N/H)/d, d=L/2,
and E sum_(j<tau) 1/N_j<=6/H. With iid branch signs and S their sum,
  J_tau=kappa(log N-log N_tau)+kappa(log 6/3)S_tau+kappa R_tau,
  E|R_tau|<=12/H.
Take H=floor(exp((log N)^(1/4))). The stopped-sign isometry
E(S_tau-S_m)^2=E|tau-m|, m=floor(log N/d), proves the Gaussian clock
limit. Its L2 sign bound and L1 rounding error give convergence of
positive-part means, not just distributional convergence.

Two-sided cell/deficit recurrence errors are bounded by g_R(N) and
T g_R(N), with g_R=K_R(log N)^(-R)+(log N+7)/(6N). Logarithmic and
reciprocal-logarithmic potentials give expected error occupation
eta_H=O((log H)^(-3)) at R=4. Thus cell error is o(1) and deficit
error is o(sqrt(log N)) for the chosen floor. The terminal terms are
POPULATION MEANS at cutoff N_tau, not values on that single source.

For M->infinity and s/log M->infinity, the earlier written minimum
tightness, minimum-clock concentration and mean lost-weight limit
give Z_s(M)->b and F_s(M)/s->b. Fix a minimum bound K first and use
max_(a<=K)[W_floor(s/2)(a)-W_infinity(a)]->0 for ordinary weights;
then let K grow. This yields uniform terminal settling on
H/2<=M<=H, epsilon sqrt(log N)<=s<=T_N(u), so no independence of the
exit state and clock is needed. No lifetime-deficit UI is used.

These analytic steps are WRITTEN, not formalized or independently peer
reviewed. With the prior separately EXTERNAL predecessor positivity,
full Collatz is equivalent to either mean z_floor(kappa log N)->0 or
sum A_floor(kappa log N)=o(N sqrt(log N)). Both remain UNPROVED.
Along N=2^k the latter scale is 2^k sqrt k and its coefficient is
b sigma sqrt(log 2)/sqrt(2pi). The Gaussian profile identifies b more
sharply but supplies no argument that b vanishes.

The preceding audit rechecked Tao's published inversion, passage event
equivalence, collision factorization and paired-product structure.
It found no contradiction in retaining the ordinary clock, but does
not claim a full formalization or independent validation of mixing.
For a word of length k and sum s ending at M, the ordinary prefix
clock is k+s. If M has m Syracuse passage steps left with tail sum
sigma, the full clock is k+s+m+sigma ONLY if no earlier passage
occurred. The odd path 19->29->11->17->13 at floor16 demonstrates the
need: the tail from17 crosses at ordinary clock3, while source19 first
crosses at6, not8+3=11. This does not refute the existing gated argument.

If |S_j-2j|<=E for all prefix sums, then M<=4^E N_j+3^k for each
prefix odd state. Thus M>4^E H+3^k excludes every earlier crossing;
the analytic intermediate-height window ensures this for sufficiently
large scales. For an interval shift from N=2^s(M-F)/3^k to U=2^sM/3^k,
F/M<=eta places every membership change in the two actual source
layers [(1-eta)y,y) and [2(1-eta)y,2y). Unique inversion at fixed k
prevents an exponential word-count factor. Exact tests include a
rational endpoint with a nonzero membership change. No effective
asymptotic constants or additional convergence conclusion is obtained.

The preceding minimum-tail result concerns m(n)=min_t C^t(n), which exists for every
positive orbit without being assumed equal to one. At a first odd
record landing b, m(source)=m(b), so the preceding coupling controls
the whole minimum law, uniformly over thresholds H, even when H is
above the passage floor. For f_H=1_(m>H), the even identity is exact;
the odd identity is f_H(2n+1)=1_(2n+1>H) f_H(3n+2). Retain this killed
boundary factor. Parity splitting yields
  F_H(N)<=[F_H(floor(N/2))+F_H(3floor((N-1)/2)+2)]/2
          +K_(r+1)(log N)^(-r-1),
for N>H sufficiently large, with F_H=0 below H.

The two cutoffs a,b satisfy 4ab<3N^2, giving mean log drift at most
-d, d=.5log(4/3). The auxiliary FAIR CUTOFF chain stops below H with
overshoot no lower than H/2 and finite expected duration. It is not
a random model of an individual Collatz orbit. The convex potential
(log N)^(-r) sums all errors, giving the uniform minimum-tail bound.
Every fixed power of log m is uniformly integrable; source moments
converge if the earlier written minimum law is also used. This says
nothing about lifetime-deficit UI, arrival-clock moments, powers of m
itself, or minimum one. Constants and thresholds depend on r; sending
r to infinity at a fixed floor is invalid. All analytic claims remain
WRITTEN consequences of the prior local mixing argument.

The preceding result compares SAME-SCALE source laws, not different scales.
It extends the local joint fine-scale argument with one endpoint
valuation fixed, using Tao's published paired Fourier and collision
inputs. Odd source classes 1 and 2 modulo three have joint first-odd-
passage landing/ORDINARY-clock laws within O_R((log y)^(-R)) of the
unrestricted odd source law, for every fixed R. The common coarse laws
agree before summing over the word length or valuation sum; no renewal
phase averaging or irrationality exponent is used in this comparison.
Do not upgrade the previous DIFFERENT-SCALE stabilization rate to this
arbitrary-power rate. All these analytic statements remain WRITTEN.

At matched landing b and common clock I, prefix weight retention gives
  0<=A_t(source)-A_((t-I)_+)(b)<=epsilon_x*t
simultaneously for every finite t, without assuming arrival at one.
Arrival flags agree at every clock, and censored cells differ by at
most epsilon_x. Coupling, initial-halving decomposition, dyadic blocks,
and the omission of source2 give the all-positive-source comparison
  |delta_t(X)|<=C_R*t/(log X)^R,
uniformly in t, for X>=X_R. At X=2^k,t=8k the absolute discrepancy is
O_R(k^(-R)) for every fixed R after reindexing the exponent. This is
weaker in X than O(t/X), and does not contradict the finite witnesses.
No effective constants or thresholds are supplied. The leading bulk
profile b(t-kappa log X) obeys the population balance for any b because
kappa log(4/3)=3. This comparison alone does not establish b=0. The later
critical-window argument above performs the clocked iteration and settles
its moving-cutoff boundary, but the amplitude remains unknown.

The preceding finite recurrence uses ORDINARY time and includes every source.
For n>=1 and q=3n+2,
  A_(t+1)(2n)=A_t(n),
  A_(t+2)(2n+1)=A_t(q)+e_t(q),
  e_t(q)=(1+min(t,tau_1(q))-A_t(q))/(2q).
Thus 1/(2q)<=e_t(q)<=(t+1)/(2q), without assuming future arrival.
Write F_t(N)=mean_(n<=N) A_t(n), P_t(X)=mean_(n<=X) A_t(3n+2),
delta_t(X)=P_t(X)-F_t(3X+2), and E_t(X)=sum_(n<=X)e_t(3n+2).
Exact parity splitting gives
  (2X+1)F_(t+2)(2X+1)=X F_(t+1)(X)+X F_t(3X+2)+X delta_t(X)+E_t(X).
The explicit correction E is positive and at most (t+1)H_X/6.
That bound does not control the separate progression sampling error.
At X=2^20,t=160, certified intervals give delta>9t/X and X delta>8E.
The native census is NOT kernel certified; closed endpoint arithmetic
is. The smaller full Python census at X=2^17,t=136 independently gives
delta>2t/X. No larger unspecified constant or eventual asymptotic bound
is refuted. The required all-source zero limit remains open.

The preceding censored-clock test includes ALL positive sources and uses ORDINARY time.
Set z_t(n)=1_(first arrival at 1 > t)(1-W_t(n)) and A_T=sum_(t<T)z_t.
Only the finite prefix and an arrival flag are needed to compute A_T.
It is bounded by T; an alive flag is not a nonconvergence certificate.
For kappa=3/log(4/3), the written phase law gives
  mean_(n<=X) A_floor(c log X)(n)/log X -> b(c-kappa)_+,
locally uniformly in c, including zero at the critical coefficient.
Here b=mu(odd states outside the basin of one)=1-r_B-d. It detects
both escape and additional cycles. In particular, full Collatz is
equivalent, with the stated inputs, to
  sum_(n<=2^k) A_(8k)(n)=o(k*2^k).
The exact integer comparison (4/3)^8>2^3 places 8k above the critical
clock. This all-source estimate is UNPROVED. Omitting the arrival flag
instead gives the generally positive slope 1-d; restricting to known
convergent sources gives zero regardless of b. Neither substitution
tests the full conjecture. The earlier known-basin UI problem remains
open and is not required to identify this weaker normalized statistic.

The preceding profile is Q_L(n)=sum_(h<(T(n)-L)_+)(1-W_h(n)), where
T is first attainment of the global minimum, not necessarily one.
Initial halvings preserve the whole profile. The common-landing
comparison holds simultaneously for every L, giving a WRITTEN limiting
law in c_0 with the supremum norm, under the same local written
first-passage and packing inputs. Do not infer compactness from a
bounded norm in c_0: the full norm coupling is needed. Profile tails
vanish uniformly in probability over source populations, not in mean.
For Q^B=1_(minimum=1)Q, its zero coordinate is D_B and
Q^B_L=integral (G-L)_+ dmu_n. The bounded differences D_B-Q^B_L
identify E(limit D_B)=integral G dmu, allowing infinity. This closes
the identification explicitly left open in the preceding clock note.
Source-deficit uniform integrability is equivalent to uniform mean
clock-tail decay, and to source mean convergence to that FINITE value.
None is proved. Under them the known-child pre-arrival mean would
tend to ZERO, using its vanishing nonfusion support. Negative arrival
advances, post-arrival drift and unknown-child pairs remain separate.

The preceding identity is D(n)=sum_(j<tau(n))(tau(n)-1-j)*ell_j(n).
The coefficient is tau-1-j, not tau-j. Extend D by zero outside the
known basin only for the restricted source average. Then D_B(n) is
the integral, against the existing weight-loss probability mu_n, of
G(v)=tau(Uv) at odd convergent targets v>1 and zero elsewhere.
The existing TV limit supplies convergence for min(G,L), not for G.
Uniformly vanishing excess-clock tails are equivalent to convergence
of these source moments to their finite limiting moment. A uniform
prefix mean A would bound known-child pre-arrival means by 46A+1.
With the separately EXTERNAL reciprocal weighted-density floor, it
would also force summable tau(v)/v^2 on convergent odd units and
tau(v)=o(v^2) throughout the known basin. None of the assumed mean or
tail bounds is proved. Mean D is sufficient, not shown necessary, for
the original averaged pre-arrival problem; retain direct alternatives.

The preceding limiting-law argument defines D_m(n) up to first attainment of the orbit's
global minimum, which exists without assuming that minimum is one.
Sources coupled at a common first odd landing have deficit difference
at most their maximum minimum clock times the small prefix weight loss.
Finite descending coupling chains bound those clocks using a fixed
population's finite, not effectively bounded clock T_B. Fix B first,
then send the source scales to infinity; do not assume T_B B^(-gamma)
tends to zero. The global minimum, D_m and terminal weight have a joint
written limiting law for uniform integers. On the known basin D_m=D.
The pre-arrival transfer gives uniform tightness for H on pairs with
3n+2 known convergent, even if the parent is not known convergent.
Tightness supplies no integrable tail or uniform mean bound. The new
argument depends on written analytic inputs, unlike the transfer below.

The preceding pre-arrival transfer uses elementary affine identities and weight retention,
without packing, external density or universal-convergence assumptions.
For a known convergent v, D(v)=sum_(h<tau(v))(1-W_h(v)). A uniform
pre-arrival cost over pairs with q=3n+2 known to converge is equivalent
to bounded D on the convergent unit basin. It implies a uniform linear
arrival-clock bound there. The affine family n_j=8(10*64^j-1)/9 has
pre-arrival cost tending to 243/1600 but parent losses during that
interval tending to zero. A separate 404-bit convergent source exceeds
its COMPLETE future parent-loss budget with multiplier one, by more
than 1/200. Larger complete-future multipliers and averaged bounds are
not excluded. If the supremum is instead over ALL finite prefixes
before either endpoint reaches one, its finiteness is equivalent to
universal convergence PLUS bounded D on the unit basin. This stronger
condition is unproved, and is not asserted equivalent to Collatz alone.
The known-basin and unrestricted suprema must not be confused.

The preceding result localizes the conditional power obstruction
to G_k^+=sum_s(B_s-A_s)_+^2. Under universal convergence its pth moments
still have cumulative lower growth K^((p+1)/2), for p>1. This does not
force the corresponding downward or reversed costs to grow. For a
convergent pair, a sufficiently long negative arrival advance forces
current count reversal, giving J_k>=c^2/8 (D_--R)_+. There is also an
exact decomposition: J_k is comparable up to fixed constants and
nonfusion slack to H_k+D_-, where H_k is the reversed cost before
either endpoint reaches one. The pair n=823, q=2471 has equal first
arrivals at 86 but J_9=H_9=6289513358589/491370708992000>0. A pure
multiplier of the negative clock advance cannot bound all reversed
costs. Additive and averaged bounds remain open. No external theorem
is used in this refinement; the analytic conclusions remain written.

The preceding power result is explicitly CONDITIONAL ON UNIVERSAL CONVERGENCE.
Remaining first-arrival clocks have mean at least k/2 on the kth binary
band, while only O(k^-1/2) of binary edges can change them. Their pth
increment moments, summed through level K, must grow at least as
K^((p+1)/2) for p>1. The uniform positive first-hit weight floor then
gives the same growth for the complete accumulated squared gradients
G_k. Thus a uniform full-interval power bound above one is incompatible
with full Collatz. This does not settle power bounds on particular
returned progressions, density-weighted pairings, reversed negative
drift, uniform first moments, bounded E_s or Q. No external theorem is
used in this new conditional argument; its analytic steps are written.

The user resumed work after an accidental interruption. The preceding
argument strengthens the dyadic defect result to defects whose parent
already reaches one. Their harmonic source mass is infinite. A uniform
positive first-hit weight and the known-cycle Green factor four imply
Z_H(1), Z_H(2) -> infinity even using only those convergent even sources.
These are ALL-clock nonfusion traces, not the selected equal-count
return densities. Their earlier O(sqrt H) upper bound and vanishing
Cesaro means remain valid. Neither selected return trace is decided.
External PLD at one is the only density premise. Its 389 retained
objects and build logs were reauthenticated, and their recorded source
hashes match the retained archive inventory. The temporary external
source files are now absent; do not claim a fresh source audit or replay.
The new verifier handles this provenance distinction explicitly.

The preceding argument proves E sum P_j^theta (1+S_j)^q<infinity for
all nonfused returns when 0<=theta<1 and 0<=q<1/2. Group starts also allow
theta=1; restoring their common-parity runs uses Holder and requires
theta<1. The FULL lower-endpoint image density, including every overlap,
now belongs to Haar Lp for beta<1 and p<4/(3+beta). For beta=0 this
is every p<4/3. Its Lp clock-truncation error is O(H^-delta) for
delta<(4-3p)/(2p). The density differs from the original first-endpoint
K*_beta. No endpoint exponent, full L2, infinite-cutoff integer sampling
or actual-gradient bound is proved. The complete analytic argument is
WRITTEN; seven arithmetic roots and finite exact power checks passed.

The preceding argument includes every previously omitted one-step return.
The initially odd correction has finite entropy moment
E[b_F log_2,+ b_F]<=480. This controls the group-start mixed moment
P log_2(D+1), and hence the total smaller-endpoint coefficient over
ALL nonfused returns by A_star=2100000+281000000 C_star. Complete
clock/count component squared norms sum to at most 2 A_star.
Reusing the nested-source estimate leaves exactly the disjoint-source
cross terms between different components in this lower-image L2
decomposition. Their finiteness remains unproved. The original
fixed-endpoint density is different, and neither actual-gradient control
nor escape or other-cycle exclusion follows. Infinite entropy and
probability arguments remain WRITTEN; see the last dated entry.

**Current status: active following the user's resumption.** Collatz remains
unresolved. The external predecessor-density replay has passed all 389
modules and all three public theorem audits, with standard axioms only.
There is no live external replay to resume. Upper natural density one of
convergence would now suffice; it remains unproved. A further written
argument gives decay of target predecessor densities within each fixed
basin, but does not apply to a divergent forward orbit. Its finite fibre
and graph inputs have twelve new kernel proofs. The latest written
argument strengthens predecessor-density convergence to a supremum over
all targets, including moving targets, using eleven new kernel passage
lemmas. Uniform convergence does not make moving-target densities small;
a hypothetical divergent component can still carry positive mass to a
late target. The analytic density limits and rates remain written,
not kernel checked. The latest branch audit shows that a divergent orbit
would have summable unused-branch density ratios. A relative lower bound
of order 1/log(target) would exclude divergence but is unproved; an
absolute lower bound of order 1/target is summable by the existing
packing result and gives no contradiction by this argument. Exact finite
branch counts passed, without certifying asymptotic ratios. The latest
comparison-map audit now gives a concrete obstruction to deducing the
missing relative bound from those general properties alone. Its altered
odd branch allows half the starts to escape, with an explicit r_a>=1/(2a)
bound and diffuse first passage. Fourteen kernel theorems verify its
escaping family. This is not the Collatz map: its odd-parent arithmetic
and its behavior at multiples of three differ. The preceding
operator result still leaves decay of the constant starting function open.
The 128 existing finite-horizon contractions remain that route's full
certified scope. See the last entry for provenance and the remaining gaps.

The latest actual-Collatz arithmetic gives at most 38 distinct predecessors
at twelve ordinary steps, attained at target 364, and all-depth bounds.
Seventeen kernel theorems passed. Its written clock consequence is a
necessary lower bound about 3.29889 log X for hitting one target from a
fixed positive fraction of starts through X. It is not a sufficient clock.
The written density-spectrum argument identifies every positive
accumulation value of r_a with a divergent component's mass. Uniform
finite-time approximation with vanishing error remains unproved.

The newest clock result, conditional on the existing WRITTEN first-passage
mixing premise, gives tau_M(n)/log n -> kappa=3/log(4/3) in natural density,
approximately 10.42818. Here tau_M is first attainment of the actual global
minimum; it does not identify that minimum with one. Twenty-two kernel
theorems check minimum attainment and exact clock transfer, and independent
finite checks passed. The asymptotic statement is not kernel formalized.
For each fixed target, clock c log n captures zero limiting density when
c<kappa and its full predecessor density when c>kappa. The uniform
truncation defect at c log X tends to the largest component mass below
kappa and the largest divergent-component mass above it. Neither mass is
determined; the critical clock is also undetermined. In particular the
fixed clock 11 log X captures the one-target density p_1. Proving this
finite-clock proportion tends to one would imply full Collatz via external
PLD, but p_1=1 remains unproved. Nontrivial cycles and escape remain open.

The newest audit shows why full-period coalescence counts do not supply
that missing initial-interval estimate. Seven kernel lemmas prove exact
reflection between the plus and minus shortcut maps and identical
adjacent weighted coalescence counts at every depth, although the minus
map has the separate cycle 5,7,10. The earlier fibre bound gives an
unconditional written limit zero for cycle entry at depth k averaged over
1..2^k; the conditional logarithmic-clock limit on 1..X remains p_1>0.
The actual interval occupies a vanishing fraction of its parity period.
This is a limitation of the tested route, not evidence that p_1=1 or a
counterexample to Collatz. Fresh builds and exact finite replay passed.

The latest comparison strengthens the earlier altered-map obstruction:
swapping only O(log X) odd inputs through X preserves even halving, the
known cycle, allowed odd-image congruences, at most two parents, and
zero predecessor density at multiples of three. Kernel basin inclusions
inherit external PLD at every unit target, giving positive lower density
of both convergence and escape for this DIFFERENT map. A written early
coupling preserves the conditional large-floor passage estimates and
fixed-depth parity laws. Twenty main kernel theorem roots passed fresh
builds. The exact odd-parent values change at the swapped images; the
actual Collatz conjecture is still unresolved. See the last entry.

The latest actual-map calculation assigns loss W/(3n+1) at each odd
input and retains weight W*3n/(3n+1). Eighteen main kernel roots check
finite conservation, affine product identities, and geometric cycle
repetition. The written packing bound makes infinite remaining weight
positive exactly on divergent orbits. Conditional written passage
mixing gives a total-variation limit of the whole loss distribution,
including an infinity atom d. Its exact mass identity is
  d + sum_(N positive odd) B_N*D_N/(3N+1) = 1,
with weighted first-hit means D_N and cycle factors B_N. External PLD
makes d=0 equivalent to universal eventual periodicity, but d=0 is
unproved and additional cycles are still allowed. Under the prior
written clock theorem, the mean remaining weight at c log X tends to
one for c<3/log(4/3) and to d for larger c. Exact finite clock means,
including c=11, do not determine d. See the newest entry for scope.

The newest actual-map result proves that the stopped absolute difference
of adjacent odd counts has mean one over every full parity period, even
after conditioning on either initial input parity. Twenty-three audited
kernel roots yield an unmerged fraction at least 1/H at every depth H.
Thus whole-period balanced-coalescence errors cannot be summable; the
fair-bit fusion time has infinite mean. A stronger central-binomial
lower bound and a conditional dyadic criterion for d=0 are written.
Summability of the ACTUAL infinite-weight refinement changes remains
unproved and is not disproved by this lower bound on a larger finite-time
exception set. No external coalescence-density theorem was adopted.

The latest follow-up now proves that the actual eventual-unbalanced
even-pair fractions B_k are themselves nonsummable, using positive lower
density of the known basin from the replayed external theorem. It uses
no natural-passage premise. Eighteen kernel roots prove grade transport,
a strict pre-arrival contraction, and a three-odd-step cap for balanced
descendants of one. Written counting shows that uninterrupted balanced
refinements from any convergent root occupy zero limiting fraction.
If full Collatz holds, almost every binary path still has infinitely
many unweighted grade defects, although its infinite weights are all
zero. Thus the unweighted sufficient criterion has a false premise;
the actual WEIGHTED refinement criterion remains open. See the last
entry for the external dependency, finite scope, and verification.

The newest follow-up gives a quantitative unconditional mean bound for
the auxiliary V: mean(V_T, n<=X) <= (14/3)*X^(-log_2(8/7)) for every
T>=ceil(log_2 X), and the same bound for V_infinity. Thirteen new kernel
roots prove the finite affine identities and all-depth moments; the
source split, real power bound, and limit identification are WRITTEN.
No external PLD or passage assumption is used for this bound. Auxiliary
dyadic amplitudes are consequently summable almost surely. The exact
duality V_T*W_T=(3/4)^a does NOT give an upper bound on the escape weight.
Under the prior written natural component law and replayed PLD, any
divergent orbit would force infinite squared dyadic variation of W_infinity
almost surely. No upper bound proving finite such variation is established.
Fresh local builds and finite checks through depth 20 passed. Neither
escape nor other cycles are excluded; see the newest entry for details.

The newest actual-weight audit defines time-matched binary refinements
H_(s,k)=2^k*W_(s+k)(floor(2^k*x))/floor(2^k*x). Twenty-one kernel roots
give exact child formulas, reciprocal affine moments, and a fixed-offset
family of individual jumps >=27/512 at arbitrarily fine levels. A WRITTEN
tail makes E_s=sum_k integral|H_(s,k+1)-H_(s,k)|^2 finite for each s,
with E_s<=3s/2+23/4. Exact finite rational checks plus that written tail
give E_0<1/7 and E_16>1/4: the energies do not contract monotonically.
The required bounded subsequence as s tends to infinity remains unproved.
A WRITTEN real-scaling rigidity argument now removes the natural-passage
premise from the sufficient limiting-energy criterion. Binary stabilization
of a Collatz-invariant indicator gives a measurable limit invariant under
both x->2x and x->3x, hence a constant zero-or-one limit and natural density.
The positive gap of W_infinity converts finite squared variation into
such stabilization for the divergence indicator. Replayed PLD then excludes
escape if that finite-energy premise holds. No finite-energy premise is
established for W_infinity, and other positive cycles remain open.

The latest coalescence refinement improves the WRITTEN all-offset bound
to E_s <= (28401483/52428800)*s+6 <= 0.542s+6. Seventeen new kernel
roots give exact source-annulus transport, later equality of refinement
data, and the cutoff ceil(121s/50); independent direct counts through
depth twenty supply its constants. The strongest levelwise combination
of full-period noncoalescence caps and the existing geometric tail has
an upper-bound certificate that grows at least harmonically (using the
kernel tail), and at square-root order (using the written walk bound).
These are NOT lower bounds on E_s. Thus deeper counts alone cannot
prove bounded energy; the actual weighted contribution of unmerged
pairs still needs control. The even pair 6,7 first has equal odd counts
at positive time eleven but never merges at a common clock, and a
whole residue class has the same finite absorption-without-fusion defect.
The bounded subsequence and all other full-Collatz gaps remain open.

The newest actual-weight argument bounds the total negative refinement
drift before a reversal of the adjacent odd-count order by fourteen,
summed over ALL time offsets and binary levels. Thirty-one new kernel
roots prove shifted-weight order, first-return endpoint order, reciprocal
moments, positive-offset transitions, and exactly k+1 one-turn parity
prefixes on each depth-k source annulus. The classification induction,
source-height cutoff, and real sum are WRITTEN. The negative contribution
after a count reversal remains uncontrolled. An exact family at offset
six makes its downward product tend to 81/1024 while the immediate parent
time losses tend to zero, so no fixed pointwise charge of that kind can
cover it. The family cells have summable lengths and do not refute an
integrated bound. All fresh builds and independent checks passed; the
full escape and other-cycle gaps remain open. See the latest entry.

The newest clock argument uses the exact valuations of `3^d-1` and a
finite symmetric-walk Green function to give the WRITTEN uniform
first count-return tail `7/sqrt(H)`. The existing finite return-cycle
budget then gives balanced noncoalescence of order `H^(-1/2)` and
actual refinement energy `E_s=O(sqrt(s))`. Fifteen new kernel roots
check arithmetic inputs; the probability and energy arguments remain
written. The return-separation power budget now holds for every
`0<beta<1/3`. A separate written first-return family has separation four
and unbounded multiplier `(243/256)*(3/2)^m`, ruling out a constant bound
on raw aggregate image coefficients, but not on the actual weighted
gradients. The square-root order matches the previously proved lower
order of the coalescence-only upper-bound certificate, not a lower bound
on actual energy. Bounded actual energy and full Collatz remain open.

The newest return-image argument gives WRITTEN logarithmic moments for
the ternary density K_beta weighted by return separation: it lies in
L(log L)^alpha whenever beta>=0, alpha>0, and 3beta+2alpha<1. Twelve
new kernel roots verify prefix-weight bounds, endpoint caps, and integer
residue-count discrepancy. The resulting truncated density bounds also
hold on actual finite integer intervals, with an explicit depth/length
error. These do not permit an infinite cutoff at a fixed interval or
bound pairing with the actual future weighted gradients. The actual
energy estimate remains O(sqrt(s)), and Collatz remains unresolved.

The newest boundary-stop argument improves those WRITTEN return moments
to every power below 1/2. The affine correction has drift 1/4; combining
bounded stopping with the gap-boundary clock bound and Fatou gives
Pr(B_tau>L)<=7/(2 sqrt(L)). For returned separation from initial D,
Pr(D'>L)<=(D+6)/sqrt(L). Twelve new kernel roots check the actual
numerator and finite stopping identities and constants. The improved
cycle budget is E N<=540*2^5180. The return-image logarithmic-moment
region is now beta+alpha<1/2, and its Haar truncation error is at most
7 H^(beta-1/2)/(1-2 beta) for 0<=beta<1/2. All infinite probability
and real-analysis steps remain written. The pairing with actual weighted
gradients and bounded energy remain unproved; Collatz is unresolved.

The newest all-return argument gives the WRITTEN exponential cycle
moment E[(1+2^-5192)^N]<=2^5182. This counts cycles, not physical time.
The occupation measure over every nonfused return has clock and
separation tails O((1+log H)/sqrt(H)), giving L(log L)^alpha control
of the accumulated ternary density K*_beta for beta+alpha<1/2.
Its Haar truncation rate is O_beta((1+log H)H^(beta-1/2)). Fifteen
new kernel roots also show that the persistent family first returns
at (clock,count,separation)=(6,2,1), then has an arbitrarily costly
second excursion pointwise. Averaging remains necessary. The actual
future-gradient pairing, bounded energy, escape, and other cycles
remain unresolved; all infinite probability steps remain written.

The newest actual-gradient result rules out uniform moments
exp((G_m/C)^p) for p>1 and fixed C, on both actual returned intervals
and their progressions. The persistent family makes G_m grow linearly
at one point while the interval length grows exponentially. Eight new
kernel roots support this written norm obstruction. Thus a single
uniform complementary Orlicz norm after summing time contributions
cannot use the earlier L(log L)^alpha density estimates with alpha<1.
Ordinary averaged energy is not shown unbounded. The next result
improves the available density moments and changes the complementary
estimate that could suffice; it does not invalidate this obstruction.

The newest binary-image argument now gives the WRITTEN theorem
K*_beta in Lp for 0<=beta<1/2 and 1<=p<10/(9+2beta), counting all
nonfused returns. Eleven new kernel roots prove affine-numerator
injection on each image fibre, the exact numerator mass t*4^t/4,
and the required polynomial arithmetic. Written fibre counting yields
||rho_t||_2^2<=(t+1)(t+4)/2, hence a 3H^2 norm bound for the
all-return truncation. Its existing L1 tail then gives the Lp theorem
by dyadic interpolation. This permits every finite logarithmic moment
order for each beta<1/2. Truncated pth moments transfer to integer
intervals with factor 1+3^H/M. No bound for the actual gradient pairing
or bounded-energy subsequence follows yet; Collatz remains unresolved.

The newest temporal argument gives a weaker WRITTEN conditional escape
criterion: for every fixed k, the time average of N^rev_(s,k) tends
to zero, with no uniformity across source levels. This would make the
limiting refinements nondecreasing and their limiting energy at most
1/2. An explicit convergent inverse spine now removes PLD from this
particular implication: its normalized growth has a positive limit,
so irrational rotation makes its binary significands dense. Every
binary cone therefore contains a known predecessor of one. A positive
limiting weight cannot be closed under both binary children, proving
zero limiting weights under the proposed condition. The condition
is unproved for all levels. Twelve new kernel roots and exact full
future-time checks on fifteen finite annuli passed. Neither absence
of escape nor exclusion of other cycles has been established.

The latest density improvement controls the cumulative affine coefficient
C_t=(3^a_t+N_t)/2^t at ALL nonfused returns. Its continuation identity
C_next=lambda*C_current+b and the existing conditional return moments
give a finite summed C^eta budget for every eta<1/2. Fractional fibre
counting and binomial concentration then prove the WRITTEN improvement
K*_beta in Lp for 0<=beta<1/2 and 1<=p<6/(5+2beta), in particular
p<6/5 when beta=0. Eight new kernel roots and exact finite checks passed.
For the unweighted density, a complementary power above six could now
suffice; neither that actual-gradient estimate nor the required ordinary
integer sampling bound is proved. The temporal criterion Q and both
parts of full Collatz remain unresolved. See the last dated entry.

The newest return-slope argument proves WRITTEN exact mean slope 1/2
for every odd fresh separation, conditional on either initial parity;
the even-separation one-step mean is one. For odd separation, the
initially odd endpoint's correction has mean at most 5/4, while the
initially even correction and returned separation have infinite means.
The first even-source nonfused return already forces K*_beta outside
Haar L1 for beta>=1. Below one, the improved fresh correction budget is
72/(1-eta), and occupation tails are O((log u)^2/u). Weighted clock
truncation improves to O_beta(H^(-(1-beta)/2)(1+log H)^(1+beta)).
Nine kernel arithmetic roots and exact finite checks passed; all
infinite stopping and probability arguments remain written. No external
analytic theorem is needed. The optimal density p exponent, actual
gradient estimate, escape exclusion, and other-cycle exclusion remain
open. See the last dated entry for verification and the precise law.

The newest occupation argument proves WRITTEN bounds of 44 for the
expected sum of cumulative slopes over every count return, and 70 for
the sum weighted by each return's excursion length, from adjacent inputs.
Terminal fusion and all one-step returns are included. The conditional
tilted odd-separation return clock has mean at most 27; grouping the
even-separation returns gives a killed logarithmic drift. This yields
finite total individual-column squared Haar mass, but does NOT bound
the cross terms in the squared norm of the full return density.
Thirteen new kernel arithmetic roots and exact finite checks passed.
No external analytic theorem is needed. The earlier infinite first
separation moment remains valid; these are different weighted budgets.
The actual forward-gradient estimate and Collatz remain unresolved.

The newest overlap argument proves WRITTEN finite total cross energy
for nested binary source prefixes. The return-conditioned tilted clock
has second moment at most 6369; squared logarithmic drift gives
E sum_j Lambda_j log_2(D_j+1)<=12383. An original-law restart from
separation D has mean fusion count at most C_star+100 log_2(D+1)+2.
Consequently the diagonal plus nested-source cross energy is at most
88 C_star+2476820, with C_star=540*2^5180. The complementary overlaps
between disjoint binary source cylinders remain uncontrolled. Twelve
new kernel arithmetic roots and exact finite energy decompositions
passed; the infinite arguments remain written. No external analytic
theorem is used, and no full L2 or actual-gradient bound is established.

The newest lower-endpoint argument proves WRITTEN finite total mean
coefficient over nonfused ends of odd-separation excursions. Clipping
the initially even correction at lambda*D costs at most 12log_2(D+1),
despite its infinite untruncated mean. Grouped minimum drift gives
coefficient budget 4100+36000C_star, and quotient injection bounds the
sum of ENTIRE fixed-clock, fixed-count lower-image squared norms by
8200+72000C_star. Eleven kernel arithmetic roots and exact finite checks
passed. These norms include internal disjoint-source cross terms.
Changing endpoint labels preserves pairwise squared gradients but
changes the density; grouping omits the intervening one-step returns.
Cross-component overlaps and a complete actual-gradient estimate remain
open. No full L2, escape or additional-cycle exclusion is established.

This file records continuity, not an additional mathematical proof. Check
current source files and their verification manifests before relying on a
specific result. The historical session transcript has already been analyzed;
the current repository contains substantial subsequent work.

