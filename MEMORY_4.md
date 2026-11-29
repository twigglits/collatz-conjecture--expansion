# Collatz project memory — archive part 4 of 8 (2026-10-14 to 2026-10-15)

Archived verbatim from MEMORY.md on 2026-11-21 when the file was split
for size. Contents: dated log from '2026-10-14: pre-arrival costs transfer to lifetime weight deficits' through '2026-10-15 — Exact inverse cost at repeated residue-20 visits'.
Original MEMORY.md lines 14760-17207.

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_3.md](MEMORY_3.md). Newer part: [MEMORY_5.md](MEMORY_5.md).

---

## 2026-10-14: pre-arrival costs transfer to lifetime weight deficits

The previous goal turn was progress: all 34 signed-arrival hashes were
reauthenticated. This turn is progress, with a new written transfer,
an infinite pointwise charge obstruction before either arrival, and a
larger exact convergent witness. The full goal remains active. None of
the required uniform or averaged estimates, full convergence, or a
positive-integer counterexample has been established.

Files:
  docs/PREARRIVAL-DEFICIT-TRANSFER.md
  lean/PrearrivalDeficitTransfer.lean
  verify_prearrival_deficit_transfer.py
  results/prearrival-deficit-transfer/verification.json
  results/prearrival-deficit-transfer/replay.json and eleven build logs.
README and ATTEMPT link the result and reproduction command. Previously
verified source notes and records were not edited.

SINGLE-TRAJECTORY QUANTITY:
On the basin B of one, define
  D(v)=sum_(h<tau(v))(1-W_h(v)).
The finite sum is defined using the FIRST arrival, not a later visit.
Exact weight factorization gives
  D(1)=0, D(2v)=D(v),
  (3v+1)D(v)=3vD(Uv)+tau(Uv) for odd v>1.
Thus tau(v)<=(3v+1)D(v)+1 on odd convergent v. Removing initial
halvings, using h+1<=2^h, yields on every convergent v
  tau(v)/v <=(10/3)D(v)+1/2.
The same inequality holds with a finite clock L and D_L(v) whenever
the orbit has not reached one before L. After the first odd input o>1,
each later weight has deficit at least 1/(3o+1). These sum and clock
arguments are WRITTEN, with exact finite checks; they are not complete
Lean formalizations of real weighted sums.

KNOWN-BASIN PRE-ARRIVAL TRANSFER:
For n>=1 with q=3n+2 in B, let k=floor(log2 n), M=2^k, and use
physical clocks A_t=M f_t(n), B_t=3M f_t(q). Stop at the first clock
T where EITHER endpoint is one. This is finite because q is known
to converge, without assuming convergence of n. Define H(n) as the
historically reversed A(A-B)_+ sum for k<=t<T. When both starts
converge, this is exactly the preceding H_k(n).

Since A_t<=A_0, B_t=B_0 W_t(q), A_0-B_0=2M/(nq), and A_0,B_0<=1,
  H(n)<=D(q)+2tau(q)/q <=(23/3)D(q)+1.

For the converse take convergent v>1, v=1 mod 9, and j>=1:
  n_j=8(64^j v-1)/9, q_j=3n_j+2,
  a=3j-1, T_j=6j+3, X_j=3^a v+1.
The new kernel family theorem proves at clock T_j:
  parent endpoint X_j and count a+2,
  q_j endpoint v and count 1.
Choose ell>=3 with 2^ell<=8v/9<2^(ell+1). The source band is exactly
k_j=6j+ell. Set h0=ell-3 and b_v=9*2^ell/(8v), so 1/2<b_v<=1.
When a>=tau(v), the parent cannot reach one before the child, and
the current count order is reversed through the needed window.
At T_j+h its profiles are exactly
  A=b_v (X_j-1)/X_j W_h(X_j), B=b_v W_h(v).
Elementary retention, WITHOUT packing, gives
  H(n_j) -> b_v^2 sum_(h0<=h<tau(v))(1-W_h(v)),
  0<=limit-H(n_j)<=2 b_v^2 (2^tau(v)+2tau(v))/(3X_j).
The omitted prefix has deficit <1/27 by
1-W_h(v)<=(2^h-1)/(3v) and 2^h0<=v/9.
Every positive unit modulo three can be doubled at most five times
to become one modulo nine; D and convergence are preserved.

Writing D_star=sup_(v in B,3 does not divide v) D(v), and
H_star=sup_(n>=1,3n+2 in B) H(n), the written quantitative result is
  (1/4)(D_star-1/27)_+ <= H_star <=(23/3)D_star+1.
This includes infinite suprema. A bound H_star<=B would force
  tau(v)<=[(40/3)B+101/162]v
on the convergent unit basin. Neither supremum's finiteness or infinitude
is proved. This is a pointwise reduction, not an averaged bound.

UNRESTRICTED FINITE-PREFIX VERSION:
Define D_hat over ALL positive units and finite prefixes with no one
before their ending clock. Define H_hat over ALL pairs (n,3n+2) and
finite windows ending before or at the first arrival of either,
without assuming that q converges. The same two inequalities hold
with hats: use the finite-prefix clock bound for the upper estimate,
and replace tau(v) by the finite ending clock in the clone construction.
If a start never reaches one, its first odd input exceeds one, causing
a fixed positive permanent deficit, so its prefix deficits diverge.
Every positive start reaches a unit modulo three (new kernel proof).
Consequently the written criterion is
  H_hat finite iff [full Collatz AND D_star finite].
This does NOT prove full Collatz or bounded D_star, and it is NOT
claimed to be equivalent to Collatz alone. Do not substitute the
restricted H_star for the stronger unrestricted H_hat in this claim.

NO CHARGE TO THE PARENT'S LOSSES DURING THE PRE-ARRIVAL WINDOW:
Use v=10, whose path is 10,5,8,4,2,1 and D(10)=3/16. Then
ell=3, k_j=T_j, b_v=9/10 and H(n_j)->243/1600.
For EVERY j>=2, put R=3^(3j-1), X=10R+1. Kernel retention proves
A_(k_j+h)>=7/8 for h<=4. At h=2,3,4, the child profile is 27/32,
and current count reversal holds, so H(n_j)>=21/256.
The parent loss during the complete interval through the child's
first arrival at k_j+5 satisfies
  L_j=3(A_k-A_(k+5))+2(Z_k-Z_(k+5))<=93/X ->0.
Thus H/L >=7X/7936 ->infinity. No fixed multiplier can charge the
pre-arrival cost to parent losses DURING THAT INTERVAL. This is an
unconditional finite-prefix family argument; no universal convergence
of its parents is used or claimed.

COMPLETE-FUTURE MULTIPLIER ONE ALSO FAILS:
Take v=597484, j=64, n=8(597484*64^64-1)/9 and k=403.
Exact replay certifies n has 404 bits, tau(n)=1863, tau(3n+2)=538,
and
  H(n)>3A_403+2Z_403+1/200.
Both sources actually reach one. Therefore the parent cap is its
complete future weighted-loss budget, and multiplier one fails even
with all future losses. No failure for arbitrary complete-future
multipliers, and no failure of an averaged charge, is proved.
Displays only: H~4.940950760188, parent cap~4.935897865047.
The exact H numerator/denominator have 48027/48025 bits. The replay
stores exact-decision enclosures and hashes of their unsigned big-endian
integers, not thousands of decimal digits. A certified gap lower bound is
200165798662695239002407819/39614081257132168796771975168 >1/200.

VERIFICATION:
Final record passed 2026-10-14T13:12:22.152977+00:00. Eleven fresh
sequential builds took 3.804 seconds on Lean 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Thirteen new roots have
standard axioms only, no admissions, warnings or native computation.
They cover the parametric affine lift and clone, seed and shell,
current reversal, no early arrival from a large endpoint, unit residue
transfer, the ten suffix and retention bound, halving clock comparison,
and eventual entry into a unit class. The infinite analytic statements
and real weighted recurrences remain written.
The record has 35 hashes. It reauthenticates the 34 signed-window and
14 reversal-persistence hashes. There is no external analytic input,
new external source audit, packing premise or universal convergence
hypothesis in the transfer or explicit family obstruction.

Finite checks: 16384 lifetime-clock inequalities, 43249 finite-prefix
clock inequalities, 27239 exact memoized recurrence links, 8192
doubling identities, 8191 odd deficit/clock identities, 2731 unit
doubling transfers and 1038 independent direct deficit sums. There
were 1113 independent first-arrival replays totalling 90684 steps.
All 4095 parents below 4096 pass the one-trajectory upper bound;
12 pre-arrival band means agree with authenticated signed-window
enclosures. The replay evaluates 148020 exact pre-arrival cost terms.

Twenty-five clone cases on targets 10,19,28,37,55,82,109,597484,
4086964 passed, with sources up to 772 bits. For every finite case
both first arrivals were also independently certified, though the
written theorem does not require the parent's future convergence.
There are 25 endpoint identities, 1025 reversed window terms,
25 whole-window error bounds, 1050 finite-prefix error bounds,
nine target-ten loss comparisons and the one complete-budget witness.
All verification decisions use integers or fractions.

EXPLORATION AND NEXT DIRECTION:
A terminal floating C++ scout in /tmp/collatz-prearrival-scout.cpp
scanned levels 0..23. Its level-23 DISPLAY mean H was about 0.074115,
maximum about 4.921805, and largest parent-cap ratio about 0.992930.
This suggested a multiplier-one cap, but the exact affine witness
above disproves it. Those floating maxima are not certificates.
A terminal floating deficit scout below 2^20 found a unit candidate
at 1021741 with D about 5.081642; its individual value, and the target
597484, were subsequently checked exactly, not the full maximum claim.

The new single-orbit functional may be useful, but a pointwise bound
already entails global clock control on the known basin. Do not assume
it from small finite values. For the original escape route, an averaged
pre-arrival estimate can be substantially weaker; negative arrival
advances and drift after a known child has arrived remain separate.
The existing all-time reversed charge is not repaired by restricting
its parent losses to the interval before either arrival. All suprema
and conditional criteria above retain their explicit domains.

All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes were used. Preserve concurrent
user changes. The Collatz goal remains active and unresolved.


## 2026-10-14: deficit limiting law and tightness on actual source bands

The user resumed after an accidental interruption. The previous completed
turn was progress: the pre-arrival/lifetime-deficit transfer and the
404-bit counterexample passed. The interrupted follow-up had inspected
average deficits and the earlier first-passage proof without new edits.
This turn completes a new positive WRITTEN result. The full Collatz goal
remains active and unresolved; no genuine blocker was encountered.

New files:
- docs/DEFICIT-LIMIT-LAW.md
- lean/DeficitLimitLaw.lean
- verify_deficit_limit_law.py
- results/deficit-limit-law/{verification.json,replay.json,DeficitLimitLaw.log}
README and ATTEMPT describe the result and its limitations.

FUNCTIONAL AND EXACT TRANSPORT:
Let m(n) be the global shortcut minimum, T(n) its first attainment,
D_m(n)=sum_(h<T(n))(1-W_h(n)), P(n)=W_T(n). Well-ordering makes T(n)
finite for every positive n; it does not identify m(n) with one. This
prefix is simple. The known packing input gives P>=exp(-8192/3).
For a source in the basin of one, D_m is the preceding lifetime D.
Initial halvings preserve (m,D_m,P).

At a first odd landing b below x, at shortcut clock i, put p=W_i and
A=sum_(h<i)(1-W_h). All preceding odd inputs exceed x and all preceding
states exceed b; some preceding EVEN states may already be below x.
Then
  T(n)=i+T(b),
  D_m(n)=A+p D_m(b)+(1-p)T(b)
        =D_m(b)+A+(1-p)(T(b)-D_m(b)).
If the prefix weights are >=1-e, this lies between D_m(b) and
D_m(b)+e T(n). For two sources with the same landing,
  |D_m(n)-D_m(n')|<=e max(T(n),T(n')),
  |P(n)-P(n')|<=e.
Packing only the odd inputs supplies
  e(x)=min(1,(8192/3)x^(-1/20)).
The finite rational algebra is kernel checked; its application to real
packing bounds remains written.

FINITE CHAINS AND LIMIT LAW:
Use alpha=1001/1000 and the LOCAL WRITTEN natural first-passage input.
For source scales in [x^alpha,x^(alpha^2)], a maximal landing coupling,
lifted to source marginals, has common finite landing and both clocks
<=L log x outside C(log x)^(-c). The old ordinary-clock L is also an
upper bound for shortcut time. No clock/landing independence is used.
Glue finite descending scale couplings Y -> Z -> B. Full links reduce
log scale by alpha; at most two partial links occur. Total failure is
<=C_1(log B)^(-c). On the good event all minimum labels agree and
  T(n_u)<=T_B+C_2 log u,
where T_B is the finite maximum minimum-attainment clock of odd starts
in [B,2B). It may be unknown and has no effective estimate here.
Summing weight-loss errors above Z, with gamma=1/(40 alpha^2), yields
  |D_m(n_Y)-D_m(n_Z)|+|P(n_Y)-P(n_Z)|
    <=C_5(T_B+1) Z^(-gamma)
outside the same failure event. FIRST fix B for the desired failure
probability, THEN send Z to infinity. Do NOT claim that
(T_B+1)B^(-gamma) tends to zero.

The common base gives tightness, and the two-scale estimate gives a
Cauchy family of joint laws of (m,D_m,P), hence a limiting probability
law for odd uniform bands. Dyadic summation and initial-halving
invariance give the same law under uniform positive integers up to X
and fixed multiplicative intervals. This uses standard finite coupling
and weak-convergence arguments, written rather than Lean checked.
The minimum marginal agrees with the previous minimum distribution.
Restriction to m=1 gives a finite limiting submeasure for known-basin
D with mass d_1. No claim d_1=1 is included, and no PLD input is needed.
Bounded truncated moments converge; untruncated moments are not proved.

PRE-ARRIVAL CONSEQUENCE:
For q=3n+2 known convergent, H(n)<=(23/3)D(q)+1. Counting these q in
[1,6*2^k+2] transfers the actual-integer tightness to
  lim_(R->infinity) sup_(k>=0) 2^(-k)
    #{2^k<=n<2^(k+1):3n+2 in basin(1), H(n)>R}=0.
First take limsup in k, then absorb finitely many early bands.
The parent need not have a certified future arrival. This statement
is weaker than a bounded mean: no integrable tail estimate is given.
Uniform integrability would suffice, but is stronger than merely a
uniform bound on first moments. The negative arrival advance and
post-arrival reversed drift remain separate open quantities.

VERIFICATION:
Final record passed 2026-10-14T13:46:26.924291+00:00. One fresh Lean
build took 0.888 seconds on 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Ten new rational finite-list
roots use only propext, Classical.choice, Quot.sound; no admissions,
native computation or warnings in the final build. These are
  deficit_append, deficit_scaled, deficit_splice, deficit_range,
  deficit_prefix_bound, splice_increase_bound, common_tail_bound,
  shared_terminal_weight_bound, deficit_chain, clock_chain.
The verification record hashes 14 files and authenticates the prior
prearrival 35, clocked-minimum 13, finite-path-packing 12, and
natural-density 2 hashes. No prior long suite was rerun.

Exact Python counts: 4095 independently replayed first arrivals,
205759 shortcut steps, 209854 prefix-splice/increment checks and the
same number of finite-product loss bounds; 2047 halving invariances;
25970 memoized recurrence links; 24570 odd-passage record checks and
24570 common-landing comparisons. Twenty-five maximal couplings have
exact marginals and mismatch equal to TV. There are 400 bounded
truncated-moment transport checks and 100 marginal clock union bounds.
A five-link gluing over 1024 starts has 766 good chains, 258 bad,
base clock 75, failure union bound 189/512; all good chain clock and
deficit budgets passed. Fourteen band means and second moments on
1<=n<16384 have exact rational enclosures of width at most 2^(-96).
Every sampled orbit actually reaches one; no hypothetical orbit's
minimum was inferred from finite fuel.

EXPLORATION AND SOURCE REVIEW:
A terminal floating scout /tmp/collatz-deficit-average-scout.cpp and
its executable scanned starts below 2^26 using memoized clocks and
floating D. Last three mean displays: 1.874136956231347,
1.873695531846466, 1.873234248957095. Display maxima about
5.083346014300823 occur on doublings of 2697; these are not certified
maxima or limit values, and 2697 is divisible by three. Do not confuse
these all-source values with the previous unit-only candidates.
No floating value is used by the new verification decisions.

The earlier natural-density note was reread against the primary Tao
v7 HTML, https://arxiv.org/html/1909.03562v7, and its existing audits.
No new gap was found in the paired-sum tilt, renewal reassembly or
summation. In particular the factor 2*m0*(2-log_2 3) incorporates the
E-prime scale; an apparent single-m0 replacement would be wrong.
No old analytic claim was upgraded to a kernel or external theorem.
There was no new external Lean build or external source-archive audit.

NEXT: obtain an integrable tail estimate or a uniform mean for the
actual pre-arrival deficit; tightness alone does not close that step.
Retain the separate negative-arrival and post-arrival drift questions.
All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes were used. Preserve user changes.


## 2026-10-14: the deficit's remaining-clock moment and its missing tail

The preceding goal turn was progress: the written deficit limiting law
and ten finite rational kernel roots were completed. Its 14 hashes were
reauthenticated at this turn's start. The full Collatz objective remains
active and unresolved; no blocker or completion claim applies.

New files:
- docs/DEFICIT-CLOCK-MOMENT.md
- lean/DeficitClockMoment.lean
- verify_deficit_clock_moment.py
- results/deficit-clock-moment/{verification.json,replay.json,two Lean logs}
README and ATTEMPT link the result and reproduction command.

EXACT IDENTITY:
For a convergent shortcut source with first arrival T=tau(n), let
ell_j=W_j-W_(j+1). Then
  D(n)=sum_(j<T)(T-1-j)ell_j.
The factor T-1-j is important: using T-j adds exactly 1-W_T.
At an odd pre-arrival target v>1, ell_j=w_v(n)/(3v+1) and
T-1-j=tau(Uv), so
  D(n)=sum_(odd visited v>1) tau(Uv) w_v(n)/(3v+1).
This is an exact finite identity, with no density or external premise.

Let B be the basin of one, and extend D_B by ZERO outside B only for
the restricted source average. This convention does not claim a finite
arrival time outside B. Define a finite-valued nonnegative observable
on the existing weight-loss space by
  G(v)=tau(Uv) if v>1 is odd and in B, and G(v)=0 otherwise;
  G(infinity)=0.
The ordinary and shortcut loss measures agree. All targets v>1 in B
are nonperiodic, and no source outside B can reach them. Hence
  D_B(n)=integral G dmu_n
for every positive n. The atom at one has G=0, so the infinitely many
known-cycle losses are not charged an arrival clock. In the finite
checks mu_n({1})=W_T and the other odd losses sum to 1-W_T.

WRITTEN MOMENT TRANSFER:
The previous WRITTEN weighted-dissipation argument gives
nu_X=(1/X)sum_(n<=X)mu_n -> mu in TV, error C(log X)^(-c).
Write d_v for its weighted FIRST-HIT density, not the lifetime D(v).
At nonperiodic odd targets mu({v})=d_v/(3v+1). Consequently
  M=integral G dmu=sum_(odd v>1 in B) tau(Uv)d_v/(3v+1)
is an extended nonnegative number. Bounded clock cutoffs satisfy
  |integral min(G,L) dnu_X - integral min(G,L) dmu|
    <=CL(log X)^(-c).
Thus M<=liminf_X mean D_B. M is not proved finite, and equality is
not justified just by TV. No equality with the first moment of the
separate D_m limiting law is claimed.

Define R_L(X)=integral (G-L)_+ dnu_X. With the stated TV limit,
  lim_(L->infinity) sup_X R_L(X)=0
iff mean D_B -> M<infinity. The converse uses convergence of full
and capped moments, then finite early source populations. This is
stronger than merely a bounded mean: a bounded mean could retain a
nonvanishing amount in rare large values. The exact clock-weighted
loss tails are now the specific missing estimate.

If A=sup_X mean D_B is finite, the q=3n+2 targets from the kth parent
band lie below 6*2^k. Their average D is at most 6A, giving
  mean_(n in band, q in B) H(n) <=46A+1.
The mean uses the full parent-band denominator. The parent need not
be known convergent. This does not control negative arrival advances,
post-arrival drift or unknown-child pairs. A bounded mean D is a
SUFFICIENT route, not shown necessary for the original H mean.

CONDITIONAL CLOCK CONSEQUENCE:
Unweighted predecessor density r_v gives r_v D(v)<=A, because D does
not decrease along a path followed backwards before arrival. Combined
with the earlier clock bound this gives
  tau(v)<=(10/3)Av/r_v+v/2 when r_v>0.
Positivity alone does not make this a uniform polynomial bound.
If additionally using the EXTERNAL reciprocal weighted-density floor
from docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md Section 2,
  d_v>=c_star/v for odd convergent units v>1,
then bounded A would force
  sum tau(Uv)/v^2 <=4A/c_star,
  sum tau(v)/v^2 <infinity
on those targets. Therefore tau(v)=o(v^2) there, and hence on all
convergent starts by initial halvings and the one-step passage of an
odd multiple of three to a unit. The external floor comes from its
unit envelope and g(v)=delta*v*d_v at nonperiodic targets. It is NOT
newly replayed or independently revalidated in this turn. This is an
optional, explicitly externally dependent implication. It proves no
clock bound without the unproved bounded-mean hypothesis.

VERIFICATION:
Final record passed 2026-10-14T14:10:41.497887+00:00. Two fresh
sequential Lean builds took 0.633 seconds total on Lean 4.33.1,
compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Seven roots
use only propext, Classical.choice, Quot.sound, with no admissions,
native computation or warnings in the final build:
  loss_age_identity, normalized_loss_age, total_nonneg, total_mono,
  total_scaled, weighted_total_bounds, capped_moment_split.
The record hashes 18 files. It authenticates the previous limiting-law
14, pre-arrival 35 and weighted-dissipation 15 hashes. Existing long
suites were not rerun. No new external Lean build or archive audit.

Exact Python replay: 8191 independent arrivals, 452032 shortcut steps,
8191 complete loss-age identities, 8191 off-by-one diagnostics, 8191
probability-mass identities, 6144 independently summed capped/tail
splits, 13025 memo recurrence links, 224339 odd loss/remaining-clock
identities, 13 authenticated band mean comparisons, and 11 finite
progression/prefix mean transfers. Directed integer rounding uses
scale 2^96; recorded intervals for sums include every term's error.
All sampled sources actually reach one; unknown basin membership is
not inferred from finite fuel.

In the last checked band [4096,8192), the exact intervals display
mean D about 1.876659341956211. Contribution from odd targets >8191
has upper display 0.003730503546312; excess remaining clock beyond
128 has upper display 0.000012269525576. Separate exact Fraction
comparisons of the recorded upper endpoints certify each <1/250.
These finite tails do not prove a uniform-in-source cutoff. The
remaining-clock tail above 256 is zero only for this finite population.
A preliminary exact identity scout on [1024,2048) also passed; its
floating displays were exploratory and are superseded by the record.

RESEARCH CONTEXT AND NEXT:
Reviewed the existing weighted-dissipation probability measure and
cached external basin manuscript. No new external assertion was adopted
as an unconditional local input. A primary-source web search located
Inselmann arXiv:2402.03276v3 (13 Aug 2024),
https://arxiv.org/html/2402.03276v3. It states the average total-clock
lower bound and a matching limit assuming tau(n)=O(log n). It does
not supply the missing upper moment and is context only, not used by
the new theorem. Prior memory mentioned v2; no novelty is claimed.

Next seek an actual bound on R_L(X), or at least on integral G dnu_X,
uniform in source cutoff. The already bounded total lost mass controls
G=1, not this remaining-clock observable. Finiteness of the limiting
series alone is necessary but does not exclude moment concentrated at
moving targets. Keep direct estimates for mean H available: proving
its sufficient mean-D bound may be stronger than necessary. The
negative arrival and post-arrival terms remain separate open questions.
All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes were used. Preserve user changes.

## 2026-10-14: whole deficit tail profiles and the common extended mean

The user resumed after an accidental interruption. Reauthenticated the
preceding records and completed the interrupted tail-profile note,
Lean file and exact verifier. The full Collatz objective remains active.

NEW FILES:
- docs/DEFICIT-TAIL-PROFILE.md
- lean/DeficitTailProfile.lean
- verify_deficit_tail_profile.py
- results/deficit-tail-profile/{verification.json,replay.json,three Lean logs}
Updated ATTEMPT.md, README.md and this memory. Earlier hashed research
artifacts were preserved; the new note closes one previously unclaimed
identification without changing the older record's historical scope.

EXACT PROFILE:
For every positive n, let m(n) be its global minimum, T(n) its first
attainment, and Q_L(n)=sum_(h<(T(n)-L)_+)(1-W_h(n)). These clocks are
finite by well-ordering, not by an assumption that m=1. The profile
belongs to c_0, is nonnegative and nonincreasing, and is preserved by
initial halvings. Put Q^B=1_(m=1)Q and D_B=Q^B_0. Then
  Q^B_L=integral (G-L)_+ dmu_n,
  0<=D_B-Q^B_L=integral min(G,L) dmu_n<=L.
The same G as in the preceding note is zero at one, at infinity and
outside the convergent odd targets. No arrival clock is assigned to
a source outside the basin of one.

For a first odd record landing b at clock i, write t=T(b), p=W_i,
A=prefix deficit, and assume prefix weights >=1-e. If L<=t, then
  Q_L(n)=A+p Q_L(b)+(1-p)(t-L).
If L>t, the landing profile vanishes and the cutoff stays inside the
source prefix. Both cases give 0<=Q_L(n)-Q_L(b)<=eT(n), for ALL L
simultaneously. Hence two sources at a common landing satisfy
  norm_infinity(Q(n)-Q(n'))<=e max(T(n),T(n')).
The common minimum also makes this valid for Q^B. Only previous odd
inputs, not every earlier even state, must exceed the passage floor.

WRITTEN SEQUENCE-SPACE LAW:
Substitute this simultaneous norm estimate into the existing finite
coupling chains. For odd source scales Y>=Z>=B0, failure probability
is C(log B0)^(-c); off failure, minima agree and
  norm(Q(n_Y)-Q(n_Z))+|P(n_Y)-P(n_Z)|
     <=C'(T_B0+1) Z^(-gamma), gamma=1/(40 alpha^2).
Fix B0 first, then send Z to infinity. Do not assume any effective
bound for T_B0 or that T_B0*B0^(-gamma) tends to zero. The laws are
Prokhorov-Cauchy on the complete separable space N_positive*c_0*[0,1].
Dyadic summation and halving invariance give the same law for uniform
positive source prefixes and fixed multiplicative bands.

This is convergence in the supremum norm topology, not just in each
coordinate. A bounded norm alone would NOT imply compactness in c_0.
Weak convergence gives uniform tightness. Compact subsets of c_0 have
uniformly vanishing coordinate tails by a finite norm-ball cover, so
for every epsilon>0,
  lim_L sup_X Pr_X(Q^B_L>epsilon)=0.
This is a probability-tail result, not a mean-tail bound. The same
statement holds for the unrestricted minimum profiles Q.

IDENTIFICATION AND OPEN MOMENT:
The limiting restricted profile q lies in c_0 and inherits the closed
shape conditions. Write Z=q_0. For fixed integer L, q_0-q_L is
bounded by L and continuous on the laws (clamp it on the full space).
Its limiting expectation equals integral min(G,L) dmu by the existing
TV law. Since q_L decreases to zero, monotone convergence gives
  E Z = integral G dmu
      =sum_(odd v>1 in B) tau(Uv)*d_v/(3v+1),
as an extended value in [0,infinity]. This DOES close the identification
left open in the preceding clock-moment note. Z is finite almost
surely, but E Z may be infinite. Source unbounded moments still cannot
be interchanged with their limit.

Pointwise, (D_B-K)_+<=Q^B_K, and
  E_X Q^B_L <=epsilon+K Pr_X(Q^B_L>epsilon)+E_X(D_B-K)_+.
Together with the uniform probability-tail decay, these prove the
equivalence of source-deficit uniform integrability, uniform mean
clock-tail decay, and source means converging to the finite common
moment. NONE of these equivalent conditions is proved. A bounded
first moment alone remains weaker than uniform integrability.

CONDITIONAL PRE-ARRIVAL IMPROVEMENT:
Let eta_k be nonfusion frequency of siblings by physical clock k+1;
the existing written coalescence bound gives eta_k->0. H vanishes
off this event. For all integer L>=0, with the full parent-band
denominator and restriction only to q=3n+2 in B,
  mean H <=((23/3)L+1)eta_k+46 sup_X E_X Q^B_L.
The factor six uses distinct child targets below 6*2^k. Under UI,
first k->infinity at fixed L, then L->infinity, would make this mean
tend to ZERO, stronger than the earlier bounded-mean consequence.
This does not bound negative arrival advances, post-arrival drift,
or unknown-child pairs. Direct mean-H estimates may still require
less than the sufficient full source-deficit UI condition.

VERIFICATION:
Final record passed 2026-10-14T14:34:11.434720+00:00. Three fresh
sequential Lean builds took 2.825 seconds total on Lean 4.33.1,
compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Eight roots
have standard axioms only, without admissions, warnings or native
computation. The record hashes 22 files and authenticates the prior
clock-moment 18, limiting-law 14, pre-arrival 35 and signed-window 34
hashes. No large earlier suite or external Lean replay was rerun.

Exact replay certifies 4095 independent first arrivals, 205759 shortcut
steps and independent losses, 213949 all-cutoff loss-age identities,
213949 profile-shape/cap checks, 32760 scalar-tail bounds, 196560 UI
splits, 6476 memoized deficit links, and 2047 whole-profile halving
invariances. Six first-odd-passage floors give 24570 landing bounds
and 24570 source-pair norm comparisons. A long-prefix representative
is used instead of always comparing against the landing itself;
22623 comparisons have positive weight loss on BOTH source prefixes.
The cutoff cases contain 398224 after-landing and 885470 before-landing
checks. There are 72 authenticated prior clock-tail comparisons.

The 1023 pre-arrival pairs have 28723 exact cost terms, 8184 sparse
tail bounds, 80 band/prefix transfers and ten prior band comparisons;
508 fused-at-prefix pairs have zero pre-arrival cost. Aggregates use
directed integer rounding at scale 2^96, never floating decisions.
For [2048,4096), the displayed mean deficit is about 1.8677929625,
and the tail beyond 128 has upper display about 0.000004124914.
That finite band has no Q_128>1/16 and Q_256=0. No uniform-in-source
tail follows from these finite observations.

NEXT:
The missing step is now an actual mean-tail or UI estimate, or a
weaker estimate restricted to rare nonfused child progressions. The
extended-mean identification by itself does not supply finiteness.
Do not count c_0 tightness, a bounded total loss, or the preceding
finite experiments as the missing integrability argument. No new
external premise was adopted, and no reciprocal density floor is
needed for this milestone. All jobs are terminal. No agents,
installations, credentials, staging, commits or other Git writes
were used. Preserve the user's changes and index.

## 2026-10-14: an all-source censored deficit at an integer logarithmic clock

The preceding goal turn was progress; its 22 manifest hashes were
reauthenticated. Investigated whether rare nonfused pairs permit a
direct pre-arrival mean estimate. Rarity alone still does not control
cost on those pairs, and no such bound was obtained. The useful change
of direction is an ALL-SOURCE finite-prefix criterion that avoids the
stronger known-basin lifetime-deficit UI assumption. Collatz remains
unresolved and the original goal remains active.

NEW FILES:
- docs/CENSORED-DEFICIT-CLOCK.md
- lean/CensoredDeficitClock.lean
- verify_censored_deficit_clock.py
- results/censored-deficit-clock/{verification.json,replay.json,three logs}
Updated ATTEMPT.md, README.md and this memory. Older research files and
verification records were preserved.

ORDINARY CLOCK AND ARRIVAL FLAG:
This note uses ORDINARY C, not shortcut U. W_t loses a factor
3v/(3v+1) at an odd input and is unchanged at an even input.
Let tau_1 be first arrival at one, infinity if absent, and define
  z_t(n)=1_(tau_1(n)>t)*(1-W_t(n)),
  A_T(n)=sum_(t<T) z_t(n).
Computing A_T requires only T steps, or earlier arrival at one.
It does not require deciding future convergence. Always 0<=A_T<=T;
for n=1 it is zero. For h_t=1_(tau_1<=t), exact accounting is
  z_t=1-h_t-W_t+h_t W_t.
The last term cannot be dropped at finite clocks. The checker includes
a bounded_censored_deficit(n,horizon) implementation which always
finishes within that finite horizon.

THE MASS:
Let B be the basin of one and r_B its existing natural density. Let
mu be the WRITTEN TV limit of whole-orbit loss probability measures,
d=mu(infinity), and b=mu(odd states outside B). Exactly at each source,
  mu_n(odd states in B)=1_B(n),
  mu_n(odd states outside B)=1_(outside B)(1-W_infinity(n)).
TV therefore gives b=1-r_B-d and 0<=b<=1-r_B. The mass b includes
lost weight on both escaping and hypothetical additional cyclic
components. It differs from d, the unlost escape weight.

WRITTEN PHASE AND INTEGRATED LIMIT:
Put kappa=3/log(4/3), with natural logarithms. Existing written results
give, at floor(c log X), hit proportion ->0 below kappa and ->r_B above;
mean W ->1 below and ->d above. The mean of h_t W_t tends to zero on
both sides. Above kappa, choose kappa<c'<c: arrivals by c' log X have
cycle weight at most (3/4)^floor((c-c')log X/3+O(1)), and arrivals
between the two clocks have asymptotically zero proportion. Hence
  mean z_floor(c log X) -> b*1_(c>kappa), c !=kappa.
The instantaneous critical value remains unspecified.

Define Phi_X(c)=mean A_floor(c log X)/log X. Integrating the bounded
step function f_X(u)=mean z_floor(u log X) over [0,c] differs from
Phi_X(c) by at most 1/log X. Dominated convergence yields
  Phi_X(c) -> b*(c-kappa)_+ for EVERY c>=0,
including zero at c=kappa. The finite Lipschitz error 1/log X makes
convergence uniform on each compact coefficient interval. No lifetime
deficit first moment or UI enters this bounded-integration argument.
Testing at or below kappa cannot distinguish b=0 from b>0.

Two important modifications would lose the desired criterion:
- WITHOUT the arrival flag, the normalized mean limit is
  (1-d)*(c-kappa)_+, positive above kappa under full convergence.
- Restricting the censored average to sources in the known basin gives
  zero at every coefficient, even if b>0. Below kappa use the all-source
  integrand bound; above it use r_B minus the clocked hit proportion.
Thus the new open estimate must include all sources, not only known B.

POINTWISE IMPLICATION AND EXTERNAL PREMISE:
For a nonconvergent source with global minimum m>1, m is odd and
W_infinity<=3m/(3m+1). The first odd step from m supplies this bound,
regardless of the accumulated earlier weight p<=1. If pi_m is the
minimum density, b>=sum_(1<m<=H) pi_m/(3m+1). The minimum law has
total mass one, so b=0 iff r_B=1 under the written local inputs.

External PLD for EVERY positive unit target then makes b=0 equivalent
to full Collatz, including cycle exclusion. A nonconvergent orbit
reaches a positive unit v; its predecessors all remain nonconvergent
and have minimum <=v, yielding b>=r_v/(3v+1)>0. This uses no uniform
reciprocal density floor, only positivity for that fixed target.
The earlier 389-module source replay remains historical evidence.
This turn authenticated its local provenance records, not a fresh
external source build or a new rehash of all 389 external objects.
The previously recorded temporary source absence remains unchanged.

INTEGER CLOCK:
At X=2^k, T=8k is above the transition because
  4^8-2^3*3^8=13048>0.
Thus
  (1/(k*2^k))*sum_(n<=2^k) A_(8k)(n)
     ->(8-3 log2/log(4/3))*b.
With the stated inputs, proving this sequence tends to ZERO would
settle full Collatz. Its zero limit is NOT established here. This is
a finite-prefix mean criterion, not a claim to have proved its missing
bound. There is no effective convergence rate from the written inputs.

VERIFICATION:
Final record passed 2026-10-14T15:00:47.670099+00:00. Three fresh
sequential Lean builds took 4.018 seconds total on Lean 4.33.1,
compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Ten roots
use standard axioms only (the closed integer comparison uses none),
with no admissions, warnings or native computation. These prove finite
rational accounting, cutoff and cap comparisons, positive-loss algebra
and the integer clock margin, not the analytic limits or the zero value.
Twenty files are hashed. Prior local records authenticate 15 weighted
dissipation, 13 clocked minimum, 22 tail-profile and 31 known-basin
trace hash entries. Earlier large suites were not rerun.

Exact Python checks: 16384 independent complete first arrivals;
1467643 ordinary weight steps; 16384 ordinary/shortcut clock and
deficit comparisons; 25970 memoized deficit links; 16384 independent
bounded-prefix computations at clock 112; 28800 every-clock censor
and known-cycle comparisons; 218240 population source/clock pairs;
50 exact population accounting enclosures; 25 comparisons against
authenticated older finite weight means. All aggregate intervals use
directed integer rounding at scale 2^96, with no floating decisions.
At clock 112, 5541 starts through 16384 remain alive, but each later
arrival is separately checked. These are not counterexamples.

For the T=8k rows with k=6,8,10,12,14, the displayed upper values of
mean A_T/k are approximately .1821874, .1784645, .1661004, .1537981,
.1388862. At k=14 the unnormalized mean A_112 is about 1.9444064;
the uncensored mean divided by k is about 2.1963352. These are finite
values with exact enclosures, not certified estimates of b or a trend
that can be extrapolated.

RESEARCH CONTEXT AND NEXT:
A primary-source search rechecked Inselmann arXiv:2402.03276v3,
https://arxiv.org/html/2402.03276v3 (13 Aug 2024). Its matching average
total-clock upper limit assumes tau(n)=O(log n); it supplies no missing
unconditional upper bound here. It was context only, not a proof input.
Other search hits on polynomial analogues and finite computation were
not adopted as integer-Collatz results.

The next useful full-goal estimate is sum_(n<=2^k) A_(8k)(n)=o(k2^k).
Seek an actual bound for these finite prefixes, including sources not
yet known to converge. A bound only on the restricted known-basin
deficit, or observing finite survivor proportions, does not suffice.
The direct rare-pair pre-arrival mean remains an alternative open
route. All jobs are terminal. No agents, installations, credentials,
staging, commits or other Git writes occurred. Preserve user changes.

## 2026-10-14: exact censored progression transport and failed finite bounds

Resumed after the user's accidental interruption. The preceding completed
goal turn was progress; its 20 censored-clock manifest entries were
reauthenticated. The interrupted work had already captured the native
k=20 census. Its source, binary and output hashes matched. The integrated
checker then reproduced the same output and added the independent census
and formal transport. This is a finite obstruction to specific proposed
bounds, not the missing all-source asymptotic estimate. Collatz remains
unresolved and the full research goal stays active.

NEW FILES:
- censored_progression_census.rs
- verify_censored_progression_transport.py
- lean/CensoredProgressionTransport.lean
- lean/CensoredProgressionCertificates.lean
- docs/CENSORED-PROGRESSION-TRANSPORT.md
- results/censored-progression-transport/{verification.json,census.json,
  replay.json,native-k17.json,native-k20.json,independent-k17.json,
  two native provenance records,two Lean logs}
Updated ATTEMPT.md, README.md and this memory. No existing research
source or earlier verification record was changed.

EXACT FINITE RECURRENCE:
All clocks are ORDINARY. L_t(n)=min(t,tau_1(n)); the minimum is t if
there is no arrival. A_t sums 1-W_h at alive input clocks h<L_t.
Even transport is A_(t+1)(2n)=A_t(n). For n>=1 and q=3n+2, the
odd source follows 2n+1 ->2q ->q, with retained factor
  r=(2q-1)/(2q),
so A_(t+2)(2n+1)=(1-r)+r A_t(q)+(1-r)L_t(q)
                  =A_t(q)+e_t(q),
  e_t(q)=(1+L_t(q)-A_t(q))/(2q).
Since L_t-A_t is the sum of alive weights, e is positive and
  1/(2q)<=e_t(q)<=(t+1)/(2q).
This includes clock zero, arrivals exactly at the boundary, and alive
sources; there is no assumption about a later first arrival. The odd
source one is excluded from this formula and contributes zero in sums.

Define B_t(N)=sum_(n<=N) A_t(n), F_t(N)=B_t(N)/N,
P_t(X)=mean_(n<=X) A_t(3n+2), E_t(X)=sum_(n<=X)e_t(3n+2), and
delta_t(X)=P_t(X)-F_t(3X+2). There are exactly X progression terms,
from 5 through 3X+2. The reference is all sources 1..3X+2.
Parity splitting gives the KERNEL finite identity
  B_(t+2)(2X+1)=B_(t+1)(X)+sum_(n<=X)A_t(3n+2)+E_t(X).
The WRITTEN normalized form is
  (2X+1)F_(t+2)(2X+1)
    =X F_(t+1)(X)+X F_t(3X+2)+X delta_t(X)+E_t(X).
The WRITTEN harmonic bound is E_t(X)<=(t+1)H_X/6
  <=(t+1)(1+log X)/6.
The explicit affine correction E and the sampling error X delta must
remain separate; the bound on E is not automatically a bound on delta.

EXACT FINITE COUNTEREXAMPLES TO PROPOSED BOUNDS:
For X=2^20=1048576, Y=3145730 and t=160, directed intervals certify
  delta_t(X)>9t/X>0,
  X delta_t(X)>8 E_t(X).
Decimal diagnostics only: delta about .00138426786795,
X delta/t about 9.07193790, E about 172.30790118,
and X delta/E about 8.42393212. At scale S=2^64, raw endpoints are
  progression sum lower P-=35531119056706020611884338,
  prefix sum upper B+=106513097985271158323620897,
  correction sum upper E+=3178519754951037415201.
The certificate checks Y P->X B++9tYS and Y P->X B++8Y E+.
These are kernel arithmetic comparisons of NATIVE census endpoints,
not a kernel derivation of those endpoints.

At X=2^17=131072, Y=393218 and t=136, both the native and independent
Python censuses give delta>2t/X; X delta/t is about 2.41816135.
Thus P<=F, delta<=9t/X, and X delta<=8E fail as universal finite
inequalities. Do NOT claim failure of all constants, all O(t/X), all
O(t log X/X), all multiples of E, or an eventual bound after some
unspecified threshold. The all-source zero-limit criterion is untouched.

VERIFICATION AND PROVENANCE:
Final record passed 2026-10-14T15:36:43.849288+00:00. Two fresh sequential
Lean 4.33.1 builds took .686 seconds total, using compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Eight actual-map roots use
standard axioms only. They define ordinary C, its rational weight
factor, finite alive clock, and deficit from arbitrary initial weight;
they prove scaling, even and odd transport, odd loss, correction,
deficit/correction bounds, and the finite parity population identity.
Three generated closed integer comparisons use no axioms. No admissions,
warnings, native_decide or native proof reduction occur in these roots.
The full census is NOT kernel certified.

Native checked-overflow Rust 1.98.1 ran sequentially at k=17 and k=20,
taking 41339617 and 396719184 ordinary steps respectively. At k=20,
132829174 steps were odd and 1169637 sources were alive at cutoff160.
Alive is only a finite arrival flag, not nonconvergence evidence.
Native weight intervals propagate floor/ceiling products at scale2^64;
deficit and explicit correction sums use directed integer rounding.
Compiler, command, source/output/binary hashes and timings are retained.
The temporary build binaries need not persist to replay the commands.

The independent Python census uses unbounded integers and at each alive
clock reconstructs W=n*3^odd/(2^even*current_state), not the native
propagated intervals. At k=17 its narrower sum intervals lie within the
native intervals. Its 41339617 ordinary steps, 13876677 odd steps,
150471 alive sources and all population counts match. The independent
census took 10.364 seconds. There is NO full independent Python replay
of the k=20 population. No verification decision uses floating point.

The census stage passed 2026-10-14T15:32:28.880166+00:00 and was then
reused after hash authentication for the final manifest. The default
verifier reruns it; --census-only saves this stage and --reuse-census
authenticates it before fresh kernel builds and Fraction replay.
Sixteen files are hashed by the final manifest; the preceding
censored-clock record's 20 entries were also authenticated.

Separate Fraction-product replay: 4290 bounded prefixes, 273403 actual
weight steps, 132096 even transport checks, 132096 odd transport and
correction checks, and 42 exact population identities. The odd checks
include 71541 alive-child and 60555 arrived-child cases. All parent
indices 1..1024 and cutoffs0..128 are included. No later arrival is
needed for these checks.

NEXT AND LIMITS:
The remaining estimate is still sum_(n<=2^k) A_(8k)(n)=o(k2^k).
The exact recurrence now isolates the progression average that a direct
induction would have to control. Seek an actual estimate strong enough
for that recurrence, or another direct all-source argument. Failure of
the tested constants does not exclude the whole approach. The earlier
known-basin UI and direct rare-pair bounds remain alternative open work.
No external density theorem or asymptotic premise enters this finite
transport or obstruction. The earlier proposed zero-limit equivalence
keeps its separate WRITTEN clock/weight and EXTERNAL PLD dependencies.
No fresh external source replay or literature audit was performed.
All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes occurred. Preserve user changes.

## 2026-10-14: clocked progression mixing and a uniform logarithmic-power error

The previous goal turn was progress: exact actual-map transport and
finite counterbounds were saved. Its 16 manifest entries were freshly
authenticated. This turn sought an estimate that can be used in that
recurrence rather than testing another small constant. It obtains a
WRITTEN asymptotic progression estimate, with finite algebra and replay
checked separately. The all-source zero limit and full Collatz remain
unresolved; the original research goal remains active.

NEW FILES:
- docs/CLOCKED-PROGRESSION-MIXING.md
- lean/ClockedProgressionMixing.lean
- verify_clocked_progression_mixing.py
- results/clocked-progression-mixing/{verification.json,replay.json,three logs}
Updated ATTEMPT.md, README.md and this memory. The preceding research
sources and verification records were preserved.

WRITTEN QUANTIFIED RESULT:
For delta_t(X)=mean_(n<=X) A_t(3n+2)-mean_(n<=3X+2) A_t(n),
  for every R>0 there are C_R,X_R such that
  |delta_t(X)|<=C_R*t/(log X)^R for all X>=X_R and every finite t>=0.
All clocks here are ORDINARY; no assumption of eventual arrival is made.
Analogous bounds C_R/(log X)^R hold uniformly in t for the progression
discrepancies of s_t=1_(tau_1>t) and z_t=s_t(1-W_t).
In particular at X=2^k,t=8k the absolute, unnormalized A discrepancy is
O_R(k^(-R)) for every R, after using exponent R+1 in the displayed bound.
The constants and thresholds are not made effective. This is weaker in
X than O(t/X); it is compatible with the prior exact finite violations.

SOURCE CONGRUENCE AND FIXED ENDPOINT:
For a Syracuse word a of length n and total S, write
  Aff_a(N)=3^n 2^(-S)N+F_n(a), B=2^S F_n(a) integer.
Requiring the preimage N of an odd M to satisfy N=r mod 3 strengthens
the usual M=F_n mod 3^n condition to
  M=V_(n,r):=F_n+3^n 2^(-S)r mod 3^(n+1).
For r1 choose c=2; for r2 choose c=1, so 2^(-c)=r mod 3. Then
  F_(n+1)(c,a)=F_n(a)+3^n 2^(-S-c)=V_(n,r) mod 3^(n+1).
Under reversal this is the usual offset X_N with its LAST valuation
fixed to c, and the preceding N-1 valuations still independent Geom(2).
Its reduction modulo3^m for m<=n is exactly the ordinary F_n marginal,
jointly with S. Do not drop the conditioning on the valuation sum.

WRITTEN FOURIER AND COLLISION EXTENSION:
For odd N, pair the first N-1 coordinates. The fixed final-coordinate
term and the sum tilt are unit phases after conditioning on pair totals.
The original paired absolute product bound is unchanged. For even N,
condition on the first coordinate a and use
  X_N^c=2^(-a)(1+3X_(N-1)^c).
This reduces to odd length at primitive modulus3^(N-1), uniformly in a.
It avoids discarding an uncontrolled pair factor. Integrate the tilt
to obtain uniform UNNORMALIZED fixed-sum Fourier bounds; never divide
by the possibly small probability of an exact sum.

In the collision/Plancherel proof, conditioning on the endpoint costs
at most 2^c in exceptional-event probabilities. The first entropy block
ends near .7925 N and is unchanged. The independent tail either retains
the fixed endpoint, when the new Fourier bound applies, or loses it
under a lower-modulus projection, when an ordinary fixed-sum mixture
applies. Each visible Fourier block still has length comparable to N.
Lower-level projected joint laws are mixtures of ordinary fixed-sum
laws, so the preceding local joint-mixing argument finishes the proof.
This analytic extension is WRITTEN, not kernel formalized or peer reviewed.

SAME-SCALE MARKED PASSAGE COMPARISON:
Take alpha=1001/1000, y=x^alpha and odd sources on [y,2y), either uniform
or conditioned to source residue r1 or r2 modulo3. Retain the mark
(b,I), with b the first odd landing <=x and I its ORDINARY clock.
The marked TV difference is O_R((log y)^(-R)) for every fixed R;
nonentry has probability O(x^-c). The early dyadic valuation estimate
survives the source residue restriction by elementary coprime-modulus
counting. An expanded clock window covers the entire narrow source
interval; all discarded valuation and window errors are stretched-
exponentially small in log x, hence smaller than any fixed log power.

In the preimage formula, n is the Syracuse passage count, n'=n-m0,
s is the initial word sum, and M has exactly m0 remaining Syracuse
steps to first passage. The ordinary clock is exactly
  I=n+s+S_m0(M).
Thus every bounded test of (b,I) can be retained as a test of (n,s,M).
For fixed(n,s), the source restriction changes the residue modulus
from 3^n' to 3^(n'+1), and source count from K_y to K_(y,r).
Both counting coefficients remain uniformly bounded. After smoothing
to 3^m0, the joint laws agree exactly, while their scalar ratio is
  K_y/(3K_(y,r))=1+O(1/y).
There are only O((log x)^(3/2)) relevant (n,s) pairs; the arbitrary-power
joint mixing absorbs this number. No summation over the passage clock
is needed to identify the common main term.

This SAME-SCALE comparison does NOT use the renewal lemma, a local
limit theorem, or the irrationality exponent forlog_2 3. Do not apply
its arbitrary inverse-log-power rate to the earlier DIFFERENT-SCALE
stabilization, whose phase reassembly is a separate argument.

TRANSFER TO EVERY FUTURE CUTOFF:
Lift a maximal marked coupling to sources. On its good event both
sources reach the same b at the same I. Finite-path packing gives all
prefix weights in [1-epsilon_x,1], epsilon_x=min(1,(8192/3)x^(-1/20)).
Only odd prefix inputs need to exceed x. No repeated state occurs
before a finite first passage. For any t, let a be the deficit through
min(t,I), p the retained weight at I, d=A_((t-I)_+)(b), and
l=L_((t-I)_+)(b). Then
  A_t(source)=a+p*d+(1-p)*l,
  0<=A_t(source)-d<=epsilon_x*t.
Both coupled sources lie in that same interval. Their deficits differ
by at most epsilon_x*t simultaneously for all t, their arrival flags
agree at all times, and their censored cells differ by at most epsilon_x.
On the bad event use the caps t and1. This gives the uniform bounds on
odd blocks without any future-convergence assumption.

For all integers, split by the initial v2=a and use the same a in the
coupling. The conditioned odd part has residue 2*2^(-a) mod 3, a unit.
Discard a>(log_2 y)/2 at mass O(y^-1/2); retained odd scales are >=sqrt y.
Mixture-weight errors total O(log y/y). Then dyadically decompose the
prefix 1..Y down to sqrt Y, with weighted errors and a discarded O(Y^-1/2)
mass. At Y=3X+2, conditioning on residue 2 includes source 2 and X+1 terms;
the desired progression omits 2. Renormalization costs<=t/X (or1/X).
These errors all fit every fixed inverse logarithmic power.

WHY THE ALL-SOURCE ZERO LIMIT IS STILL OPEN:
At t~log X the new progression error and E_t(X)/X both tend to zero.
But the bulk profile H_t(N)=b(t-kappa log N), above the critical clock,
obeys 2H_(t+2)(2X)=H_(t+1)(X)+H_t(3X) for ANY b, since
  3-kappa log(4/3)=0.
This is only a bulk algebra check, not a constructed orbit law or a
proof that the estimate can never help. It shows why comparing leading
coefficients alone does not force b=0. Control of the full iteration
and its small-scale boundary data, or another all-source argument,
remains necessary. Existing phase-law b=1-r_B-d is still undetermined.

VERIFICATION:
Final finite record passed 2026-10-14T16:04:59.284994+00:00. Three fresh
sequential builds took .917 seconds total on Lean 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Ten new finite roots use only
standard axioms, with no admissions, warnings or native proof reduction.
They prove integer inverse/seed relations, affine algebra, matched-clock
window/cell bounds, finite coupling sums and the neutral bulk identity.
They do NOT prove Fourier decay, marked mixing or the asymptotic bound.
Fifteen files are hashed. The prior transport's 16 entries were validated.
A later documentation-only wording clarification refreshed that note's
hash with an explicit review entry; completed finite checks were reused.

Exact Python replay:

- 19,530 affine/modular/reversal checks;
- 39,060 seeded offset and pointwise low-marginal checks;
- 175,770 cleared source-residue equivalences;
- 270 exact joint low-marginal comparisons;
- 168 conditional pair-convolution identities;
- 6,660 even-length head-removal identities;
- 2,688 independently computed first odd passages, 76,328 ordinary steps;
- 95 distinct pairs with common landing AND ordinary clock;
- 285 bounded prefixes, 23,340 additional weight steps;
- 12,797 all-cutoff deficit/cell/arrival checks, including 3,582 before
 landing, 9,215 at/after landing, and 95 exact landing boundaries.
The geometric-word enumeration truncates each random valuation at 5
and records exact omitted mass 1-(31/32)^n. These finite oscillations
and passage TVs are not a test of the asymptotic regime or constants.
No floating-point decisions or Monte Carlo enter this verification.

EXTERNAL REVIEW AND NEXT:
Rechecked primary source https://arxiv.org/html/1909.03562v7,
Tao, 16 July 2026 version, Sections 5, 6, 7.1. The published inputs and
proof structure are distinguished from the new local written deduction.
No external PLD premise is needed for this progression estimate, and no
external Lean source replay was performed. The earlier zero-limit/full-
Collatz equivalence keeps its own written and external dependencies.
The next task is to exploit the small progression error through the full
recurrence without silently assuming boundary convergence or b=0.
All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes occurred. Preserve user changes.

## 2026-10-14: cutoff descent and all logarithmic moments of the minimum

The user resumed after an accidental interruption. The unfinished
CutoffDescent.lean argument was recovered, its one compilation error
in the even population proof was fixed, and the written argument and
independent verification were completed. The preceding progression
mixing milestone was progress; this turn strengthens its consequence
for global minima. It does not settle the all-source censored-deficit
zero limit. Collatz remains unresolved and the research goal is active.

NEW FILES:
- docs/MINIMUM-LOG-MOMENTS.md
- lean/CutoffDescent.lean
- verify_cutoff_descent.py
- results/cutoff-descent/{verification.json,replay.json,two build logs}
Updated ATTEMPT.md, README.md and this memory. Prior research sources
and verification records were preserved. The Git index hash remained
f852ffcf0641b616658fa46c94d16cb37a86db08b4014fb414a2c4a2fa426a63.

WRITTEN RESULT AND ITS INPUT:
For m(n)=min_t C^t(n), f_H(n)=1_(m(n)>H), F_H(N)=mean_(n<=N)f_H(n),
  for each r>0, sup_N F_H(N)<=C_r (log H)^(-r), H>=2.
The constants and thresholds depend on r and are not effective here.
The preceding marked source-class coupling has a common first odd
landing b that is a strict record. Thus m(source)=m(b) on its good
event, simultaneously for all H, even when H exceeds the passage floor.
Initial halvings preserve the minimum. The same source decomposition
and omission of source2 give
  |mean_(n<=X) f_H(3n+2)-F_H(3X+2)|<=A_R (log X)^(-R),
uniformly in H, for every fixed R and sufficiently large X.
This uses the preceding local WRITTEN same-scale progression mixing;
it is not a new theorem attributed to Tao or a kernel mixing proof.
No external predecessor density or different-scale renewal estimate
is used in this new tail deduction. No weight-retention bound is
needed to transport the minimum label itself.

ACTUAL MAP AND AUXILIARY CUTOFFS:
  f_H(2n)=f_H(n),
  f_H(2n+1)=1_(2n+1>H) f_H(3n+2)<=f_H(3n+2),
  f_H(n)=0 for n<=H.
Do not omit the killed odd boundary factor. Let a=floor(N/2),
l=floor((N-1)/2), b=3l+2. Parity splitting gives
  F_H(N)<=(a/N)F_H(a)+(l/N)F_H(b)+(l/N)delta_H(l)
         <=[F_H(a)+F_H(b)]/2+|delta_H(l)|/2.
For N>=9, l>=N/3>=sqrt N; using R=r+1 gives error
K_(r+1)(log N)^(-r-1), with K_(r+1)=2^r A_(r+1), for all N>H
once H>=max(9,3X_(r+1)). The boundary mean is exactly zero.

The fair auxiliary chain chooses a or b until its cutoff is <=H.
It is not a random model or proof of termination of a Collatz orbit.
For even N, 4ab=3N^2-2N; for odd N, 4ab=3N^2-2N-1.
Thus mean log cutoff decreases by at least d=.5log(4/3)>0.
For N>H>=3, both children are >=H/2 and b>N. Finite drift summation
gives E(tau wedge J)<=log(2N/H)/d. Hence E tau is finite and the
auxiliary survival remainder tends to zero for each fixed initial N.

SUMMING THE ERRORS:
Convexity of s^(-r) and the negative log drift imply
  P[(log n)^(-r)](N)-(log N)^(-r)>=rd(log N)^(-r-1).
Use V_H(n)=[log(max(n,H/2))]^(-r), which agrees at every active state
and its children and is bounded by [log(H/2)]^(-r). Finite telescoping
bounds the expected occupation of (log N_j)^(-r-1) by
  [log(H/2)]^(-r)/(rd).
Unroll the mean inequality, bound the terminal contribution by auxiliary
survival probability, then let depth tend to infinity separately for
each initial N. The resulting bound is independent of N, so taking
the supremum afterwards is legitimate. Enlarging constants handles
the finitely many smaller floors and proves the stated log-power tail.

For independent rational testing, 8ab<=3N(a+b) also gives
  P(1/n)(N)-1/N>=1/(3N).
The stopped reciprocal potential min(1/n,2/H) yields
E sum_(j<tau wedge J)1/N_j<=6/H at every finite depth.
This finite rational budget does not formalize the log convexity step.

MOMENTS AND LIMITATIONS:
With Z=log m(U_N), the tail is <=B_R u^(-R) for Z>u. For p>0,R>p,
  E[Z^p 1_(Z>L)]<=B_R R/(R-p) L^(p-R)
for large L, uniformly in N. Every fixed log-minimum power is therefore
uniformly integrable. Using the earlier WRITTEN existence of the minimum
law pi additionally identifies the limit as sum_a pi_a(log a)^p<infinity.
That limit-law input is not needed for the tail or uniform integrability.

These are not moments of arrival time or lifetime deficit D, nor
positive power moments of m itself. At a fixed small floor the bound
is a generally positive, unspecified number. Sending r to infinity
while fixing constants and thresholds is invalid. A fixed non-one
minimum for a hypothetical cycle or divergent orbit is compatible with
the estimate. Neither pi1=1 nor the required all-source zero limit is
proved. The previous known-basin deficit UI problem remains open.

VERIFICATION:
Final record passed 2026-10-14T16:32:38.766012+00:00. Two fresh sequential
Lean 4.33.1 builds took .950 seconds, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Sixteen new roots use only
propext, Classical.choice and Quot.sound, with no warnings, admissions,
or native proof reduction. The noncomputable infinite-survival predicate
is used only for implications and finite population statements; no
positive infinite-survival instance is asserted. The finite stopping
and potential lemmas are rational. All analytic limits remain written.
The manifest hashes 12 files. The prior mixing's 15 and transport's 16
manifest entries were authenticated, without rerunning their censuses.

Independent exact replay:
- 6,146 direct ordinary prefixes, 798,980 ordinary steps;
- 2,377,728 even and 2,377,728 killed-odd finite survival identities;
- 1,565 nontrivial killed-boundary cases and 1,800 shifted population
  splits/bounds, across nine floors and clocks through 130;
- 516 first odd strict records, 33,540 finite minimum equalities and
  167,700 threshold comparisons, including thresholds above the floor;
- 99,998 integer product/reciprocal checks and 698,623 overshoot checks;
- 15 auxiliary chains through depth12, 195 distribution-versus-recursion
  agreements and finite unroll/budget checks, 2,063 active expansions.
At clock128, 1,208 of the 6,146 prefixes have not reached one. These
are finite live prefixes, not infinite-survival claims; no later
arrival decision was used. All verification decisions are exact.

NEXT:
This closes the minimum-tail iteration, not the censored-deficit
iteration. A useful next direction is to retain the time shifts and
boundary terms in that latter recurrence, or audit the local analytic
mixing premise independently before relying on stronger consequences.
Large-minimum tightness alone does not control arbitrary clocks at
the finitely many remaining states. No new external theorem, external
Lean replay, agents, installations, credentials, staging, commits, or
other Git writes occurred. All processes are terminal.

## 2026-10-14: audit of marked preimages and uniform-source endpoints

The previous goal turn was progress: the conditional minimum log-tail
argument and finite cutoff proofs were completed. Its 12 manifest
entries were freshly authenticated. This turn audited the analytic
premise's finite passage bridge instead of deriving another consequence
from it. No contradiction was found in retaining the ordinary clock.
The full analytic mixing estimate is still neither kernel formalized
nor independently peer reviewed. The original research goal is active;
the all-source zero limit and Collatz remain unresolved.

NEW FILES:
- docs/MARKED-PREIMAGE-AUDIT.md
- lean/MarkedPreimageAudit.lean
- verify_marked_preimage_audit.py
- results/marked-preimage-audit/{verification.json,replay.json,three logs}
Updated ATTEMPT.md, README.md and this memory. Prior research sources
and manifests were preserved. No index changes were made; its SHA256
remains f852ffcf0641b616658fa46c94d16cb37a86db08b4014fb414a2c4a2fa426a63.

PRIMARY SOURCE REVIEW:
Reopened https://arxiv.org/html/1909.03562v7 and inspected Lemma2.1,
Proposition5.2 and its event-equivalence proof, Section6's initial/tail
factorization at a fixed partial valuation sum, and Section7's paired
absolute-product bound. The published passage proposition is for
log-uniform sources and unmarked landing sets. It does not by itself
assert the local uniform-source clock-marked extension. The proof's
event equivalence permits a bounded marked test; the uniform interval
replacement still needs its own endpoint counting argument.

No lost independence was found in the two local analytic modifications:
after fixing the initial sum l, a total sum s imposes only tail sum s-l;
after conditioning on pair totals, the total-sum tilt is a unit phase.
For a fixed final valuation, the early collision block remains unchanged
and the tail law is treated as in the preceding note. These observations
are a source-based written audit, not a new kernel Fourier theorem or
a claim of external endorsement. No external Lean replay was performed.

NEW KERNEL INVERSION AND CLOCK RESULTS:
For a positive word w of length k and sum s, define its integer numerator
by B_[]=0 and B_(a::v)=3^len(v)+2^a B_v. The cleared equation
  2^s M=3^k N+B_w
with M odd is equivalent to an actual chain of odd positive integers
2^(a_i) N_i=3N_(i-1)+1. The Lean proof extracts the first integer quotient
using coprimality of powers of two and three and then applies induction.
Odd power-of-two factorization gives uniqueness of the word and endpoint
for a fixed source and length. The exact ordinary clock is k+s.

If the intermediate state M first crosses the odd floor after m Syracuse
steps and tail valuation sum sigma, the full mark is (b,k+s+m+sigma)
provided no earlier odd passage occurred in the prefix. The ordinary
first-passage splice and landing identity are kernel proved. Thus an
arbitrary bounded clock test is a function of (k,s,M), without retaining
the rest of the word after grouping by residue and total sum.

WHY THE PREFIX PASSAGE CONDITION IS NECESSARY:
The exact odd path is 19->29->11->17->13, with valuation word [1,3,1,2]
and ordinary clocks [0,2,6,8,11]. At floor16, source19 first crosses at
11 at clock6. The intermediate state17 first crosses at13 after clock3.
The prefix word [1,3,1] has |S_j-2j|<=1 but splicing its clock8 with3
does not give a FIRST passage from19. This witness is kernel checked.
It refutes deleting the earlier-passage condition, NOT the existing
argument, which retains an intermediate-height buffer.

EXPLICIT SUFFICIENT HEIGHT CONDITION:
If every prefix partial sum obeys |S_j-2j|<=E, then every suffix has
multiplicative coefficient <=4^E and offset <=3^k. Consequently
  M<=4^E N_j+3^k
at every prefix odd state N_j. The strict bound M>4^E H+3^k forces
every N_j>H. Even states exceed their next odd endpoint. The rational
envelope implication is kernel proved; the suffix coefficient estimate
is written and tested exactly on the finite words.

In the analytic windows, E=ceil((log x)^.6), k<=n0, and
  M>=x(4/3)^m0 exp(-(log x)^.7).
The positive linear term m0 log(4/3) in log(M/x) eventually dominates
both sublinear logarithmic powers; also 3^k/x decays. Thus the existing
height window supplies the sufficient condition at all sufficiently
large scales. No effective starting scale is computed.

UNIFORM INTERVAL REPLACEMENT:
Let F=B_w/2^s, N=2^s(M-F)/3^k, U=2^sM/3^k and F/M<=eta<1.
Then (1-eta)U<=N<=U. Different membership of N,U in [y,2y) forces N
into [(1-eta)y,y) or [2(1-eta)y,2y). This endpoint localization is
kernel proved, with half-open endpoints. At fixed k, unique inversion
makes (word,M)->N injective. The change is bounded by actual boundary
sources, not by the number of possible valuation words.

On a source lattice of spacing d=2 or 6 there are at most 3 eta y/d+2
such sources, and K=y/d+O(1) source points in the original band. Thus
the per-length normalized marked error is O(eta+1/y). The analytic
F/M<=x^(-.8) estimate and O((log x)^.8) lengths give a power-small
total error. Restricting to a class modulo3 changes both spacing and
normalization by three, with no new exponential word factor.

Grouping by s and by the residue F mod3^k, or
F+3^k2^(-s)r mod3^(k+1) for source class r, is exact. The factor
2^s/K cancels the geometric word weight 2^(-s). An arbitrary bounded
mark test remains inside the endpoint count, whose coefficient stays
uniformly bounded in the analytic support. The same coarse-law
comparison and normalization ratio K_y/(3K_yr) then apply as before.

FINITE VERIFICATION:
Final record passed 2026-10-14T16:50:39.811090+00:00. Three fresh
sequential Lean 4.33.1 builds took 2.379 seconds; compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Eleven new roots have only
propext, Classical.choice and Quot.sound, with no admissions, warnings
or native proof reduction. The manifest hashes 14 files and authenticates
the prior cutoff-descent's 12 and clocked-progression's 15 manifest entries.

Exact Python checks:

- 18,374 forward source prefixes, 100,830 Syracuse steps;
- 9,088 tail prefixes and 248 selected forward sources;
- 34,573 inverse integrality and 103,719 source-residue comparisons;
- 1,096 recovered actual words and ordinary first-passage marks;
- 3,918 suffix envelope checks and 20,591 ordinary replay steps;
- 52 complete forward/inverse marked-law agreements;
- 52 complete fixed-total/residue reassembly agreements, 3,464 terms;
- 208 boundary-source injection checks, including a nonzero change.

Thirteen populations use floors 32, 64, 128, tolerances 1, 2 and tail
lengths 1, 2, plus a deliberate rational source endpoint. Every word
satisfying its finite partial-sum condition is enumerated; there is no
extra hidden valuation truncation. With tolerance 1 the word counts at
lengths 1..4 are 3, 8, 21, 55; with tolerance 2 they are 4, 14, 47, 155.

The original power-of-two bands had no changed endpoint membership.
To exercise this case, the final population uses floor 32 and
y=5455/6=909+1/6. Word [3], endpoint 341 has actual source 909 and
unshifted source 909+1/3, crossing that lower band boundary. The exact
complete marked L1 discrepancies are 1/454 unrestricted and 1/151 in
source class 0; the two unit-class discrepancies are zero. The refined
finite eta=259/32768 gives actual boundary counts 11 unrestricted and 4
in class 0. These finite errors do not test the asymptotic mixing rate.

NEXT AND LIMITS:
The finite passage bridge is better supported, but neither the tilted
Fourier estimate nor the collision/Plancherel extension has been kernel
formalized. No effective mixing constant, all-source zero limit, or
escape/cycle exclusion follows from this audit. Return to the exact
censored-deficit recurrence with its time shifts and boundary data, or
continue the analytic formalization. Keep the original full objective.
All processes are terminal. No agents, installations, credentials,
staging, commits, or other Git writes occurred.

## 2026-10-14: the critical ordinary-clock Gaussian window

The user resumed an accidentally interrupted turn. The preceding marked
preimage audit was progress. The interrupted critical-window work was
recovered from its written note and Lean source; a lost compiler result
was not assumed successful. A development build found a remaining
cell-correction proof error, which was fixed explicitly. The full
verifier then passed all 15 roots and the independent exact replay.

NEW FILES:
- docs/CRITICAL-CLOCK-WINDOW.md
- lean/CriticalClockWindow.lean
- verify_critical_clock_window.py
- results/critical-clock-window/{verification.json,replay.json,three logs}

WRITTEN RESULT, CONDITIONAL ON THE PRECEDING ANALYTIC INPUTS:
For ordinary z_t=1_(tau_1>t)(1-W_t), A_T=sum_(t<T)z_t, let
L=log(4/3), d=L/2, kappa=3/L, sigma^2=2(log 6)^2/L^3, and
T_N(u)=floor(kappa log N+u sqrt(log N)). For each fixed real u,
  mean z_T_N(u) -> b Phi(u/sigma),
  mean A_T_N(u)/sqrt(log N)
    -> b[u Phi(u/sigma)+sigma phi(u/sigma)].
The amplitude b is the unknown mean lost weight outside the basin
of one. At u=0 the cell limit is b/2; the integrated coefficient is
b log 6/[sqrt(pi) L^(3/2)]. On N=2^k the integrated coefficient after
normalization by sqrt k is b sigma sqrt(log 2)/sqrt(2pi).

The new cell transport is z_(t+1)(2n)=z_t(n) and, for q=3n+2,
z_(t+2)(2n+1)=r z_t(q)+(1-r)alive_t(q), r=(2q-1)/(2q).
Its excess lies in [0,1/(2q)]. Both parity cutoffs have fair-coefficient
deficit exactly 1/N; retain the two-sided errors 1/N and T/N. The
clock-one cell case has a separate harmonic correction. With preceding
mixing the fair recurrence errors are bounded by g_R and T g_R, where
g_R(N)=K_R(log N)^(-R)+(log N+7)/(6N).

The FAIR CUTOFF chain consumes clocks one and two on its lower/upper
branches. At absorption below H, its state lies in [H/2,H]. Previous
potentials give E tau<=log(2N/H)/d and E sum 1/N_j<=6/H. With iid
signs xi=-1,+1 and their sum S,
  log N_tau-log N+(L/3)J_tau=(log 6/3)S_tau+R_tau,
  E|R_tau|<=12/H.
Choose H=floor(exp((log N)^(1/4))). For m=floor(log N/d), the exact
stopping isometry E(S_tau-S_m)^2=E|tau-m|=O(sqrt(log N)) reduces the
clock limit to the iid-sign CLT. L2 sign control and L1-small errors
also give convergence of expected positive remaining clocks, needed
for the cumulative deficit. This is source averaging, not a random
model of a Collatz trajectory.

Potentials (log n)^(-3) and (log n+8)/n sum g_4 to
eta_H=O((log H)^(-3)). Two-sided unrolling therefore has cell error
o(1) and deficit error o(sqrt(log N)). Only fixed exponent R=4 is used.
Terminal values are population means at the terminal cutoff and its
remaining clock, not observations on that single integer.

If M->infinity and s/log M->infinity, the prior written minimum-clock
concentration, minimum tightness and mean q limit give Z_s(M)->b and
F_s(M)/s->b. Fix a minimum bound K first. Outside
{tau_min>s/2} union {minimum>K}, a basin-one source is censored and
a nonconvergent source differs from its limiting lost weight by at most
max_(a<=K)[W_floor(s/2)(a)-W_infinity(a)]. These are ordinary uncensored
weights. Let the source scale grow, then let K grow. The statement is
uniform on H/2<=M<=H and remaining time >=epsilon sqrt(log N); shorter
positive remaining times occupy a vanishing Gaussian interval as
epsilon->0. No exit-state/clock independence, effective minimum clock
bound, or lifetime-deficit moment/UI assumption is used.

VERIFICATION:
The full run completed 2026-10-14T17:19:56.371477Z. Three fresh
sequential builds took 3.854 seconds in aggregate, using Lean 4.33.1,
compiler 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. All 15 new roots
use only propext, Classical.choice and Quot.sound as applicable. No
native evaluation, added axioms or admitted proofs are used. The record
authenticates 17 files and reauthenticated prior cutoff-descent 12,
marked-preimage 14, clocked-progression 15 and censored-clock 20 entries.
This is not a fresh external source replay. A documentation-only review
after the run is recorded separately.

Exact Python checks:
- 1,024 independently generated prefixes, 26,624 ordinary steps;
- 25,600 cell/deficit increment checks;
- 6,400 each of even cells, odd cells/corrections, and paired deficit
  transports;
- 644 exact population identities and 700 two-sided residual bounds;
- 360 clocked unroll/cost comparisons and 1,692 node residual checks;
- 117 stopped-sign moment identities and 1,635 branch-clock balances;
- 16 bounded stopping/fixed-time isometries over 16,384 sign words;
- five exact critical-clock logarithmic brackets and 242,943 exact DP
  transitions in a separately labeled IDEAL multiplicative chain.

At clock 26, 771 actual source prefixes remain alive; no future arrival
is used to classify them. The ideal chain uses n/2 and 3n/2 on real
positive states, not the rounded cutoffs or actual Collatz. Ratios
2^8,2^16,2^32,2^64,2^128 give critical clocks 57,115,231,462,925,
certified using rational atanh bounds. Exact CDFs, missing masses and
positive-part expectations are recorded. These are finite illustrations,
not a proof of the Gaussian limit.

LIMITS AND NEXT WORK:
The Gaussian limit is written mathematics conditional on the earlier
local analytic arguments; finite replay does not certify those inputs.
No effective constants or rates, lifetime-deficit UI, or zero amplitude
is proved. With separately EXTERNAL positive predecessor density, either
critical mean-cell zero or cumulative o(N sqrt(log N)) is equivalent
to full Collatz, but both remain unproved. The coarser critical N log N
normalization vanishes automatically and is inadequate. Future work
must constrain the unknown nonconvergent mass or strengthen and audit
the analytic premises; another finite sample alone cannot establish
the zero limit. The full objective stays active.

ATTEMPT.md and README.md link the new note, theorem module and record.
No agents, installations, credentials, staging, commits or other Git
writes were used; the user's index was preserved.

## 2026-10-14: minimum-tail rigidity and the sharp sublinear barrier

The previous goal turn was progress: the critical Gaussian window and
finite checks were completed. Its 17 manifest entries were reauthenticated.
This turn tested whether improved minimum tails plus positive predecessor
density could force the unknown amplitude b to vanish. They do not yet
do so. A direct diagonal implication and a stronger comparison-map
obstruction now identify the missing scale precisely.

NEW FILES:
- docs/MINIMUM-TAIL-RIGIDITY.md
- lean/MinimumTailRigidity.lean
- verify_minimum_tail_rigidity.py
- results/minimum-tail-rigidity/{verification.json,replay.json,four logs}

CORE RESULT:
For actual attained m(n)=min_t C^t(n), m(m(n))=m(n). Hence if any
minimum a exceeds H, the tail sum at cutoff a is at least a. A uniform
linear tail budget S_H(N)<N for EVERY positive N forces m(n)<=H for
EVERY positive n. The normalized supremum U(H) has a gap: it is zero
or at least one. The generic idempotent-map argument, actual minimum
construction and the implication from a verified convergent floor are
kernel checked. This implication uses no external theorem or local
analytic mixing premise. Its uniform budget assumption is unproved.

The finite prefix m_T(n)=min_(t<=T) C^t(n) bounds m from above, and
x 1_(x>H) is nondecreasing. The kernel therefore gives the same
sufficient condition using m_(T(N)) for any prescribed clock function.
A written dyadic version needs twice the sum at 2^k to be <=2^k for
every k. The least dyadic cutoff above a has a<=2^k<2a, so the
diagonal term contradicts that half budget. No particular clock is
shown to satisfy this, and the prescribed-clock statement is not
asserted equivalent to Collatz.

WRITTEN MOMENT CONSEQUENCES:
First-moment UI of m is equivalent to a global finite bound on minima,
by the gap. Such a bound is equivalent, for any positive deterministic
integer map, to a finite collection of eventual cycles: every forward
suffix must return to a fixed finite set, so some state repeats; every
cycle contains a bounded minimum. This allows extra cycles unless the
floor is also verified. Bounded first means and finite limiting-law
moments do not imply UI. The explicit comparison J doubles powers of
two >1 and sends every other state to1. Its mean minimum has supremum3
and its limiting minimum law is delta1, but it has escaping powers of
two and linear diagonal tails >=1. J does not retain even halving and
does not satisfy the predecessor-positivity premise; keep it distinct
from the structured comparison below.

For the existing DensityCountermodel, with changed odd branch only,
the exact minimum is1 for good odd parts and v_k=2^(k+2)-1 for bad
odd parts 4j-1 with nu_2(j)=k. Binary deletion gives this classification;
the new kernel spine theorem proves every future iterate of v_k >=v_k.
Sources with this label are precisely 2^a(v_k+2(v_k+1)j), a,j>=0.
The finite per-valuation last-member bound and dyadic floor sum give
frequency <=2/v_k<=3/(v_k+1), uniformly in source cutoff. Limiting
masses are pi1=1/2, pi_k=1/(v_k+1), from the earlier written counting.
Thus uniform weighted minimum-level tail decay holds EXACTLY when
sum_k w(v_k)/(v_k+1) is finite, for any nonnegative finite weight w.
Proof: three-times-pi domination for sufficiency; finite-label density
limits and bounded means for necessity. Divergent series imply means
tending to infinity by finite partial-sum lower bounds.

Consequences: all m^p, 0<=p<1, all fixed logarithmic powers, and even
m/[log_2(m+1)]^q with q>1 have vanishing uniform tails in this map.
For q>1 the tail after spine index K is <=3/[(q-1)(K+1)^(q-1)].
For q<=1 or powers p>=1 the means tend to infinity. Half the map's
starts nevertheless escape, and it has the previously written reciprocal
predecessor floor r_a>=1/(2a). It is NOT a Collatz counterexample.
At cutoff 2^L, label v_k has exactly 2^(L-k-2) sources for k<=L-2;
there are 2^(L-1)+1 sources with minimum1. Hence the weighted mean is
(1/2+2^-L)w1+sum_(k<=L-2)w(v_k)/(v_k+1), and the exact linear mean
is L-1+2^(1-L). This supplies a direct finite identity for its divergence.

VERIFICATION:
The final full run completed 2026-10-14T17:45:28.518558Z. Four fresh
sequential Lean 4.33.1 builds took 4.184 seconds in aggregate, with compiler
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Nineteen new roots use only
propext, Classical.choice and Quot.sound as applicable. No admitted
proofs, extra axioms or native evaluation occur. The record authenticates
18 files and the prior critical-clock 17, cutoff-descent 12, and comparison 9
manifest entries. A later documentation-only review is recorded separately.

Exact replay checked:
- all 256 maps of four positive states: 1024 minimum idempotences,
  1280 budget equivalences, 640 diagonal witnesses, 6400 prefix implications;
- 8192 actual Collatz prefixes, 1048576 ordinary steps, 315 tail-monotonicity
  checks, and 360 selected population/floor/clock budgets (68 pass locally);
- 32768 comparison-map sources, 696615 directly followed steps, with tails
  classified only at 1 or the previously proved infinite escaping spine;
- 393248 uniform finite atom majorants, 14 explicit escaping diagonal
  witnesses, 83 complete atom-count comparisons, 24 exact dyadic gauge means,
  108 nearly linear tail comparisons, 256 rational square-tail inequalities;
- 4000 dyadic atom-formula comparisons and 68 exact linear-mean formulas,
  including cutoff 2^1024; these are arithmetic source-count formula
  evaluations, NOT trajectory enumeration through 2^1024;
- 32768 bounded-first-mean checks for the separately defined map J.

At comparison cutoff 32768, 16383 sources escape by the explicit model
classification; its linear mean is 229377/16384. At cutoff 32767 and
floor 32766, its tail sum is exactly 32767, giving normalized diagonal 1.
No actual Collatz finite prefix is labeled divergent or assigned its
unknown future minimum.

PRIMARY-SOURCE CHECK:
The current ProofAtlas natural-density endpoint still has growing
thresholds, and its predecessor endpoint still has target-dependent
positive constants. Those checked quantifiers do not supply the needed
linear budget. No new external theorem, source installation or external
Lean replay was used; the new rigidity and comparison arguments are
independent of these external inputs.

NEXT AND LIMITS:
All fixed logarithmic moments, fractional moments below one, and even
the nearly linear comparison weights cannot by themselves close this
route. Controlling constants while changing exponents is also unproved.
The useful stronger target is an actual uniform linear minimum-tail
budget below one at a verified floor (or the dyadic half budget), or
additional 3n+1 arithmetic that excludes the comparison behavior. These
are not supplied by the current cutoff recurrence. The nonconvergent
mass b and full Collatz remain unresolved, and the goal stays active.
ATTEMPT and README were updated. All processes are terminal; no agents,
installs, credentials, staging, commits or other Git writes were used.

Final read-only Git inspection found HEAD 7506094 ("updated collatz")
with an empty staged diff. The earlier research files are now tracked;
only this milestone's new files and the three updated summaries remain
in the worktree. The index changed during the run from the initial
f852ffcf0641b616658fa46c94d16cb37a86db08b4014fb414a2c4a2fa426a63
to cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8.
Preserve that current state. The assistant issued no staging or commit
commands. Final Git reads used GIT_OPTIONAL_LOCKS=0.

## 2026-10-14: exact minimum-cap transport and zero-future-cap witnesses

The user asked to continue after an accidental interruption. The active
unbounded Collatz research goal was retained. The previous linear-tail
rigidity milestone's 18 manifest entries and cutoff-descent's 12 entries
were reauthenticated. The proposed improvement was to keep the negative
odd-source truncation loss when comparing the weighted minimum population.
That term is exact and useful, but cannot by itself pay all positive
finite sampling errors. This is progress in auditing this route, not a
resolution of the conjecture or a claim that all stronger routes fail.

NEW FILES:
- docs/MINIMUM-CAP-TRANSPORT.md
- lean/MinimumCapTransport.lean
- verify_minimum_cap_transport.py
- results/minimum-cap-transport/{verification.json,replay.json,five logs}

KERNEL RESULT:
For the finite prefix minimum m_t, the even one-step identity and odd
two-step capped identity hold for all natural clocks and sources.
For g_H(y)=y1_(y>H), d_H(s,y)=g_H(y)-g_H(min(s,y)) equals g_H(y)
if s<=H and max(y-s,0) otherwise. It is nondecreasing in y. Since
m_t decreases with t, each cap and its population sum D decrease in t.
Any zero cap sum remains zero at EVERY future time, without knowing
any future iterate or global minimum. Source1 has zero tail for H>=1.

For N>=3, a=N//2, X=(N-1)//2, c=3X+2, the exact population identity is
  sum_(n<=N) g_H(m_(t+2)(n)) + D_(H,t)(X)
    = sum_(n<=a) g_H(m_(t+1)(n)) + sum_(n<=X) g_H(m_t(3n+2)).
The Lean module proves it for both N=2X+1 and N=2(X+1), including
the extra even endpoint in the latter. Normalization gives the written
residual formula R=(X/N)delta-D/N-Q, with Q>=0 the two coefficient
deficits from the fair half-weighted child means. No sign is discarded.

SMALL ACTUAL-COLLATZ OBSTRUCTION:
At H1,t4,X1,N3,c5, child tail values are [0,0,3,0,2]. The parent
clock6 tail sum through3 is2; the even clock5 tail sum through1 is0.
The single progression term is2, so delta=1 and fair residual R=1/6.
The cap is zero because m_4(5)=2<=3. All later caps at this H,X
are therefore zero. Closed sums and positive discrepancy are kernel
decide proofs; the cross-multiplied residual sign is 10*2>15*0+3*5.
The theorem small_future_cap_obstruction allows every finite future
cap sum with arbitrary natural weights. All real nonnegative weights
and infinite sums also give zero termwise, as a written consequence.
No nonnegative current/future cap charge at this SAME floor/cutoff
can bound those strictly positive errors for all finite clocks.

LARGER EXACT PYTHON WITNESSES:
The time-major census follows 98306 actual sources through clock256.
Its schedule uses k4..16, parent clocks factor*k for factors4,6,8,10,12,16,
both N=2^k and N=2^k+1, and floors1,16,64,256,1024: 780 rows in all.
Fifteen rows have strictly positive fair residual with cap exactly zero.
At H64,parentT256,tailt254, the adjacent cutoffs65536 and65537 share:
  parent tail sum33999, even child sum182,
  full upper child sum100001, progression sum33817, cap sum0.
For N65536: a32768,X32767,c98303,
  delta=6797112/460156343, R=47479783/6442385408.
For N65537: a=X32768,c98306,
  delta=23790617/1610645504, R=778747256741/105556874395648.
The zero cap persists at every later clock by the generic kernel
implication applied to the Python finite equality. Keep those scopes
separate; the large equality is NOT a kernel census.

At the dyadic cutoff65536, the prefix tail sum33999 exceeds32768.
This rejects the sufficient dyadic half-budget at the specific floor64
and clock T(2^k)=16k. It does NOT refute S<N at this cutoff (it passes),
another floor/clock, or the desired infinite-minimum estimate.
No alive prefix is labeled nonconvergent or assigned its future minimum.

WRITTEN WEIGHTED-ERROR LIMIT:
For integer y<=c, g_H(y)=H1_(y>H)+sum_(s=H..c-1)1_(y>s), for H<=c.
Therefore the weighted sampling error is H times the threshold-H error
plus the sum of the threshold errors through c-1. Even granting a
uniform bound epsilon on every bounded-label discrepancy at this clock,
absolute summation only gives c*epsilon. With c~X and a fixed arbitrary
logarithmic power this is O_R(X/log^R X), not a uniformly small linear
error. This is only what this bound proves; cancellations or a stronger
weighted comparison are not ruled out. No new uniform finite-clock
threshold mixing claim was used or asserted.

VERIFICATION:
The full run passed 2026-10-14T18:12:29.976288Z. Five fresh sequential
Lean4.33.1 builds took 11.754 seconds in total using compiler
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Twenty-two new audited roots
use only propext and Quot.sound where needed; the small closed sums
and sampling sign use no axioms. No added axiom, admission or native
computation is used. The record authenticates15 files, prior rigidity18
and cutoff12 hashes, with a separately recorded later documentation-only
review adding the adjacent dyadic witness and final counts.

Independent integer/rational replay checked:
- small actual census through source3074 and clock130:399620 steps
  and the same number of prefix-monotonicity comparisons;
-132096 individual even and132096 individual odd minimum transports;
-660480 scalar cap formulas and655360 individual cap-monotonicity checks;
-25800 small population identities and280 weighted layer-cake identities;
-large actual census:25166336 ordinary steps and780 population identities;
-independent per-source replay:10542123 ordinary steps,98306 sources,
  all294918 minimum values at clocks254,255,256 compared individually.
The second traversal stops early only on an already attained minimum1;
it uses no memoized arrival table or presumed eventual convergence.
The large witnesses are finite Python checks, not asymptotic evidence.

NEXT AND LIMITS:
Past-cap accounting, signed cancellation over clocks or cutoffs,
an added boundary term, eventual large-scale estimates, and direct
infinite-minimum estimates are still possible. The next useful target
is a bound on the entire signed residual or genuinely weighted
progression control strong enough for the all-cutoff linear-tail budget.
The cap-only current/future route is excluded at finite clocks. The
needed budget and b=0 remain unproved; the full goal stays active.

ATTEMPT and README were updated without altering prior research files.
No agents, installations, credentials, staging, commits or other Git
writes were used. All run processes finished. The index remained
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8
at the most recent read-only inspection; Git reads use
GIT_OPTIONAL_LOCKS=0 to preserve the user's index.

## 2026-10-14: the persistent linear boundary and its leading cancellation

The previous goal turn was progress: exact minimum-cap transport and
zero-future-cap witnesses were completed. The cap15, cutoff12 and
critical-clock17 manifest entries were authenticated. This turn examined
the FULL signed recurrence, including the finite-clock boundary that
bounded-observable arguments can otherwise conceal. The new result also
supplies an elementary route to a vanishing CLOCKLESS boundary, without
the previous analytic mixing premise. Full Collatz remains unresolved.

NEW FILES:
- docs/MINIMUM-LINEAR-BOUNDARY.md
- lean/MinimumLinearBoundary.lean
- lean/MinimumLinearBoundaryFinite.lean
- verify_minimum_linear_boundary.py
- results/minimum-linear-boundary/{verification.json,replay.json,ten logs}

KERNEL STRUCTURE:
The auxiliary cutoffs are a=n//2 and b=3((n-1)//2)+2, chosen fairly.
The lower branch consumes one ordinary clock and the upper two. Stop
when cutoff<=H or remaining clock<=1; finite depth T is sufficient.
For any rational function f, the terminal term plus signed residual
occupation equals f at the root. For the actual prefix-tail mean F,
write this as F_T(N)=B_T(N)+S_T(N).

Let ell(n) be binary length, ell(0)=0. Both cutoff maps are monotone.
At the maximal source 2^(k+3)-1, the eight three-step leaves are
p-1, three copies of3p-1, three of9p-1, and27p-1, p=2^k. Their
total bit length is <=8k+23. Hence P^3ell<=ell-1/8 for n>=4.
The rational potential V=ell+Pell+P^2ell satisfies PV<=V-1/8 and
0<=V<=3ell for n>=2. Exact finite stopping yields E sigma<=24ell(N).
This proves a logarithmic occupation bound without real logarithms.

In contrast, a+b=2n-1_even gives the exact stopped size identity
E N_sigma=N-(1/2)E(number of active even cutoffs), hence
E N_sigma>=N-12ell(N). The actual clock-zero/one tail means satisfy
F_s(N)>=3N/8-H. This follows from exact sums of m_1, and g_H(y)>=y-H.
The kernel consequently proves at every clock T, for H>=3,N>=2,
  B_T(N)>=3N/8-(9/2)ell(N)-H.
The auxiliary cutoff terminal family can fail uniform integrability
despite almost-sure absorption. This is not a statement that actual
Collatz minimum UI fails.

FULLY KERNEL-CHECKED FINITE EXAMPLE:
For H4,N256, B_T>=103/2 at EVERY T. The finite module supplies literal
paths for sources256 down through1, with10971 ordinary edges and
longest floor-hit clock125. The generic checker verifies every edge,
fuel bound and final value<=4. Kernel reduction then proves the
clock128 prefix-tail sum through256 is0. Prefix monotonicity extends
this to all T>=128, and exact unrolling gives S_T(256)<=-103/2 at every
such T. Native evaluation and its extra axiom are not used.

Initial direct reductions of deeply nested prefix minima were stopped
because they were expensive; literal path certificates avoid repeated
orbit-expression reduction. A temporary debugging build identified
and fixed simplifier issues. Only the final fresh passing builds below
are verification evidence; temporary files remain outside the repo.

WRITTEN LEADING LAW:
For c0=1/2,c1=3/8 and c_T=(c_(T-1)+3c_(T-2))/4,
  c_T=3/7+(-3/4)^T/14, with3/8<=c_T<=1/2.
The local residual of phi_T(n)=c_T*n is c_(T-2)/2 at even n and
(c_(T-1)-c_(T-2))/4 at odd n. Its absolute value is <=1/4.
The actual short-clock/floor terminal values differ from phi by <=H+1.
Finite unrolling and the kernel occupation bound therefore give
  |B_T(N)-c_T*N|<=H+1+6ell(N), uniformly in T.
This sharper estimate and the limit assembly remain written arguments;
the exact finite coefficient and rounding identities are replayed.

ELEMENTARY FINITE-PARITY ESTIMATE:
Each length-k shortcut parity word occurs once mod2^k. For the induction,
the lifts r and r+2^k share their first k parities, and their kth images
differ by the odd number3^j, so their next parities are opposite.
The existing CollatzAffine affine identity was freshly rebuilt.
The affine slope is A=3^j/2^k; its correction is <=(3/2)^k-1.
Choose rational weights e=17/24,o=49/40, q=(e+o)/2=29/30.
Their squares exceed1/2 and3/2, respectively. For w=e^(k-j)o^j,
w^2>=A and min(1,A)<=w. Since k shortcut steps take at most2k ordinary
steps, m_T(n)<=n*w+(3/2)^k for T>=2k. Counting residues gives
  F_T(N)/N <=(1+2^k/N)q^k+(3/2)^k/N.
If N>=2^k this is <=2q^k+(3/4)^k. Choose
k=min(floor(T(N)/2),floor(log_2 N)); any T(N)->infinity gives
F_(T(N))(N)=o(N), uniformly in the floor. This is only an o(N^2)
unnormalized tail sum. For T>=2floor(log_2 N), it also gives a weak
sublinear power mean bound with exponent1+log_2(29/30)<1; the residue
endpoint error grows when k is increased far beyond log_2 N.

Combining this with the boundary profile, for fixed H>=3 and any
T(N)->infinity, B_(T(N))(N)/N->3/7 and S_(T(N))(N)/N->-3/7.
The constant3/7 concerns the exhausted-clock boundary, not the unknown
nonconvergent mass b. The finer remainder needed for F_T(N)<1 is open.

CLOCKLESS ROUTE:
The same parity bound applies to actual global minima m<=m_(2k), so
G_H(N)=mean m1_(m>H)=o(N) independently of prior analytic mixing.
For clockless stopping at floor or depth J, sublinearity gives
  E G_H(N_(tau wedge J))<=epsilon*N+M_K*Pr(tau>J),
where G_H(n)<=epsilon*n aboveK and M_K=max_(n<=K)G_H(n).
Absorption follows from the dyadic occupation bound. Let J grow, then
epsilon decrease: this boundary vanishes. G_H(N) is thus the limit of
the finite expected signed residual sums. An expectation/infinite-sum
interchange is NOT asserted. No external theorem or earlier analytic
mixing premise is needed for this written argument.

VERIFICATION:
The final full run passed 2026-10-14T19:15:43.895645Z. Ten fresh
sequential Lean4.33.1 builds took10.649 seconds, with compiler
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Thirty new roots use only
standard propext, Classical.choice and Quot.sound where applicable.
The finite path and persistence roots use only propext and Quot.sound.
The record authenticates26 files and the prior cap15, cutoff12 and
critical17 hashes. A later documentation-only review records the
sharper N>=2^k choice and final counts, without changing tested code.

Independent exact checks include:
- 66181 cutoff size/rank checks,66180 potential upper bounds,66178
  three-step rank/potential drifts, including645 huge-dyadic arithmetic
  cases up to2^1024 (NOT Collatz orbit enumeration there);
- 10971 literal path edges, a separate32768-step replay of all256
  sources through clock128, and12288 short-clock formulas/lower bounds;
- 257 leading coefficients and66045 exact profile rounding identities;
- 32767 complete residue words through shortcut length14,425986 shortcut
  steps,120 rational word-majorant sums and comparisons;
- 83981 actual Collatz sources through clock32:2687392 ordinary steps,
  9451 queried prefix population values;
- 78 forward/recursive signed cutoff-tree comparisons,9724 active and
  3145 terminal states,637 normalized prefix majorant comparisons;
- 8 longer arithmetic cutoff trees,58063 memoized cutoff states total,
  and20743 exact state checks of the separately identified ideal tilt.
No floating-point proof decisions occur. Extremely large rational
outputs are saved as tagged outward rational enclosures with exact
binary digests; all comparisons use the original exact fractions.
An initial output write exceeded Python's decimal integer conversion
limit; that reporting issue was fixed and the full final replay passed.

NEXT AND LIMITS:
The first-order signed cancellation is now identified. It cannot by
itself enforce the subunit uniform linear-tail budget. A viable next
step must bound the finer remainder or the clockless signed residual;
it must not discard the exhausted-clock boundary or infer UI from
vanishing clock-boundary probability. Full Collatz, minimum UI and
b=0 remain unproved. The goal stays active.

ATTEMPT and README link the new note and verification. All processes
are terminal. No agents, installations, credentials, staging, commits
or other Git writes occurred. The most recent index hash is still
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8;
Git reads use GIT_OPTIONAL_LOCKS=0.


## 2026-10-14 — Absolutely integrable clockless Green kernel

Classification: progress. The preceding linear-boundary milestone left
an expectation/infinite-sum interchange open. This turn supplies a
quantitative absolute-integrability argument without analytic mixing.
The subunit budget and the active full-Collatz goal remain unresolved.

NEW FILES:
- docs/MINIMUM-GREEN-KERNEL.md
- lean/MinimumGreenKernel.lean
- verify_minimum_green_kernel.py
- results/minimum-green-kernel/{verification.json,replay.json,*.log}

RATIONAL GAUGE AND KERNEL SCOPE:
For q=29/30 and k=floor(log2 n), V(n)=q^k(2^k+14n)/15, V(0)=0.
The fair auxiliary cutoff operator has PV<=rho V for every n>=2,
rho=1704/1711, gap7/1711. At positive n, V>=1 and V<=nq^k.
The proof uses exact dyadic cell locations and two integer inequalities.
For source2p<=n<4p, lower childa and upperchildb:
  if b<=4p:295(88p+420a+406b)<=17040(2p+14n);
  if b>=4p:295(2132p+6300a+5887b)<=255600(2p+14n).
Odd/even rounding is retained. This is not a Collatz orbit contraction.

Generic finite bounds are kernel theorems with the explicit premise
0<=f<=3V and, for telescoping, f=0 at the floor H>=1:
  Pr(tau>J)<=rho^J V(N),
  0<=f(N)-E sum_(j<J,j<tau)(f-Pf)(N_j)<=3rho^J V(N),
  E sum_(J<=j<J+K,j<tau)|f-Pf|(N_j)<=(5133/7)rho^J V(N).
The sharper absolute constant uses |f-Pf|<=3V from nonnegativity;
the initial triangle estimate3(1+rho)V was unnecessary.
Occupation splitting and geometric sums are also kernel checked.

WRITTEN ASSEMBLY:
The prior elementary parity argument gives
G_H(N)<=Nq^k+(2q)^k+(3/2)^k<=q^k(N+2*2^k)<=3V(N),
with k=floor(log2 N), by bounding actual global minima with the
finite prefix at2k. This all-population assembly is NOT a new Lean
theorem; no axiom hides it. It needs no external density or mixing.
Monotone convergence applied to the absolute occupation gives L1
convergence of signed partial sums. Therefore
G_H(N)=E sum_(j<tau)(G_H-PG_H)(N_j), with the same infinite absolute
tail bound and signed truncation error. This closes the gap at fixed N.
The gauge grows with N, so it does not imply the all-cutoff subunit
budget. The general interpolation constant is
rho_r=1/(2r)+3r/(2(r+2)); at r=2 it equals1. The linear endpoint
cannot be obtained with a finite Green constant.

LEAST-COUNTEREXAMPLE DIAGNOSTIC:
Kernel proofs show m(A)=A, all positive smaller minima1, and
G_(A-1)(A)=1 exactly if A is a least counterexample.
A residual upper bound R_(A-1)<=eta V, eta>=0, would force at
every finiteK:
  1<=[3rho^K+eta(1-rho^K)/(1-rho)]V(A).
This formal implication explicitly assumes the majorant G<=3V.
The written limit gives
sup_(n>=A) max(R_(A-1)(n),0)/V(n)>=7/(1711V(A)).
No attained maximum is asserted. No independent residual bound
contradicting this lower bound is proved.

VERIFICATION:
Full run passed2026-10-14T19:46:20.762332Z.
Ten fresh sequential Lean4.33.1 builds took4.666sec, compiler
819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
All34 new roots use only propext, Classical.choice and Quot.sound;
no sorry/native finite axiom. Manifest hashes24files and validates
all26prior linear-boundary hashes. Documentation-only review after
the run added counts and restored inline math formatting; tested
sources, logs, and exact replay were not changed.

Exact Python checks:
-66696gauge/contraction bounds,22554low-cell and44142high-cell;
-1161huge dyadic/breakpoint cases through exponent1024, arithmetic
 only rather than orbit censuses;257geometric identities;
-16589actual sources through ordinaryclock28,464492ordinary steps
 in each of independent time-major/source-major traversals;
-248835matching prefix-minimum snapshots and49767mean majorants;
-36cutoff profile trees,468forward/backward depth comparisons,
 3621active residual checks,3276absolute-tail windows,15954recursive
 states. Two synthetic profiles are labeled separately from the
 actual finite profile T(N)=2floor(log2 N).
Finite alive prefixes are never identified with global minima.
No floating-point proof decisions occur.

NEXT:
Seek an independent actual signed/positive residual estimate that
would force the subunit minimum-tail budget. The current identity
alone, because R is defined from G, is not such an estimate.
No new external theorem, installation, credentials, agents, staging
or commits were used. All jobs are terminal; the goal remains active.
ATTEMPT and README link the result. Git reads use
GIT_OPTIONAL_LOCKS=0; the index hash remains
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8.


## 2026-10-14 — Unbounded tails at fixed additive logarithmic clocks

Classification: progress. The preceding Green-kernel turn closed the
absolute-integrability gap. This turn investigated uniformly small
residuals for its computable finite-prefix approximants and found a
kernel-certified obstruction. It does not refute the global-minimum
residual route. Full Collatz remains unresolved and the goal active.

NEW FILES:
docs/MINIMUM-CLOCK-BARRIER.md; lean/MinimumClockBarrier.lean;
verify_minimum_clock_barrier.py; results/minimum-clock-barrier/.

ALL-INDEX ORDINARY PREFIX:
For q>=1, n=2^K q-1, the first2K ordinary steps stay>=n and
C^(2i)n=2^(K-i)3^i q-1 for0<=i<=K. Kernel prefix concatenation and
2C(x)>=x show that an endpoint>=2^s n stays>=n for s further steps.
Thus, for EVERY q>=1,K,T,
  2^T<=6^K => m_T(2^K q-1)=2^K q-1.
The proof includes ordinary odd intermediates, endpoint correction,
and the caseT<=2K. K=0 can give source0 in the general arithmetic
theorem; all counterbudget sources are positive. No infinite orbit
or eventual convergence is inferred from these surviving prefixes.

POPULATION OBSTRUCTION:
For periodM>=2 and Q surviving class members Mq-1,1<=q<=Q, aboveH,
  sum tail throughMQ >= M Q(Q+1)/2-Q,
  mean tail >=(Q+1)/2-1/M>=Q/2.
The injection into the full source sum and exact arithmetic are
kernel checked. Put
  M=2^(4j+2L), Q=2^j,N=2^(5j+2L), T_L(N)=L+2floor(log2 N).
Then T_L(N)=10j+5L and the source class survives because
32^(2j+L)<=36^(2j+L). For j>=1,H<M-1,
  A_(H,L)(N)>=2^(j-1).
For EVERY fixed H,L this prefix mean is unbounded in N, so its strict
all-cutoff subunit budget fails. A finite floor chosen as a function
of L cannot avoid the same universal statement.

NECESSARY CLOCK THRESHOLD:
If a strict prefix-tail budget holds at2^(d+1), d>=1,H<2^d-1,
then6^d<2^T. Otherwise just the two sources2^d-1,2^(d+1)-1 supply
a sum>=2^(d+1). This integer implication is kernel checked.
WRITTEN: gamma=log2 6; with K=ceil(T/gamma), period2^K,
Q=2^(d-K), the lower mean atN=2^d is >=(1/4)2^(d-T/gamma) when
the floor and endpoint conditions hold. Therefore every fixed
0<c<gamma in T=floor(c log2 N)+L yields a polynomially growing tail
mean along dyadic N. Any successful strict budget must have
T(2^d)>gamma(d-1), and an extra clockL(N) above2log2 N must satisfy
L(2^d)>(gamma-2)d-gamma for all sufficiently large d.
No coefficient>=gamma, faster clock, or global-minimum estimate is
excluded. The elementary growth mechanism is not claimed novel.

POINTWISE AND RESIDUAL SCOPE:
Kernel: A_(H,L)(N) is nonincreasing in L and eventually equalsG_H(N)
at each fixed N. A finite sum of the attained global-minimum clocks
of sources1..N is a valid settling threshold, without Collatz; this
is not an effective known time bound.
WRITTEN: the elementary majorant0<=A_(H,L)<=3V is uniformL because
T_L>=2floor(log2N). The new residual uses each child's OWN T_L,
not the parent clock minus1/2 of the older finite-clock recurrence.
For H>=1, Green unrolling givesA_(H,L)=E sum R_(H,L), and both
signed and positive residual occupation are unbounded overN for
every fixedL. The finite lower bound
2^(j-1)-3rho^J V(N) is a kernel implication with explicit majorant.
For each fixedN, pointwise residual settling and the6V envelope
give E sum|R_(H,L)-R_H|->0 by written dominated convergence.
It has no uniform-in-N rate. If full Collatz holds, G_H=0 forH>=1,
yet the finite approximants remain unbounded for every finiteL.
Unconditionally the difference A-G is not assigned a false lower
bound: the missing global G is still unknown.

CONVERGENT WITNESS:
At H64,N1024,T20 the sources255,511,767,1023 alone supply2556.
Thus mean>=639/256. Their ordinary hitting clocks to1 are47,61,59,62.
The subset lower bound is kernel checked; the four hitting statements
use decide +kernel and their root is axiom-free. The Python replay
also checks they are first arrivals. This kernel certificate covers
four sources, not the whole interval.
The complete Python prefix census has tail sum98058 atH64,N1024,T20.
AtH64,L1,j3,N131072,T35, the8class sources contribute589816; the
complete tail sum is889202768. Both are finite-prefix quantities.

FINAL VERIFICATION:
Passed2026-10-14T20:10:10.422631Z. Eleven fresh sequential Lean4.33.1
builds took5.426sec, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
All30new roots pass with only standard logical axioms as applicable;
the closed hitting root uses none. No native finite axiom or sorry.
The manifest hashes26files and authenticates24prior Green hashes.
The earlier29-root run was superseded after adding the exact necessary
clock threshold. Later documentation-only review added final counts;
tested code, logs and replay retain their hashes.

Independent exact replay:
1596selected sources,501492ordinary steps,503088prefix-time checks,
100908closed even-clock formulas, with odd-prefix lengths through4096;
418large-family arithmetic cases (cutoff exponents through7168),
256necessary dyadic-clock checks; these enormous populations are NOT
enumerated intervals.
The complete census131072sources throughclock35 performs4587520
ordinary steps in each traversal order and786432minimum comparisons.
100enumerated class-source checks support22complete population bounds.
The four kernel witnesses have229independently replayed edges.
A separate1024source fixed-cutoff check performs282624steps and56
monotonicity/settling comparisons; every source reaches1 and the
maximum first-arrival clock is178. This larger interval statement is
Python evidence, not a new Lean interval certificate.

HOUSEKEEPING AND NEXT:
Repaired two Markdown links in the preceding Green note that its
inline-math formatting pass had accidentally escaped; only its
documentation hash/review metadata changed, before the new verifier
authenticated it. No earlier tested code or replay was altered.
ATTEMPT, README and top memory now link this milestone.
Next seek an actual global-residual bound, or extra clock that grows
with cutoff beyond the necessary threshold. Fixed additive shifts
cannot make the positive residual occupation uniformly small.
No external theorem, agents, installs, credentials, staging, commits,
or other Git writes occurred. All processes are terminal. Index SHA256:
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8.
Git reads use GIT_OPTIONAL_LOCKS=0.


## 2026-10-14 — Second growing block at the critical clock

Classification: progress. Continued after the accidental interruption.
The preceding all-odd residue calculation excluded coefficients below
log2 6, but did not decide equality. A new constructive exponent lift
now excludes every fixed additive correction at equality. This is a
finite-prefix budget obstruction; the Collatz goal remains active.

NEW FILES:
docs/MINIMUM-CRITICAL-CLOCK-LIFT.md;
lean/MinimumCriticalClockLift.lean;
verify_minimum_critical_clock_lift.py;
results/minimum-critical-clock-lift/.

CONSTRUCTION AND KERNEL SCOPE:
Let a0=0 and qj=(9^aj+7)/2^(j+3). Set a_(j+1)=aj for even qj,
otherwise aj+2^j. Induction proves aj<2^j and the quotient integral.
The elementary identity 9^(2^j)=1+2^(j+3)*(2cj+1) supplies the
parity flip; its witness update is cj+2^(j+1)*(2cj+1)^2.
Set Kj=2*(aj+2^j), Nj=2^Kj-1. Then
2^(j+1)<=Kj<2^(j+2), floor(log2 Kj)=j+1, and
3^Kj+7=2^(j+3)*q for a positive integer q.

For j>=2, the ordinary path has Kj odd shortcut steps, then three
halvings, then j more odd shortcut steps. Its bridge is
3^Kj-1=8*(2^j*q-1). The intermediate minimum remains Nj, because
3^Kj-1>=8*(2^Kj-1), already true for K>=6.
After B=2*(Kj+j)+3 ordinary steps, endpoint z=3^j*q-1 satisfies
3^(Kj+j)*Nj<=2^(Kj+j+3)*z. A generic scaled-endpoint buffer proves
2^T<=6^(Kj+j) implies m_T(Nj)=Nj. The single source at its own
cutoff gives tailSum>=Nj at every floor H<Nj. A strict budget forces
6^(Kj+j)<2^T. All these are kernel statements, not sample inferences.

The exact integer clock floor(log2(6^floor(log2(N+1))))+L equals
floor(log2(6^Kj))+L at Nj. For j>=max(2,L), its prefix retains Nj.
Kernel: for EVERY H,L,b there exists N>b whose tail sum at this clock
is >=N. Written comparison transfers this to the usual critical clock
floor((log2 6)*log2 N)+L at those same cutoffs.

WRITTEN LOG-LOG CONSEQUENCE:
With gamma=log2 6, log2 Nj<Kj and log2 log2 Nj<j+2 imply the necessary
T(Nj)>gamma*log2 Nj+gamma*log2 log2 Nj-2gamma.
Thus any fixed c<gamma in
floor(gamma*log2 N+c*log2 log2 N)+L fails the strict budget at all
sufficiently large family cutoffs. The real-log comparison is written;
its integer premise is formal. No claim that critical-clock means are
unbounded, no exclusion of every larger leading coefficient, and no
exclusion of the full gamma log-log correction with arbitrary constant.
No conclusion about actual global minima or future divergent behavior.

VERIFICATION:
Final full run: 2026-10-14T20:29:58.476105Z. Twelve fresh sequential
Lean4.33.1 builds in6.055sec;21 audited roots,28 file hashes,26 prior
clock-barrier hashes authenticated. Two closed roots are axiom-free;
other dependencies are standard logical axioms only. No native finite
axiom, sorry, new external theorem, or analytic mixing premise.
Documentation-only final count review preserves all tested code,
replay and build hashes and records its own timestamp in the manifest.

Independent Python modular checks for j0..1024:1025 each of the
lift congruence, top-bit identity, block bounds, and second congruence.
Full finite exponent ranges j0..12 enumerate8191 residues and compare
13 selected lift exponents. Large indices do not construct their
astronomical source integers or census intervals.
Actual ordinary replays:13 sources j2..14,186810 steps,186823
prefix-time checks,208 exact endpoint comparisons,117 shifted-clock
inequalities. Largest actually iterated source has33966bits.
Nine separate convergence replays j2..10:80543 ordinary steps.
N2=16383 and N3=1073741823 reach1 at159 and449, also checked by
axiom-free kernel reduction;608 replay edges. First descents70 and197
and first-arrival minimality are Python claims. The entire infinite
family is not proved convergent.

NEXT AND HOUSEKEEPING:
Investigate faster cutoff-dependent clocks or actual global residuals.
The extra log-log term is necessary along this family, not sufficient
for the uniform subunit estimate. No external blocker is present.
ATTEMPT, README and top memory contain the new result and preserve
kernel/written/Python distinctions. The prior clock note and its
manifest remain unchanged; the new note explicitly strengthens it.
No agents, installations, credentials, staging, commits, or other Git
writes occurred. All processes are terminal. Index SHA256 remains
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8.
Git reads use GIT_OPTIONAL_LOCKS=0.


## 2026-10-14 — Actual population bound and unconditional finite Green estimates

Classification: progress. The previous clock-lift turn was also progress.
Rather than only extend necessary clock obstructions, this turn closed
an explicit kernel premise in the actual-global-minimum residual route.
It additionally improved the population estimate by retaining the exact
period-average affine correction. Full Collatz remains unresolved.

NEW FILES:
docs/MINIMUM-POPULATION-MAJORANT.md;
lean/MinimumPopulationMajorant.lean;
verify_minimum_population_majorant.py;
results/minimum-population-majorant/.

UNIVERSAL KERNEL ESTIMATE:
For r=29/15,k=floor(log2 N),T>=2k and every H,
G_H(N)<=F_(H,T)(N)<=2*r^k+k/2 for N>0.
At N=2^k the bound is r^k+k/4. The proof uses integer weights
W=85^(k-a)*147^a with scaleQ=120^k. Their square dominates the
affine slope:3^a*Q^2<=2^k*W^2. Periodicity and the exact endpoint
parity flip prove all-depth mass sumW=232^k. The existing numerator
mass theorem gives4*sumB=k*4^k, hence average correction B/2^k=k/4.
No new parity-model or external density premise is used.

For the actual ordinary prefix minimum, the integer pointwise bound
is M*Q*m_T(n)<=M*n*W+Q*B, M=2^k. Summing the positive source range
and using at most two periods gives2*Q*S<=4*N*232^k+Q*k*M.
One period at N=M gives4*Q*S<=4*M*232^k+Q*k*M.
All endpoint accounting and rational cancellations are kernel checked.
The global-minimum bound follows from m<=m_T, without limits or an
assumption that any uncomputed source reaches1.

DISCHARGED PREMISE AND REMAINING GAP:
The same module provesV(N)>=r^k andk/2+1<=r^k, so the former written
population input0<=G_H<=3V is now an unconditional kernel theorem.
All adaptive prefix shifts L>=0 satisfy the same majorant.
The finite global-residual truncation, absolute-tail and adaptive
occupation lower estimates now need no extra population premise.
The least-counterexample diagnostic still retains its independent
positive-residual upper hypothesis. No useful small eta is proved.
Infinite expectation/occupation assembly remains written measure theory.
The real exponent log2(29/15)<1 gives sublinearity, not a uniform
subunit normalized mean; the bound itself grows with the cutoff.

PRIMARY-SOURCE REVIEW:
Read Tao arxiv1909.03562v5, theorem1.3 and remark1.4, at
https://arxiv.org/html/1909.03562v5#S1.SS1 . Its logarithmic-density
floor control does not imply the needed uniform linear-tail estimate.
This is context only, not an external proof dependency. Broad search
results claiming complete proofs were not accepted as evidence.
No novelty claim is made for the elementary parity-weight mechanism.

VERIFICATION:
Final full run2026-10-14T20:49:42.733776Z:21 fresh sequential builds
in9.643sec under Lean4.33.1,36 audited roots. All axiom reports are
standard logical axioms or empty; no native finite axiom or sorry.
47hashed files, with28 hashes authenticated from the latest critical
clock manifest and26 from the binary-image manifest. Documentation
count review leaves all tested code, logs and replay hashes intact.

Independent exact Python:
-131071full-period residue/depth pairs and1966082shortcut steps;
 17exact weight sums,17exact correction sums,17binomial cross-checks.
-196590actual pointwise majorants,2883468additionalshortcut steps.
-65536complete positive sources through ordinary clock32 in two
 traversal orders,2097152steps each,1114112minimum comparisons.
-262144population bounds at EVERY cutoff1..65536 for H0,1,16,64;
 262144gauge comparisons and68sharperdyadic bounds.
-216finite Green depth comparisons and576absolute-tail windows for
 computable adaptive PREFIX profiles. Not unknown global residuals.
-261large-index scale/correction checks through4096, arithmetic only.

Example H64,N65536,T32 actual prefix tail mean252697831/65536.
This is a finite prefix, not a computed global minimum mean.
All finite evidence and kernel/written scopes are separate in the note,
verifier and manifest. ATTEMPT, README and the top memory link the result.

NEXT: estimate actual signed/positive residuals independently strongly
enough to force the subunit budget. Investigate whether additional arithmetic beyond the first complete
parity period can improve this averaging argument enough. Earlier
clock obstructions remain valid.
The goal stays active. All jobs are terminal. No agents, installations,
credentials, staging, commits, or other Git writes occurred. The index
SHA256 is unchanged:
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8.
Git reads use GIT_OPTIONAL_LOCKS=0.


## 2026-10-14 — Attained minimum roots and the exact scope of cap budgets

Classification: progress after resuming the interrupted investigation.
The previous population-majorant result was reauthenticated. Examination
of the least-counterexample residual did not yield a useful small eta:
its upper auxiliary cutoff near1.5A still contains uncontrolled minima,
and the universal population estimate is too large to close that gap.

NEW FILES: docs/MINIMUM-ROOT-SPINE.md; lean/MinimumRootSpine.lean;
verify_minimum_root_spine.py; results/minimum-root-spine/.
The full result and exact scope are summarized at the top of this memory.

The new module proves actual global Bellman/parity transport and constructs
successive self-minima on the original orbit. The crucial distinction is
kernel checked: accumulated global caps are bounded iff the orbit
eventually repeats, whereas finite caps telescope to the moving endpoint.
Source1 already gives finite totals0,3,1 forever and global totals0.
No universal bound on actual caps and no exclusion of nontrivial cycles
was obtained. Positive cap support means self-minimal and nonperiodic at
that point; it does not by itself exclude later entry into a larger cycle.

Population bounds yield kernel root-shell counts and a finite reciprocal
majorant118. The real reciprocal sum over all positive roots is at most119
by a written comparison/limit. The written count-growth consequence gives
a superlinear power lower bound in the root index; its ordinary clocks
remain unbounded, and sparse infinite roots remain compatible. These are
necessary restrictions, not a complete proof or a counterexample.

Full verification2026-10-14T21:10:53.643080Z:22fresh sequential builds,
10.470sec,52new audited roots,48hashes;47prior hashes authenticated.
The subsequent doc-only review at21:12:44.418201Z clarified the hypothetical
cycle case and written power corollary and inserted the completed counts.
All tested source, verifier, log, and replay hashes remained unchanged.
Independent finite evidence:65535shell sources with1966082ordinary steps;
65626finite cap telescopes with1970655edges;4096explicit convergence
witnesses with307751ordinary steps, all independently replayed;257+3
envelope arithmetic checks. No unfinished orbit is assigned a global
minimum. The 4096-source convergence census is Python, not a Lean range
certificate. No external mathematical theorem or novelty claim was added.

ATTEMPT, README and top memory link the new note. All48hashes and the new
links authenticated after documentation review. All jobs are terminal.
No agents, installations, credentials, staging, commits, or Git writes.
HEAD remains75060940e57cb13b532f7c09ad47ec3abc45be1e, staged diff empty,
index SHA256 cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8.
Git reads use GIT_OPTIONAL_LOCKS=0. The goal remains active, with no
external blocker; actual residual control and both counterexample types
are still open.


## 2026-10-14 — Minimum-root ancestry, ternary restrictions, and a height barrier

Classification: progress. The preceding root-spine turn was also progress,
and its48hashes reauthenticated. The new21root local kernel module and
finite replay are detailed in the top memory and the new note
docs/MINIMUM-ROOT-PREDECESSORS.md. All23fresh sequential modules passed
in10.929sec, finalrun21:38:59.046171Z,50hashes. The21:40:02.127598Z
doc-only count review left all tested source/log/replay hashes unchanged.

The investigation did not find a cap or energy upper bound. Existing
branch-density work already allowed the summable leakage being considered.
The root-count exponent does not improve the older per-orbit packing
exponent, and a polynomial target count is too large atcutoff3^K for the
requiredsublinearK masked energy. The external clean clone remainedat
a7275d5a73814d3d9a400c6fe6577de9542b03a3 and was only read. Rechecked
the primary arxiv2608.27617v1 page; its missingstar3/Conjecture2 remains
explicit. No new external analytic result was assumed or kernel replayed.

Useful actual arithmetic: all-odd inverse ancestry preserves global
self-minimality; a strict additional contracting parent is absent from
the whole nonrepeating orbit; it may be divisible3and have zero-density
basin. A least counterexample's kthroot cannot have3^(k+1)|(a_k+1), and
saturationat3^k forces an exact all-odd block fromtheoriginalsource.
The firstsuccessor is1mod3orattainsitsmaximal(3A+1)/2value.

The kernel also proves this method's limitation: above3^d-1, whereA<2^d,
everyall-odd inverse ancestor is already>=A. More of the same inverse
family cannot exclude an escaping tail. Next investigate mixed parity
inverse words or an actual nonsummable relative branch estimate, retaining
the separate nontrivial-cycle problem. No smaller source or divergent
orbit was exhibited, and Collatz remains unresolved.

The axiom-free witness155,167,111 uses finite suffix minima onthe27prefix;
allthreeareseparatelykernelcheckedtoreach1. Python's8192sourcecensus and
4243blockpairs never assign global minima to unfinished paths. The19th
and20th arithmetic roots are the all-depth height comparison and barrier;
all21audited roots have standard logical axioms only or none.

ATTEMPT, README and top memory were updated. All jobs are terminal.
No agents, installations, credentials, staging, commits, or Git writes.
The index remainscedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8,
with staged diff empty. The full goal remains active; no external blocker.


## 2026-10-14 — One-even mixed ancestry beats the all-odd barrier

Classification: progress. The preceding turn completed the pending
hash/link verification of the root-predecessor milestone; this turn
adds actual mixed inverse arithmetic and an unbounded improvement family.
The30-root module, note, verifier and results are summarized at the top.

The exact two-block path and its parity count establish that one extra
even-input shortcut step suffices to defeat the old all-odd height
barrier by unbounded factors at increasing sources. The hypothesis that
a least counterexample actually encounters a useful target is retained.
No unknown orbit minimum or divergent source is inferred from a prefix.
The family sources are all divisible3, so their inverse basins remain
zero-density doubling rays; this is recorded as a written observation.

The exhaustive inverse/forward census led to a closed arithmetic
criterion: reduce b by all-odd inverses to c, then an extra even input
improves the minimum iff c=4mod9. The key arithmetic is kernel; complete
set-minimum assembly and the natural target density1/6 are written.
A least source itself cannot be4mod9(kernel). This does not control
frequency or relative height on an exceptional orbit.

Final verification21:57:16.224949Z:26fresh sequential builds12.980sec,
30roots,58hashes;50+28+14 prior manifest entries authenticated.
65536targets and65536forward sources agree on131072 minima comparisons;
10922 strict improvements,65536 residue comparisons,17 progression counts.
Two axiom-free numerical examples include a56-bit source reaching above
its old threshold atclock119, then1 at751. Four arrivals are kernel
witnessed and independently replayed; no interval convergence claim.
Modular lifting through128 is separate from exact family paths through10.

The written fixed-extra-even envelope shows why this still cannot
cover arbitrary heights from a fixed source. The Monks primary paper
was reviewed for the gap between residue reachability and a smaller
predecessor; no external theorem entered the kernel dependency chain.
The next ancestry question needs actual-orbit relative height control,
with general mixed word inversion now available. Full Collatz remains
unresolved, including both nontrivial cycles and divergent orbits.

ATTEMPT, README, and top memory are updated. No live jobs, agents,
installations, credentials, staging, commits, or Git writes. The index
SHA256 remainscedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8
and staged diff is empty. The active goal has no external blocker.

## 2026-10-15 — Near-source exit inheritance and the exact first target

Classification: progress. The user accidentally interrupted the active
goal and asked to continue. Resumed the completed 23-root first-target
module, strengthened the written consequence, and finished verification
and the research handoff. The preceding mixed-ancestry milestone remains
authenticated; its tested files were not changed.

The kernel half-source meeting applies at different ordinary clocks
and forces a two-halving exit to lie above twice a least source. This
gives exactly one extra even step after a maximal odd block of length
at least two at any qualifying value in the band up to twice A. It
does not assert that enough values return to that band.

The parameterized kernel first-target family has one-even inverse
minimum equal to its starting source even at arbitrarily large relative
target heights. The decisive written refinement applies to a least
counterexample itself: its known exclusions imply the explicit profile
K>=2, 3^K*q=3mod4, A!=2mod3, A!=4mod9 when A+1=2^K*q with q odd.
Its first20mod27 visit is therefore at2K+3 and its full zero/one-even
inverse minimum is exactly A. This first occurrence cannot yield the
desired strict contradiction. This general assembly is written; it is
not silently included among the 23 new kernel roots.

The independent finite census matched that profile with all4551
first-target equality cases among65536starts. There were60949strictly
smaller predecessors,36arrivals at1 before a target, and no above-source
or unfinished outcomes atclock4096. Equality implies the profile only
as a FINITE check here; a universal converse is not claimed.

Final full run2026-10-14T22:17:16.827471Z:27fresh sequential
Lean4.33.1 builds,14.570sec,23roots,58hashes;58prior entries validated.
The four axiom-free arrival witnesses are independently replayed.
Documentation-only review22:18:56.572088Z updates the note hash and
preserves every tested source, log and replay hash. All58current hashes
and new-note local links subsequently authenticate; git diff --check
passes. Details and exact remaining gaps are at the top of this memory.

README, ATTEMPT and reproduction commands now include the new milestone.
Both nontrivial cycles and divergent orbits remain unresolved. Next work
needs a useful later visit, longer inverse words, or actual quantitative
cap/residual control; sufficient-set reachability alone is inadequate.
No live jobs, agents, installs, credentials, staging or commits remain.
The index SHA256 is unchanged at
cedad64e614f84baaa0cb348e8d639558020d1ad7fefa40cb42e98301c3321e8;
the staged diff is empty. The unbounded goal remains active, without an
external blocker.

## 2026-10-15 — Exact inverse cost at repeated residue-20 visits

Previous goal turn: progress; it completed the interrupted first-target
milestone. Current turn: progress. The new 31-root return-ladder module
extends the analysis from one inverse even step to every prescribed
finite budget, with a kernel universal inverse relation and exact minima.

Initial exploration of later visits showed that source 27 does not
obtain a smaller one-even predecessor until its tenth visit; source
7527 needed fourteen in the finite census through 16384. This changed
the next question from a small visit bound to an unbounded construction.
The OOEO block first supplied long windows, but the simpler OOE block
gave the exact family n_R=8^R-5 and a useful negative-five companion.
The abandoned OOEO prototype was not added as a new result.

The decisive step is the companion invariant, including its integrality
at every inverse guard and its terminal ternary boundary. It bounds
the odd inverse count by 2e+1 and proves the exact minimum x_(i-r)
for r<=i. All words in the budget are covered; this is stronger in
formal scope than the preceding written zero/one-even optimization.
The kernel also constructs the attaining word and proves every actual
ordinary target visit in the long positive prefix. No fixed budget can
keep pace with arbitrarily long late windows in this varying-source family.

The full verification passed at 2026-10-14T22:41:48.423658Z:
28 fresh sequential Lean builds, 15.927 seconds, 31 roots, 60 hashes,
with all 58 prerequisite entries authenticated. Independent complete
forward and inverse censuses agree on 327680 minima through 65536 for
budgets 0..4. Full companion-tree replay covers 141333 nodes in 516
queries; larger actual family prefixes extend through R=1025.
Four axiom-free kernel arrival witnesses are independently replayed.
Documentation-only review at 22:45:12.588539Z updated the note hash,
preserving all tested sources, logs and replay. All 60 hashes, local
note links and new-file whitespace checked; git diff --check passed.

The important open boundary is r>i. Preliminary exploration, outside
the final verifier manifest, found no smaller ancestors for the twelve
targets at R=3,5,7 in a complete ascending forward cache through 2097147
sources (4553804 newly visited ordinary edges). Further bounded inverse
queries through budget24 also found no smaller source at selected
R=3,5,7,9,11,21 targets. These are exploratory Python observations,
not a theorem for all R or unrestricted ancestry. If pursuing that
boundary, reproduce the relevant observation rather than promote it.
At odd-count depth 2i+1 with more than i even steps, the negative
companion can cease to share the positive inverse guard; that is the
specific point the present proof does not control.

The two external pages cited in the note were read for scope only:
Sodelin's refined residue-20 ancestor selector and GettysburgResearch's
result catalog. No external theorem, external finite range, or claimed
proof was imported. The actual family has v3(4b_i+1)=3, while the other
coordinate v3(b_i+7)=2i+1 grows. These valuation observations are written
and separately checked, not additional unnamed kernel roots.

README, ATTEMPT, reproduction commands and the top memory are current.
The user committed preceding work during the turn: last observed HEAD
9daca496bba4d1ba2172cf338a8ceaf9463097f7 and index SHA256
4db425a7440cea411ba44230cbbeb2a6d674a3868ef0350deef245d412ba5572.
The staged diff is empty; no assistant staging or commits occurred.
All jobs are terminal. No agents, installations or credentials were used.
The goal remains active with no external blocker. Collatz, including
nontrivial cycles and divergence, remains unresolved.
