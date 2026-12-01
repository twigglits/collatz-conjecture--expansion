# Collatz project memory — archive part 9 (2026-11-21)

Archived verbatim from MEMORY.md on 2026-12-01, when that file reached
about 100 KB. Contents: the two 2026-11-21 blocks that were then its
oldest: the concurrent Claude lane (first-passage count kernel theorem,
power-saving descent, natural-density review) and the Codex milestone
"central record residue response".
Original MEMORY.md lines 1154-1529 (as the file was on 2026-12-01).

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_8.md](MEMORY_8.md). Newer part: [MEMORY.md](MEMORY.md) (current).

---

2026-11-21 CONCURRENT CLAUDE LANE (inserted by Claude at 06:15 local;
Codex's header above and milestones below are unchanged)

FILES OWNED BY THIS LANE: docs/POWER-SAVING-DESCENT.md,
lean/PowerSavingDescent.lean (14 kernel roots, propext/Quot.sound),
verify_power_saving_descent.py, results/power-saving-descent/.
FINAL at 04:06:30Z. Its review field is now FILLED; older remarks
below that it reads REVIEW-STATUS-PLACEHOLDER are superseded.
Editing any of those files changes the record hash; then re-run, in
this order: power_saving_descent, central_moment_barrier,
record_minimum_transfer, uniform_minimum_bootstrap,
central_bridge_density, record_correction_tail, record_waiting_law,
record_renewal, record_stationarity, record_height_transport,
record_scale_mixing, record_tilt_singularity. This was done once at
04:07-04:08Z: all passed and all manifests were consistent.

CONTENT (WRITTEN; second version, first-passage route):
Theorem 1: for 0<zeta<(1-alpha)/b, a=b(1/2+zeta), N_s=ceil(3s/(1-a)),
s>m>=1+3/(1-a), 2^(m+1)>=N_s:
 #{1<=x<2^s: T^i(x)>=2^m for all i<=N_s} <= s*N_s^2*2^s*exp(-2 zeta^2 m).
Corollaries: x^theta with a power saving for every theta>0;
(log x)^C outside X/(log X)^A; every threshold X(log X)^3 N0^-c.
Codex's RECORD-MINIMUM-DESCENT sharpens the last to (log X)^2 and
drops the conditions N<=h and 2^(m+1)>=N_s.
Lemmas: 2.1 bounded distortion, 2.2 multiplicity at a first passage,
2.3 linear first-passage transfer (factor N^2), 3.1 one stage,
4.1 chain. Section 5 keeps the fixed-time second-moment material:
same-total collisions sum_t 3^n 4^-t C_(n,t) <= 1+2n/3 (Lemma 5.2),
transfer 3^(n+1) N^2 <= (2n+3) 4^t #(A cap [1,3^n 2^d)) (Lemma 5.3),
and Proposition 5, for every L:
 P(parity block at times s..s+L-1 in B)
   <= P(Binom(s,1/2)<1+L/b) + 2^(1-s) + 5 s^1.5 sqrt(|B|/2^L).
HEADINGS AND NUMBERS ARE FROZEN: other notes link to
#53-the-transfer-inequality-and-the-stage-inequality.

REVIEW (model referee, own code, two rounds): all lemmas, Theorem 1,
Corollaries 2-4 and Proposition 5 reported correct as stated. The
constants of Section 1 were reproduced: N_s<=ceil(61.2 s) and rate
0.028854 bits per bit at zeta=1/10, first non-vacuous s=1511, and
(1.5) non-vacuous from s=27. No step uses uniformity or independence
of passage locations. Fixes were wording and checks that could not
fail. No earlier source was found for Corollaries 2-3 (not a priority
claim). NOT a human review. An explicit form of Theorem 1 is now
KERNEL-PROVED end to end (next paragraph).

KERNEL THEOREM (added 06:30-06:55 local): docs/FIRST-PASSAGE-COUNT.md,
lean/FirstPassageCount.lean (77 theorems, 1598 lines; propext,
Quot.sound, and Classical.choice in the counting roots; core Lean, no
native evaluation), verify_first_passage_count.py,
results/first-passage-count/ (passed 04:52:28Z).
KERNEL-PROVED, with NO external theorem (descent_count):
 for m>=70, s>=m, 50*s <= 2^(m+1):
 #{x<2^s : T^i(x)>=2^m for all 0<=i<=50*s}
     <= 3*(1+s*(50*s)^2)*2^s*(3125/3456)^floor(m/5).
Rate (1/5)log2(3456/3125) = 0.02905 bits per bit of m; non-vacuous
from s=1541 (m=s-1); at s=10^4, m=5000 the proportion is <= 2^-92.5.
This is an explicit form of Theorem 1 of POWER-SAVING-DESCENT.md
(k = floor(3(sigma-1)/5), i.e. zeta=1/10; next scale
ceil(8(k+1)/5) from 3^5<=2^8; time 50 s).
Ingredients, all kernel: class_count, transfer_count (Lemmas 2.2,
2.3 as bounds on lengths of strictly increasing lists),
stage_descent, block_word_count (the two halves of Lemma 3.1),
chain_count (Proposition 4.1 for any admissible chain, with exact
word counts atLeast = Pascal recursion), chernoff
(atLeast L j * p^j * q^i <= (p+q)^L for q<=p, i+j=L) and
tail_three_fifths (replace Hoeffding), block_descent.
KERNEL COROLLARIES: polylog_descent: m>=70, s>=m,
7503*s^(A+3) <= 2^floor(m/35) imply
#{x<2^s : T^i(x)>=2^m for all i<=50 s} * s^A <= 2^s (uses
(3456/3125)^7>=2, rate_two). million_bits: below 2^1048576 at most
one integer in 1048576 stays >= 2^3255 for 52428800 steps.
ten_thousand_bits: below 2^10000 at most 2^9908 stay >= 2^5000 for
500000 steps (kernel decides one inequality of 11,700-bit integers
by `decide`; needs `set_option exponentiation.threshold 20000`).
STILL WRITTEN: only the versions with real exponents:
Col_min(x) < 2(log2(2X+2))^C outside O(X/(log X)^A) for
C > 34.43(A+3); power saving for X^theta.
LITERATURE POSITION (searches of 2026-11-21; NOT a priority claim):
Korec 1994 has natural density for Col_min(N) < N^theta only for
theta > log 3/log 4 = 0.7924. Tao 2022 has every f -> infinity but in
LOGARITHMIC density, and writes that iterating Korec fails because
uniform measure has no invariance under the map. arXiv:2111.06170
(generalised Collatz maps, 2021) extends Korec with the same kind of
exponent and calls natural density for Tao's theorem out of reach.
arXiv:2603.11066 (2026, exploratory, human-LLM) has no N^epsilon or
polylog natural-density statement in the parts read. No source was
found for natural density with thresholds N^epsilon (all epsilon>0)
or (log N)^C, which is what Corollaries 2-3 and the kernel statement
polylog_descent give. Stronger claims (any f, natural density) exist
only on Tao's method: this repo's written ND note and the external
unreviewed Nashida preprint cited in UNIFORM-MINIMUM-BOOTSTRAP.
The step that makes the iteration work is the first-passage transfer
(Lemma 2.3 / transfer_count): a quasi-invariance of counting measure
with loss N^2, affordable while exceptional sets are below N^-2.
Lean notes: `generalize` of a term containing big numeral powers hit
maxRecDepth; pass the terms to a small general lemma (cancel_rate)
instead. Unifying 2^1048576 with 2^(a+b) warns about the
exponentiation threshold; rewrite a+b first.
NOT REPLAYABLE: the final bound is vacuous below s=1541; replays
cover only the intermediate statements. No independent review of the
formal statement's reading is recorded.
Nothing hashes this record. It authenticates the power-saving record,
so re-run verify_first_passage_count.py after any change there.
Core-Lean techniques that worked (reuse): sets as lists with
Pairwise (<); length bounds by filter splitting; the integer
inequality (3h+1)^k*2h <= (3h)^k*(2h+k) for k<=h in place of e^(1/3);
word count through the two lifts r and r+2^L of a residue, with no
bijection; Chernoff by induction on Pascal's rule; first passage as a
bounded search function; chains as lists of (sigma,k) with a
recursive validity predicate; generalize large subterms, then calc
with Nat.mul_le_mul and ac_rfl; omega treats products as atoms.

FLOAT OBSERVATIONS (scratch, not certificates). All starts of D_s,
first passage below 2^mu, density relative to uniform on D_mu:
- squared L2 norm 2.79 (mu=8), 2.98 (12), 3.02 (16), 3.03 (20),
  constant in s for s<=27; sup about 1.1*mu (7.5, 14.6, 17.4, 21.2).
- TV between the laws from D_s and D_(s+1) is about
  0.36*2^(-(s-mu)/2): 0.178, 0.113, 0.071, ..., 0.0012 at gaps 2..15,
  the same for every mu. This is the size of counting noise among
  2^(s-mu) ancestors. Integer s only, so it says nothing about other
  dyadic phases.
  CORRECTION (referee enumeration, 2026-11-21): this law is a
  TRANSIENT. At mu=8 it holds to gap about 19 and then flattens:
  sum|p-q| = 4.85e-4, 3.19e-4, 2.48e-4, 1.94e-4, 1.82e-4 at gaps 20,
  22, 24, 26, 27 (1.95 to 8.3 times the law). Same crossover at
  mu=12. Do not extrapolate it.

HEURISTIC, NOT A THEOREM: in the branching picture of the inverse
tree the weights satisfy sum_a 3*4^-a = 1, the critical case for an
L2-bounded density. That matches the linear growth of the fixed-time
energy. With a floor (first passage) the size-biased backward walk
drifts down, 1/4 - (3/4)(b-1) = -0.189 per step, and is killed. This
is the expected reason the passage density looks L2-bounded.

DO NOT RETRY (analysed; blocked for elementary methods):
- an s-uniform transfer bound P(Pass in A) <= C(mu)*delta^eta. Any
  such bound gives bounded minima in natural density, so it is at
  least as hard as Tao's theorem. Every bounded-distortion count
  carries the passage-time and distortion factors N ~ log X.
- multiplying stage events along one orbit. An event on the first t
  parities after a passage factorises only against passages at least
  t bits lower, while t parities descend about 0.21 t bits.
- improving the exponent 2 zeta^2 log2(e) < 0.0494. It is the density
  of non-descending integers at the bottom scale (classical 0.95).
- an explicit positive density of convergence from the 2^68
  computation: the explicit bounds are vacuous below s about 1500.
REVIEW OF THE NATURAL-DENSITY NOTE (finished 06:50 local). A separate
model instance (adversarial brief, read-only; NOT a human) refereed
docs/NATURAL-DENSITY-ALMOST-BOUNDED.md with Tao's paper at hand, then
UNIFORM-MINIMUM-BOOTSTRAP (3)-(6) and RECORD-MINIMUM-DESCENT (5)-(10).
VERDICT: no error and no gap found. Lemma 2.1, Cor 2.2, Prop 2.3,
Lemma 3.1, every step of Prop 4.1 (including uniformity over all real
y, z in [x^alpha, x^(alpha^2)], hence all dyadic phases), Sections
5-6 and the bootstrap/record deductions were re-derived and judged
correct, CONDITIONAL on the cited external results (Tao Props 1.9 and
7.3 as published, Petrov's local limit theorem, a finite
irrationality exponent of log_2 3, the measure form of Erdos-Turan).
NOT checked: Tao's own proofs; the primary sources (quoted from
memory); any Lean file; verify_natural_density.py; the ten other
notes citing the target. Nothing was tested in its asymptotic regime
(m_0>=1 already needs log x >= 1e5).
FINDINGS, all citation or wording (the notes are Codex's: relayed by
hardline, NOT edited by this lane):
 C1 lines 181-183: "the repository's explicit bound gives mu<=5.2
    for h>=10^4000" is unsupported. EXPLICIT-LOG-GAP (1) assumes
    lambda>0 (one side); Lemma 3.1 needs ||h beta|| from both sides.
    Delete the sentence; Rhin suffices. (One-sidedness confirmed by
    me.)
 C2 lines 113-114: Tao's event E is his (6.2), not (6.1). (Confirmed
    in the local copy.)
 C3 lines 172-177: the weighted Erdos-Turan bound needs a reference
    (Niederreiter-Philipp 1973, or Selberg-Vaaler majorants); its 1/H
    term carries the total mass.
 W1 line 150: "Lemma 2.2(i)" is Tao's. W2 lines 189-193: the four
    float values understate sup over real tau of |R - 1/ln(4/3)|
    (2.1e-2 at tau=20, 2.8e-3 at 1e3, 1.1e-3 at 1e5). W3: the window
    k^0.6 holds only 38-55% of the mass for tau<=5000. W4 lines
    55-56: "uses nothing else about the family" is loose.
 N1 lines 343-345: the note's proof of c'(Z)<<1 departs from Tao's
    Lemma 5.3, whose last line in the local copy sums
    2^(-a_[1,m0]/2) over all words, which is (1+sqrt 2)^m0 and not
    O(1). The note's version (sum 2^-A (a+1) = 3 plus a tail) is
    right. (Last line of Tao's proof confirmed by me in the local
    ar5iv copy; his lemma holds with the unweakened bound
    2^-a_[1,m0] * a_m0.)
CALIBRATION (referee's exact enumeration, scratch /tmp/cz_referee_nd):
laws from windows with DIFFERENT dyadic phases do not approach each
other at feasible sizes: sum|p-q| about 3.7e-3 (x=2^8) and 5.5e-3
(x=2^12), flat in log2(y/x) up to 26, and the same for a phase shift
of 1/106 as for 1/2. This is the Fourier sum of Lemma 3.1: mode h has
amplitude 2/((2-beta)|ln 2 - 2 pi i h|) and decays at rate
(2 pi ||h beta||)^2/(2-beta)^3 per bit: h=53 gives 0.42% with e-fold
200 bits, h=665 gives 0.033% with e-fold 4.6e5 bits. The log^-c
stability of Prop 4.1 is consistent with the data and invisible in
any computation.

2026-11-21 LATEST MILESTONE: CENTRAL RECORD RESIDUE RESPONSE

New artifacts:
- docs/RECORD-RESIDUE-RESPONSE.md
- lean/RecordResidueResponse.lean
- verify_record_residue_response.py
- results/record-residue-response/{verification.json,axioms.txt,finite-checks.json,exit-residues.json}
README and ATTEMPT, including reproduction, are updated.

UNCONDITIONAL SUBLINEAR-DEPTH CONTROL:
Let nu_n=law(Y_w | A_n=2n,E_n) be the central actual canonical
record law; sigma=law(F_infinity | R_infinity), q=Pr(R_infinity)>1/4.
The chronological word(1,3,2,...,2) proves Pr(E_n|A_n=2n)>0 for
all n>=2: the first pair descends, cannot end at1, and its gap-two
tail stays above1 and descends. Supporting arithmetic is KERNEL.

For a prefix of length m<n,total s, its central/fair likelihood is
R(n;m,s)=Pr(A_(n-m)=2n-s)/p_n. The negative-binomial maximum is
b_(n-m-1)/2,where b_k=4^-k binom(2k,k),and p_n=b_n/2.
For m<=n-2, max R=b_(n-m-1)/b_n, whose square is<=n/(n-m-1).
Telescope4k^2(k-1)<=k(2k-1)^2. Hence the prefix TV is
  <=(m+1)/(2*(n-m-1)).
Kernel mode and ratio budgets support the WRITTEN count/probability.

For first exit T=j,total H_j=floor(j log_2 3), u_j=Pr(T=j)<=r^j,
r35/36. Forj<=n/2,n>=4, the exact product gives
|log R(n;j,H_j)|<=3j^2/n and0<R<=2, thus|R-1|<=6j^2/n.
The preceding exact counts plus tails enclose M2=sum j^2u_j<13
(partial about12.837341392263841). For unnormalized residue vectors
G_(n,m)=Pr(F_m=.,R_n | A_n=2n),G_m=q*sigma_mod3^m,
decompose R_m minus the disjoint later exits. Then
  ||G_(n,m)-G_m||_1 <=(m+1)/(n-m-1)+78/n
                         +36(4n+1)r^(floor(n/2)+1).
Forj>n/2 use R<=1/p_n<=4n; forj>=n useR0.
Adding the previous actual discrepancy
chi_n=4(n+1)^3*(3/8)^floor(n/36),n>=36,and normalizing gives
  TV(nu_n mod3^m,sigma mod3^m)
   <=4*[(m+1)/(n-m-1)+78/n+36(4n+1)r^(floor(n/2)+1)+chi_n].
It is O((m+1)/n) uniformly for m=o(n). At n4608,m64 the upper
bound is<1/8: use r^256<1/1000,r^2305<10^-27,chi_n<2^-128.
Those constants are kernel checked, population NOT ENUMERATED.
No Tao or(J) input. This is comparison with sigma's own projection,
NOT uniform lifting from coarse classes, nor full-depth convergence.

SIGNED RESPONSE AT FIXED DEPTH:
Use h(j,s)=(2j+3(s-2j)-(s-2j)^2)/4. Put
  B_m(z)=E[h(m,A_m)1_(R_m,F_m=z)]
       -sum_(j>m)h(j,H_j)Pr(T=j,F_m=z).
It has mass c from the preceding central mass theorem. For1<=j<=s,
n>=16s^2, |R(n;j,s)-1-h(j,s)/n|<=8s^4/n^2. Proof:
|h|<=s^2, logarithmic remainder<=2s^3/n^2, |log R|<=1/8,
then the elementary exponential remainder. All analytic steps WRITTEN.

An explicit unnormalized L1 remainder, for M>=m,16M^2<=n, is
  8*(V_m+M4)/n^2+(4n+1)*(a_mM+T0(M))
    +((9m^2+6m)*a_mM+T2(M))/n,
where V_m=EA_m^4=16m^4+48m^3+60m^2+26m,
a_mM=2^m*(3/4)^M, M4=sum j^4u_j<15080,
Tk(M)=sum_(j>M)j^k r^j. The base tail uses E(4/3)^A_m=2^m
and E[A_m^2*(4/3)^A_m]=(9m^2+6m)*2^m. Choose M=floor(sqrt n/4).
Exponential actual transfer and normalization prove, for fixed m,
  nu_n_mod3^m = sigma_mod3^m+Gamma_m/n+O_m(n^-2) in L1,
  Gamma_m=(B_m-c*sigma_mod3^m)/q.
The signed vectors have mass0 and are consistent under projection.
New written bound: D=A_m-2m has mean0 and variance2m, while
h=m/2+3D/4-D^2/4, so E|h|<=m+3/4*sqrt(2m). The later-exit
score L1 is <13. Thus ||B_m||_1<=m+3/4*sqrt(2m)+13 and, since
q>1/4, ||Gamma_m||_1<=8*(m+3/4*sqrt(2m)+13). This is a linear
growth bound, not uniform bounded variation or a finite-variation
signed measure on full 3-adics. Combining the explicit remainder (9)
with M=floor(sqrt(n)/4) gives the written growing-depth strengthening:
for every m=o(n^(1/4)), ||nu_n^[m]-sigma^[m]-Gamma_m/n||_1=o(1/n).
Indeed the polynomial contribution is O((m^4+1)/n^2), and both
cutoff tails decay like polynomials times 2^m*(3/4)^M+r^M; actual
transfer is exponentially small. This improves the zeroth-order bound
but says nothing at integer-scale depth. New exact rational checks
averaging the absolute base-prefix likelihood remainder (record-free)
for (m,n)=(1,100),(2,100),(4,100),(8,256),(16,1024) give n^2 times
remainder 0.719885,2.109127,7.004702,25.555072,95.377594, consistent
with O(m^2) instead of the pointwise O(m^4); this is only a finite
check, not a proved estimate, and ignores first-exit remainders.
Rigorous cutoff remains m=o(n^(1/4)). No new result about individual
orbits. Python compilation and diff check pass.

BIAS DERIVATIVES AND WHY ONE BIAS PARAMETER IS INSUFFICIENT:
For p near1/2, define G_p,m=Pr_p(F_m=.,R_infinity),q_p=sumG,
sigma_p=G_p,m/q_p,using positive gaps p(1-p)^(a-1).
On p in[15/32,17/32], the rational envelope expectation is
35p/(8+20p)<=595/596<1. First-exit weights and derivatives have
uniform geometric tails times polynomials; base prefix moments
are finite. Thus the finite projections are C2 near1/2 (WRITTEN).
For weightw of lengthj,total s,D=s-2j, at p1/2:
  w'/w=-2D, w''/w=4(D^2-s), h(j,s)w=-w''/16-w'/4.
So B_m=-(1/16)G''_(1/2,m)-(1/4)G'_(1/2,m).

Exact interval results at modulus9, approximate values:
 z       sigma          Gamma           D=d sigma_p/dp at1/2
 1   .311368016974   .182587790194    .185872921958
 2   .199518904207   .092212726974    .100064322507
 4   .145861128038  -.048849538134   -.048995127031
 5   .187852245957   .002196196559   -.002140388902
 7   .102110176623  -.101255278665   -.107181138815
 8   .053289528200  -.126891896928   -.127620589717
Other residues are exactly0. Projection to1mod3 gives
  .0324829733946<Gamma_1(1)<.0324829733948.
Hence actual normalized mod3 TV equals Gamma_1(1)/n+O(n^-2),
making the fixed-depth1/n rate SHARP even after conditioning E_n.
The mod9 leading TV coefficient lies in
(.2769967137273,.2769967137277).

Intervals certify abs(Gamma1*D5-Gamma5*D1)>3/4000 and
abs(D1)+abs(D5)<19/100. Thus for ANY realdelta,
max_(z1,5)|Gamma_z-delta*D_z|>1/256. Rational budget is KERNEL.
For EVERY sequence p_n->1/2,
  liminf n*TV(nu_n_mod9,sigma_p_n_mod9)>=1/256.
Bounded n(p_n-.5) uses convergent subsequences and the determinant;
unbounded magnitude makes scaled error diverge at residue1.
This is a WRITTEN asymptotic obstruction to a nearby one-parameter
bias adjustment, not to every richer conditional restart law.

COUNTING/INTERVAL CERTIFICATE DETAILS:
At modulus9, surviving prefix counts satisfy
 c_j(t,z)=1_(t>H_j)*sum_(v<t)c_(j-1)(v,z-3^(j-1)*2^-t),
with shifts zero forj>2. Independent binary recurrence retains
the first two odd-letter contributions, then freezes the residue.
They agree in all2048*9 cells through total3246, and their sums
match the authenticated old scalar counts. Base prefix total cutoff
is256; its probability tail<=4*(3/4)^256, and score tail<=48 times
that. Exit tail errors use Tk(2048). Weight-derivative tail bounds
are2*T1 and12*T2; base errors2 and8 times the second-moment tail.
Rational interval operations prove the signs and determinant.
A separate closed depth-one base (G=1/3,B=4/27 for1mod3), followed
by later exit subtraction, agrees with the projected intervals.

VERIFICATION passed2026-11-21T04:54:16.148681+00:00:
- 21 new kernel roots,3 reused mode/score/exit roots; six fresh
  sequential modules,4.461s,standard axioms only,no native evaluation.
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 18432 independent exit-residue cells,2048 lengths,clock3246.
- 256 central residue vectors (n3..256,512,1024) agree with an
  independent first-exit decomposition; ten exact coefficient-record
  samples through n2048 illustrate but do not prove the asymptotics.
- 2551 pointwise prefix peak checks;31 exact prefix TV checks,
  24 informative bounds;254 exit likelihood checks;128 general
  first-order likelihood remainder checks.
- 65535 words,total<=16;20130 actual records,90 independent finite
  exit-residue cells;127 positive central witness lengths n2..128.
- Authenticated81 parent manifest entries;new manifest20.
- Reproduce: python3 verify_record_residue_response.py --threads 16

All this lane's jobs are terminal. No new external analytic input,
agents, installations, credentials, staging or commits. Concurrent
first-passage proofs and the Claude handoff were preserved. Index
entries SHA256 still a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
NEXT RESEARCH: retain the signed conditional law, not merely a changed
geometric bias. The result controls any sublinear coarse depth,
but still leaves finer integer digits and exceptional orbits open.

NEXT SOURCE AUDIT (concurrent review received during this milestone):
Before using the old natural-density note as a fresh dependency,
address the citation/wording findings in the Claude block above.
C1 is independently confirmed: EXPLICIT-LOG-GAP(1) is ONE-SIDED and
does not justify the claimed two-sided irrationality exponent5.2.
Do not reuse that sentence; the finite Rhin exponent is the intended
remaining input. C2 changes the Tao exceptional-event reference to
(6.2). C3 should display total weighted mass/H and cite a primary
Erdos-Turan majorant source. W1 must name Tao's Lemma2.2(i).
W2/W3 are warnings not to extrapolate the four finite renewal values
or the finite k^0.6 window. W4 qualifies the scale-family assertion.
No older source or manifest has been changed yet. Editing
docs/NATURAL-DENSITY-ALMOST-BOUNDED.md affects14 directly referencing
records (including central-bridge-density and uniform-minimum-bootstrap)
and their downstream hash chain; prepare one complete correction and
refresh verification sequentially, reusing prior checks where allowed.
The current residue theorem uses NONE of those external density inputs.
Local review sources are /tmp/cz_referee_nd/tao.txt and the other
/tmp/cz_referee_nd files. The separate model review found no proof gap
conditional on external inputs, but did not recheck those primary
sources; it is not a human review. Tavily skill was reread while
scoping the audit, but no search or installation was run this turn.
