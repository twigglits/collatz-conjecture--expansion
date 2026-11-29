# Collatz project memory — archive part 3 of 8 (2026-10-13 to 2026-10-14)

Archived verbatim from MEMORY.md on 2026-11-21 when the file was split
for size. Contents: dated log from '2026-10-13: corrections stopped at gap boundaries and half-power moments' through '2026-10-14: signed arrival windows isolate upward growth and reversed costs'.
Original MEMORY.md lines 12079-14759.

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_2.md](MEMORY_2.md). Newer part: [MEMORY_4.md](MEMORY_4.md).

---

## 2026-10-13: corrections stopped at gap boundaries and half-power moments

The preceding return-image turn was progress. At this turn's start its
twenty recorded hashes and the clock record's eleven hashes matched.
This turn also made progress: a different stopping argument improves
the moment range, the explicit return-cycle constant, and the image
truncation rate. No full proof or counterexample was found. The user's
unbounded Collatz goal remains active; no blocker requires user input.

Added docs/RETURN-CORRECTION-MOMENTS.md,
lean/ReturnCorrectionMoments.lean,
verify_return_correction_moments.py, and
results/return-correction-moments. README and ATTEMPT were updated.
The earlier hashed notes, source files, and records were not rewritten.

The probability law is still the coherent full binary residue law,
equivalently Haar binary input. After each finite stopping prefix each
endpoint's next parity is conditionally fair; paired parities are
dependent. No infinite-time uniform law on a fixed finite integer
interval is assumed. For the actual affine coefficients
  U^t(X)=lambda_t X+B_t, lambda_t=3^a/2^t, B_0=0,
the conditional identities are
  E(lambda_(t+1)|F_t)=lambda_t,
  E(B_(t+1)|F_t)=B_t+1/4.

NEW KERNEL inputs (twelve audited roots): actual additive numerator
recurrence, residue lift, and two-child sum; the algebraic power identity;
an exact finite stopping-tree correction identity, clock bound, and
slope identity; named reuse of the prior gap-boundary clock budget;
quarter-root comparisons, drift/small-set constants, prescribed-attempt
constants, and the odd-offset bit bound. The correction tree has
P=d4^h E B_terminal, Q=2^h E extra_clock, initial B=N/d, and satisfies
4P=4^(h+1)N+d2^h Q. The stopped slope numerator is 4^h A from A/d.
Their probability interpretation and infinite stopping are WRITTEN.

WRITTEN boundary-stop proof: for odd initial separation D, sigma_K is
the physical time of first gap-walk exit from 0..K, including the first
departure step. The earlier proof gives upper-exit probability 1/K and
E sigma_K<=9K-8. For K=1, sigma_K=1. Even D has tau=1 and can use
sigma_K=1 without an upper exit. For S=sigma_K truncated at n,
  E B_S=E S/4, E lambda_S=1.
Fatou, nonnegativity, and monotone convergence give only the inequalities
  E B_sigmaK<=(9K-8)/4, E lambda_sigmaK<=1.
Do not claim equality at the unbounded stop or assume uniform
integrability. On lower exit sigma_K=tau, the first positive count
return. Therefore, for L>=1,
  Pr(B_tau>L)<=1/K+(9K-8)/(4L).
Taking K=floor(sqrt(L))+1 proves
  Pr(B_tau>L)<=7/(2 sqrt(L)),
  E B_tau^beta<=m_beta=1+7beta/(1-2beta), 0<beta<1/2.
Each endpoint's quarter-power moment is at most 9/2, uniformly in D
and conditionally at every return boundary. No independence is used.

WRITTEN direct returned-separation tail: at equal counts,
  D'<=D lambda_tau+B_tau^(1)+B_tau^(2).
The nonnegative process Z_t=D lambda_t^(1)+B_t^(1)+B_t^(2) has drift
1/2. The same stopped calculation yields
  E Z_sigmaK<=D+(9K-8)/2,
  Pr(D'>L)<=1/K+[D+(9K-8)/2]/L<=(D+6)/sqrt(L).
For adjacent starts D=1 the coefficient is seven. This is under the
full unconditioned binary law; restricting nonnegative sums to even,
nonfused return prefixes decreases them.

WRITTEN improved cycle budget: for beta<1/2,
  E (D')^beta<=r_beta D^beta+2m_beta,
  r_beta=(2^(-beta)+(3/2)^beta)/2<1.
Use nonnegative stopped slope powers after time one to get
E lambda_tau^beta<=r_beta, since tau>=1. At beta=1/4, the exact root
comparisons 120^4<2*101^4 and 3*120^4<2*133^4 imply r_beta<39/40:
  E (D')^(1/4)<=(39/40)D^(1/4)+9.
With V=D^(1/4) and R=400^4=25,600,000,000<2^35, the drift is at
most minus one outside R, so expected return-cycle time to R is <=V.
The existing prescribed descent paths shrink separation by at most
3/4 each cycle; (3/4)^4<1/2 gives at most 140 cycles from D<=R.
Each uses at most 37 bits because c=(3D+1)/2<2^36. Thus each attempt
succeeds with conditional probability >=2^-5180. From V<=400,
the expected V after any number of cycles stays <=400, using
(39/40)*400+9=399. Attempt plus reentry therefore costs at most 540
in conditional expectation. Summing over the geometric bound for
reached attempts proves
  E N<=C_quarter:=540*2^5180.
Attempts are not assumed independent. This supersedes the numeric
constant 2187414*2^454272, not the existing valid exponent bounds.
It also gives
  E sum_(j<N) D_j^beta<=[1+2m_beta C_quarter]/(1-r_beta), beta<1/2,
and at beta=1/4 the bound 40(1+9 C_quarter).
The fusion-clock upper tail can use 14 C_quarter/sqrt(H), and the
actual-energy bound 28 C_quarter sqrt(ceil(121s/50))+23/4. The
physical mean fusion time remains infinite, and bounded energy is open.

WRITTEN image consequences: the logarithmic-moment parameter region
is now beta>=0, alpha>0, beta+alpha<1/2. Choose
beta/(1-2alpha)<beta'<1/2 and reuse the prior Holder and Jensen proofs.
More sharply, from the two adjacent-pair tails
Pr(tau>H)<=7/sqrt(H) and Pr(D'>u)<=7/sqrt(u), integration split at H
gives
  E[(D')^beta 1_(tau>H)]<=7 H^(beta-1/2)/(1-2beta).
For beta=0 use the clock tail on nonfused prefixes. Thus, for H>=1,
  ||K_beta-K_(beta,H)||_1<=7 H^(beta-1/2)/(1-2beta), 0<=beta<1/2.
This reaches the endpoint decay rate, improving the prior strict
Holder exponent. Ternary conditional projection at depth L>=1 has
L1 error at most 14 L^(beta-1/2)/(1-2beta). The finite-integer-interval
formulas and their depth/length errors are unchanged; the unweighted
quarter-logarithmic constants 80 and 82 remain valid. No beta=1/2
moment, L^p density bound for p>1, or actual-gradient pairing is proved.

Fresh verification passed at 2026-10-13T18:04:21.422785+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Six modules
were freshly built sequentially. All twelve roots use only standard
axioms; there were no warnings, admitted proofs, or native evaluation.
The control, clock, and image records had 14, 11, and 20 hashes
authenticated respectively. The new verification manifest has 21 hashes.

Exact finite replay passed: 16383 direct affine child identities;
14 full-period correction/slope masses; 12130 independently recomputed
stopped endpoint trajectories; 272774 actual stopping-tree edges;
1092 bounded stopped laws; 4992 finite correction-tail comparisons;
78 finite returned-separation tail checks; 41524 prescribed return
cycles across 4167 fusion paths; nine constant comparisons;
20405 rational tail-bound comparisons; and 2450 exact truncation
coefficient identities. Stopping trees used thirteen separations,
including values near R and 2^35, six gap barriers, and horizon 14.
Prescribed fusion samples included all D<=4096, dyadic boundary values,
and values near R; the observed maximum was 42 cycles and 81 bits.
These finite observations do not replace the general written bounds.
No floating arithmetic was used in verification decisions.

Exploration only: /tmp/collatz-return-image-l2.rs and its executable/CSV
enumerate the nonfused even-prefix image density through depth 24. The
trie evaluates exactly
  integral K_H^2=sum_(i,j) p_i p_j 3^min(a_i,a_j)
                    1_(compatible ternary image cylinders).
The CSV stores binary-mass numerator over 2^24 and squared-density
numerator over 2^48. Diagnostic floating values were about 0.002197 at
H=6, 0.056691 at H=10, 0.168366 at H=14, 0.274069 at H=18, and
0.416410 at H=24. At depth 24 there were 1,931,482 live prefixes and
54,364 trie nodes. No convergence or divergence conclusion follows,
and this exploration is not part of the new verification manifest.

NEXT: use the stronger separation-weighted image estimates in the
actual future-gradient pairing, or prove a direct integrated return
comparison. The unweighted coalescence-only certificate already has
its square-root growth order. Merely improving its constants, or
sampling deeper L2 image densities, does not establish bounded energy.
A possible additional route is exponential moments of the number of
return cycles from the multiplicative drift outside R; this has not
been adopted or verified. The exploratory tilted-slope return-law idea
is also unproved and unused. Escape and additional cycles remain open.
All processes are terminal. No agents, installations, credentials,
staging, commits, or other Git writes occurred.

## 2026-10-13: exponential cycle count and the all-return occupation density

The previous stopped-correction turn was progress. This turn authenticated
its 21 hashes, the image record's 20, and the ordered-drift record's 16
before proceeding. The new work is also progress: it controls the
sampling density accumulated over every nonfused count return, and
rules out a scalar pointwise charge at a return. The full user objective
remains active and unresolved. There is no genuine user/external blocker.

Added docs/RETURN-OCCUPATION-DENSITY.md,
lean/ReturnOccupationDensity.lean,
verify_return_occupation_density.py, and
results/return-occupation-density. Updated README and ATTEMPT.
Earlier hashed sources and records were not changed.

NEW KERNEL arithmetic (fifteen roots):
- The fixed even first-return cylinder r=48 mod 64 has tau=6,
  common count two, and endpoints 9q+8,9q+7; alive through time five.
- The persistent family 2n_j=16(64^j-1)/9, even j>=2, returns at
  six to X=2^(6j-2)+1 and Y=2^(6j-2).
- Odd counts are nondecreasing in the clock; for a>=2 and
  0<t<=3a-2, wt_t(2^(2a)+1)>wt_t(2^(2a)). This verifies that the
  whole known persistent window lies within the SECOND count excursion.
- Multiplicative drift arithmetic outside V>=400; a general finite
  inverse Bernoulli inequality and its exponential linearization;
  the rational denominator and failed-attempt contraction inequalities;
  half-power root comparisons and the total attempt constant.
- Selected all-return cubic weights are bounded by full-period cubic
  mass; cumulative slope-column numerator plus 2^(H+1) is <=2*4^H.

WRITTEN obstruction: the earlier family has unaveraged negative drift
at least 5(3j-4)/128 during that second excursion. Its first-return
data (tau,a,D) are always (6,2,1), with common multiplier 9/64.
Thus no finite function of these data alone bounds the accumulated
pointwise excursion cost. Separation moments do not repair that
pointwise approach, even when the separation is exactly one. The
displayed source cells are rare; this does not refute integrated bounds.

WRITTEN exponential cycle moment, now adopted (superseding the previous
entry's tentative suggestion): retain D_j, N, V=D^(1/4), R=400^4,
and the conditional drift E V_next<=(39/40)V+9. Outside D<=R,
this is at most qV with q=399/400. If sigma is the cycle count to
reach D<=R, the killed potential gives
  Pr(sigma>n)<=V(D)q^n/400,
  E s^sigma<=1+(s-1)V(D)/[400(1-sq)], 1<s<1/q.
These are conditional estimates given any finite return history;
neither Markov independence nor independent attempts is needed.

Take the previous attempt length M=140 and success lower bound
p=2^-5180. Set delta=p/4096=2^-5192 and s=1+delta. An attempt
starts in the positive part of D<=R, runs M cycles with zero absorbing,
then waits to reach D<=R again if needed. It can fuse during this
reentry. Use the upper-bound attempt length L=M+sigma, even when
fusion occurred earlier. Since E V(D_M)<=400,
  E[s^L 1_failed | attempt start]
       <=s^M[1-p+delta/(1-sq)]<=1-p/2=:rho<1.
The arithmetic uses 1-sq>=1/800, s^140<=1+280delta, and
(1+280delta)(1-p+800delta)<=1-p/2. The last inequality is proved
with cleared rational denominators for arbitrary 0<=p<=1.

IMPORTANT: fusion during reentry can take MORE than M cycles. Do not
bound successful length by M. Instead bound the entire attempt:
  E s^L<=s^M[1+delta/(1-sq)]
         <=(1+280delta)(1+800delta)<=2.
The discounted probability of reaching attempt k is <=rho^(k-1).
Summing the successful contributions gives
  E(1+2^-5192)^N<=A:=4/p=2^5182.
This is a WRITTEN probability theorem. It concerns return-cycle count,
not physical clock. The physical fusion time still has infinite mean.

WRITTEN occupation measure: for physical return clocks S_j, fusion
clock T=S_N, and C=540*2^5180, define
  integral g dnu = E sum_(1<=j<N) g(D_j,S_j).
Its total mass is <=C. From the prior Pr(T>H)<=14C/sqrt(H) and
the new exponential cycle moment, for integer ell>=1,
  nu(S>H)<=14C ell/sqrt(H)+A s^(1-ell)/delta.
Taking ell=max(1,ceil(logH/[2logs])) gives
  nu(S>H)<=[A_T+B_T logH]/sqrt(H), H>=1,
  A_T=14C+A s/delta, B_T=7C/logs.

For gamma in [1/4,1/2), convexity of r_gamma and the two endpoint
root comparisons give r_gamma<=39/40. Since
2m_gamma<=7/(1-2gamma), the summed separation moment obeys
  integral D^gamma dnu<=B/(1-2gamma), B=40(1+7C).
For u>=16 choose gamma=1/2-1/log_2(u), and for u<16 use mass<=C:
  nu(D>u)<=B(1+log_2 u)/sqrt(u), u>=1.
Consequently D+1+S has every nu moment below 1/2, and
  E sum_(1<=j<N) D_j^beta(1+S_j)^alpha<infinity
for beta>=0, alpha>0, beta+alpha<1/2. No independence is assumed.

WRITTEN all-return density: index EVERY nonfused even-source return
prefix i, not just first returns. Ancestors and descendants can both
appear. Let t_i be its total source clock, a_i its common total odd
count, x_i=U^t_i(r_i), D_i>0 its separation, p_i=2^-t_i, and
  F_i(z)=3^a_i 1_(z=x_i mod 3^a_i),
  K*_beta=sum_i p_i D_i^beta F_i.
Its Haar mass M*_beta is finite for beta<1/2. With
Mbar=max(1,M*_beta), the same convex mixture/Jensen proof gives
  integral K*_beta[log(1+K*_beta/Mbar)]^alpha
       <=A*_(beta,alpha)<infinity, beta+alpha<1/2,
  A*=(log3)^alpha sum_i p_i D_i^beta(1+t_i)^alpha.
Prefix disjointness is not needed; the finite occupation mass supplies
the mixture normalization.

WRITTEN all-return truncation: for 0<=beta<1/2, c=1/2-beta, H>=1,
  ||K*_beta-K*_(beta,H)||_1 <= H^(beta-1/2) times
    [A_T+B_T logH
       +beta B{(1+logH/log2)/c+1/(c^2 log2)}].
At beta=0 the final term is zero. This is
O_beta((1+logH)H^(beta-1/2)); the logarithm has not been removed.
It follows by splitting the layer-cake integral at H and using the
two occupation tails. Ternary projection at depth L has error at most
twice this bound with H=L. First-return bounds remain stronger for
their smaller density; do not confuse the two objects.

WRITTEN finite integer sampling: each level's return slopes have sum
<=2^t, and all levels through H have sum <=2^(H+1)-2. The kernel
cumulative-column recurrence checks the latter's integer form. Since
D_i<2*3^a_i, for any beta>=0 the finite coefficient sum is bounded by
  sum_(t_i<=H) lambda_i D_i^beta<=2^(beta+1)(2*3^beta)^H.
Thus the all-return truncated mean on any integer interval of length M
differs from its Haar mean by at most this quantity divided by M.
The logarithmic-moment transfer has the additional [(H+1)log3]^alpha
factor. No infinite separation moment at beta>=1/2 is asserted.
The old explicit logarithmic constants 80 and 82 are first-return
constants and are NOT asserted for this larger occupation density.

Fresh verification passed at 2026-10-13T18:31:07.233846+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Ten modules
were freshly built sequentially. All fifteen new roots use only the
standard axioms; no warnings, admitted proofs, or native evaluation.
The correction, image, and persistence records had 21, 20, and 14
hashes authenticated respectively. The new manifest records 29 hashes.

Independent exact finite checks passed: 4112 fixed-return cylinders,
16 full persistent second excursions, 752 persistent drift offsets,
19305 inverse-Bernoulli cases, 5241 exponential linearizations,
8384 failed-attempt rational comparisons, five explicit cycle-constant
checks, and 1249 near-half moment coefficient comparisons. The exact
comparison at the actual delta=2^-5192 was checked with integers.

The all-return tree through depth 16 had 30750 edges and 2552 nonfused
return prefixes: 744 first returns and 1808 later returns, up to return
index seven. All were independently matched against 32768 directly
iterated even inputs in the full period. Sixteen occupation identities
and 45 finite column bounds passed. The finite occupation mass was
13623/65536, and balanced-fused mass 17685/65536; these are finite
values, not claimed limiting masses. Also passed: 36 ternary projection
checks covering 117936 density values, 16752 direct interval residue
counts, and 72 interval bounds covering 5328 density values. Finite
integer-power checks at beta=1 or 2 verify counting algebra only,
not infinite moments. No floating arithmetic was used in decisions.

NEXT: the sampling weight over all returns is now controlled. The
remaining obstacle is its pairing with the actual future squared
weight differences, at prefix-dependent continuation clocks and
endpoint intervals. Prove complementary integrability or a direct
averaged charge. A separation-only cost per excursion is now excluded
pointwise even at fixed return clock and count. Improving unweighted
coalescence tails or cycle constants again would not settle bounded
energy. The tilted-slope idea remains unproved and unused. Escape and
other cycles remain open; the full Collatz goal stays active.
All jobs are terminal. No agents, installations, credentials, staging,
commits, or other Git writes occurred.

## 2026-10-13: actual-gradient complementary-norm obstruction

The previous occupation-density turn was progress. Its 29 hashes,
the correction record's 21 hashes, and the energy-cap record's 16
hashes matched at this turn's start. This turn also made progress:
it rules out the proposed uniform complementary norm for accumulated
actual gradients, then identifies a candidate replacement below.
The full Collatz goal remains active and unresolved; no user or
external blocker prevents further research.

Added docs/GRADIENT-ORLICZ-OBSTRUCTION.md,
lean/GradientOrliczObstruction.lean,
verify_gradient_orlicz_obstruction.py, and
results/gradient-orlicz-obstruction. Updated README and ATTEMPT.
Earlier hashed sources and records were not rewritten.

For m>=0 define Q=2^(12m+6), M=9Q, and the actual image interval
I=[9Q+8,18Q+8), length M. The fixed return cylinder r=48 mod64
maps source quotients Q<=q<2Q to paired endpoints 9q+8,9q+7.
Q=1 mod9, q_m=16 floor(Q/9)+1 lies in that quotient interval, and
x_m=9q_m+8=16Q+1=2^(12m+10)+1 belongs to the sampled progression.
Its paired endpoint is x_m-1. This is the earlier persistent family
with j=2m+2 and fixed first-return data (tau,a,D)=(6,2,1).

Define the FINITE accumulated returned squared gradient
  G_m(x)=sum_(h=0)^(6m+1)
       [M(f_(12m+12+h)(x)-f_(12m+12+h)(x-1))]^2.
It is defined on all of I and its actual progression; no eventual
orbit convergence or infinite time sum is required. The exact scale
identity is M/2^(12m+12+h)=9/2^(h+6). New kernel versions of the
retained-parent and child-ceiling bounds give throughout this window
  M f_(12m+12+h)(x_m)>=1/2,
  M f_(12m+12+h)(x_m-1)<=27/64.
Therefore the written squared sum is
  G_m(x_m)>=L_m:=25(6m+2)/4096.
The window lies entirely in the second count excursion.

NEW KERNEL roots (eight): Q mod9, actual interval/progression location,
the returned scale identity, returned parent retention, returned child
ceiling, a general cross-product gap lower bound, its squared version,
and an exact large quadratic-exponential integer comparison. The real
division, finite sum, exponential growth, and norm consequences are
WRITTEN, not full Lean formalizations.

WRITTEN obstruction: for any p>1,C>0, the interval average of
exp((G_m/C)^p) is at least exp((L_m/C)^p)/M, which tends to infinity
because log M=(12m+6)log2+log9 grows linearly and (L_m/C)^p grows
superlinearly. The actual progression has Q elements and yields the
same conclusion with Q in the denominator. Under the convention
mean(exp((G/C)^p)-1)<=1, the Luxemburg norm is at least
  L_m/[log(M+1)]^(1/p),
or L_m/[log(Q+1)]^(1/p) on the progression. It grows at least as
m^(1-1/p). At m=16384,p=2,C=1, the kernel integer comparison and
the written log2<1, log9<3 bounds imply an average >exp(100000).
That large example uses the general family proof, NOT an orbit replay
at the huge source size.

For Phi_alpha(u)=u[log(1+u)]^alpha, define the convex conjugate
Psi_alpha(v)=sup_u(uv-Phi_alpha(u)). Taking
u=exp((v/2)^(1/alpha))-1 gives, for v>=2,
  Psi_alpha(v)>=(v/4)exp((v/2)^(1/alpha))
              >=(1/2)exp((v/2)^(1/alpha)).
Thus mean Psi_alpha(G_m/C) is unbounded for every alpha<1 and C>0.
In particular, the available density exponents alpha<1/2 demand an
exponential power >2 whose uniform norm fails. This excludes the
specific method of first accumulating time contributions and then
using ONE uniform complementary norm. It does not exclude clockwise
estimates, support-sensitive estimates, or use of actual correlation.

IMPORTANT scope: the exceptional point contributes only L_m/M to
the ordinary mean lower bound, which tends to zero and is summable
over m. This does NOT show unbounded ordinary means, failure of an
averaged density-gradient pairing, or unbounded actual energy. The
single return column has bounded value 9/64 on the residue 8 mod9.
An ordinary exponential norm (p=1) at sufficiently large scale is
not excluded by this family; no such uniform bound is proved.

Fresh verification passed at 2026-10-13T18:50:44.028881+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Eleven
modules were freshly built sequentially. All eight new roots use only
standard axioms, with no warnings, admitted proofs, or native evaluation.
The occupation and persistence records had 29 and 14 hashes verified.
The new manifest records 29 hashes.

Independent exact replay checked 21 image/family instances through
m=64, 84 direct original-source transport identities, 1866 returned
gradient offsets, all 576 gradients on the smallest interval [584,1160),
and all 64 sampled progression gradients there. The exceptional x=1025
has G_0=39778923825/516006608896. Exact ordinary mean enclosures are
saved; they concern only that finite interval. Five large quadratic
exponential comparisons and two elementary exponential constants also
passed. No floating arithmetic was used in verification decisions.

External reading was limited to primary sources. Tao's 2019/2020
Syracuse-law discussion and the OpenAI ordinary-correlation catalogue
did not supply the stopped weighted-gradient comparison. A more useful
lead is Lucas Valbuena's 8 October paper:
https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/main/paper/quadratic-cylinder-energy.tex
It uses distinct offset quotients to obtain polynomial cylinder energy
for the stationary Syracuse law, then combines it with Tao mixing to
obtain subcritical L^p integrability. Its stationary result is NOT our
return density; no external proof bundle was replayed or adopted here.

NEXT — PROMISING CANDIDATE, NOT YET ADOPTED OR VERIFIED:
Adapt that quotient-counting idea to our finite binary image law.
For ALL r<2^t, let a=wt_t(r), N=2^t U^t(r)-3^a r, and
  rho_t(z)=sum_(r<2^t) 2^-t 3^a 1_(z=U^t(r) mod3^a).
This has Haar integral one and dominates the selected return density
at total clock t. At fixed (t,a,image residue v), N has fixed residue
mod3^a. Distinct r give distinct N: the exact affine equation plus
gcd(3^a,2^t)=1 forces r=r' if N=N' within the full binary period.
Thus q=floor(N/3^a) is injective on such a fibre and q<=Y=N/3^a.
If its cardinality is m_f, the elementary distinct-quotient count gives
  m_f^2<=2 sum_fibre(1+Y).
Summing and using Cauchy over a=0..t should give
  ||rho_t||_2^2 <=2(t+1) sum_(r<2^t) 3^a4^-t(1+N/3^a)
                 =2(t+1)(1+t/4)=(t+1)(t+4)/2.
The exact inputs are sum3^a=4^t (already kernel) and
4 sumN=t4^t. The latter follows from the new numerator child sum
4N+2^t, but currently needs its own all-depth kernel proof if used.
No Tao mixing or external stationary theorem is needed for this
finite-binary argument. Check the fibre injection carefully before
adopting it, especially t=0,a=0.

If that quadratic bound holds, each selected return layer kappa_t is
pointwise <=rho_t and ||kappa_t||_2<=t+2. Hence the all-return
truncation has
  ||K*_(0,H)||_2<=H(H+5)/2<=3H^2 for H>=1.
Combine it with the VERIFIED WRITTEN L1 clock-truncation error
O((1+log H)H^-1/2). Dyadic increments at H=2^j have L1 size
O(j2^-j/2) and L2 size O(2^(2j)). Interpolation gives Lp increment
exponent [-(2-p)/2+4(p-1)]/p = (9p/2-5)/p.
This is summable in j for 1<p<10/9. Thus a prospective result is
K*_0 in Lp for every 1<=p<10/9, substantially stronger than the
currently adopted logarithmic moments. This has NOT yet been promoted
to a proved project result or checked by a verifier.

Possible extensions once the unweighted claim is verified:
- Pointwise Holder over columns gives
  K*_beta <=(K*_gamma)^(beta/gamma)(K*_0)^(1-beta/gamma).
  With gamma<1/2, K*_gamma in L1 and K*_0 in Lp0, this would give
  K*_beta in Lp for 1<=p<10/(9+2beta), 0<=beta<1/2.
- K*_(beta,H) is periodic mod3^H, so any interval mean of its pth
  power is <=(1+3^H/M) times its Haar pth moment. This may transfer
  uniform power bounds when 3^H<=M, using actual finite intervals.
- A first-return-only variant may improve the L2 growth to H^(3/2)
  using stopped slope/correction budgets and then allow p<8/7; this
  is more tentative and is not needed for the all-return result.

The weighted-gradient comparison remains the actual objective of this
route. Even a new Lp density theorem would still require control of
the complementary power moment of the accumulated gradients, or an
estimate retaining their correlation. Do not treat density integrability
as bounded actual energy or escape exclusion. All processes are
terminal. No agents, installs, credentials, staging, commits, or other
Git writes occurred.

## 2026-10-13: quadratic binary image energy and all-return Lp moments

The candidate in the preceding entry is now ADOPTED as a WRITTEN
analytic theorem with fresh kernel arithmetic and independent exact
finite verification. This supersedes the preceding candidate status.
Added docs/BINARY-IMAGE-ENERGY.md, lean/BinaryImageEnergy.lean,
verify_binary_image_energy.py, and results/binary-image-energy/.
README and ATTEMPT include the result and reproduction command.

For r<2^t put a=wt_t(r), x=U^t(r), and N=2^t*x-3^a*r>=0.
Define the full ternary Haar image density
  rho_t(z)=sum_(r<2^t) 2^-t*3^a*1_(z=x mod3^a).
It has mass one. At fixed t and a, equal N forces equal r: subtract
the affine equations and use coprimality of 2^t and 3^a. At fixed
image residue v, N=2^t*v mod3^a, so floor(N/3^a) is injective
on that fibre. This includes t=0 and a=0; no exceptional case is
left unproved. If the fibre has m sources, sorting its quotients
gives q_j>=j for j=0,...,m-1 and
  3^a*m^2 <= 2 sum_fibre(3^a+N).
The injection, residue, and ranked cost lemmas are kernel checked;
the sorting/existence of a ranked finite enumeration is written.

The new all-depth kernel identity is
  4 sum_(r<2^t) N_t(r) = t*4^t.
Its induction sums the previous numerator children 4N+2^t. Combining
it with the existing cubic mass sum3^a=4^t gives
  4 sum(3^a+N)=(t+4)*4^t.
Group rho_t by count a, apply the fibre square bound, then Cauchy
over the t+1 possible counts. The WRITTEN Haar consequence is
  ||rho_t||_2^2 <= (t+1)(t+4)/2,
  ||rho_t||_2 <= t+2.
This is a bound at every finite depth, not an asymptotic extrapolation
from the enumerated periods.

At total clock t, the selected even nonfused return layer kappa_t
is pointwise <=rho_t. Its first endpoint is consistently U^t(r),
not reordered by size, so the domination matches the occupation
density definition exactly. Nested returns at different clocks are
allowed; each r at a fixed clock appears at most once. Minkowski
and the new finite sum roots give
  ||K*_(0,H)||_2 <= H(H+5)/2 <=3H^2 for H>=1.
Use the prior WRITTEN occupation tail
  ||K*_0-K*_(0,H)||_1 <=(A_T+B_T log H)/sqrt(H).
For Delta_j=K*_(0,2^(j+1))-K*_(0,2^j),
  ||Delta_j||_1 <=(A_T+B_T*j*log2)*2^(-j/2),
  ||Delta_j||_2 <=12*2^(2j).
For theta=(2-p)/p, eta=2(p-1)/p, interpolation yields
  ||Delta_j||_p <=12^eta (A_T+B_T*j*log2)^theta
                    *2^[-j(5/p-9/2)].
This is summable for 1<p<10/9. Positive partial sums, Minkowski,
and monotone convergence prove K*_0 in Lp in that range. No endpoint
claim is made. An explicit norm bound recorded in the note is
  C_p=3+12^eta*(A_T+B_T*log2)^theta
                  /[1-2^(-(5/p-9/2))]^2.

For 0<beta<gamma<1/2, pointwise column Holder gives
  K*_beta <=(K*_gamma)^(beta/gamma)*(K*_0)^(1-beta/gamma).
The prior separation occupation budget makes K*_gamma integrable.
Combining this with any base p0<10/9 and taking gamma towards 1/2
proves the WRITTEN result
  K*_beta in Lp for 0<=beta<1/2, 1<=p<10/(9+2beta).
Consequently every finite logarithmic moment order alpha is allowed
for each fixed beta<1/2. The earlier beta+alpha<1/2 region remains
valid but is no longer the best membership statement. Its earlier
explicit bounds and cutoff errors remain in their original scope.

The truncated density K*_(beta,H) is periodic modulo 3^H. Every
residue occurs at most M/3^H+1 times in an integer interval I of
length M. Therefore
  mean_I K*_(beta,H)^p <=(1+3^H/M)||K*_beta||_p^p.
This is uniform in interval location when 3^H<=M, but it is NOT an
infinite-cutoff integer trace theorem. Haar sets also gain a power
absolute-continuity modulus from ordinary Holder.

Fresh verification passed 2026-10-13T19:07:39.164678+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Ten
modules were freshly built sequentially; eleven new roots have only
standard axioms, without warnings, sorry, or native evaluation.
The occupation and image records had 29 and 20 hashes authenticated.
The new record contains 26 hashes, all reauthenticated after the run.

Exact replay covered 131071 sources over all binary periods t=0..16,
41109 injective fibres and rank bounds, 17 complete image energies,
and 9841 direct ternary density values through depth eight. Independent
direct adjacent trajectories numbered 65535 through depth sixteen,
including 2552 nonfused return prefixes; all 16 selected-layer
dominations and 16 cumulative energy bounds passed. Further checks:
66339 exact column Holder inequalities, 180 finite periodic interval
power bounds, 4950 interpolation exponent identities, and twelve
weighted exponent examples. All decisions used exact arithmetic.
The finite interval tests use integer beta=0,1,2 and p=2,3 only
to check finite counting; no infinite moment is claimed there.

At t=16 the full image squared norm is
  15611322797/2147483648,
against the general upper bound 170; its largest fibre has 48 sources.
The all-return truncation at H=16 has mass 13623/65536 and squared
norm 3820172355/4294967296. These examples are not asymptotic claims.

Provenance: the distinct-quotient counting idea is attributed to
Valbuena's primary paper linked in the preceding entry and the new
note. No external theorem, stationary Syracuse result, or Tao mixing
result is imported. The proof is the binary-period adaptation above
plus the project's earlier WRITTEN return occupation estimates.

NEXT: return to the actual weighted-gradient pairing with the stronger
density class available. In the unweighted case a complementary Lq
bound would require q>10; for beta it would require q>10/(1-2beta).
The known exceptional point makes an exponential-power norm fail but
does NOT make any fixed polynomial moment fail: its single-point
contribution is a polynomial in m divided by an exponential in m.
One must still handle prefix-dependent image scales and clocks, and
retain correlations as needed. Finite power-moment experiments should
use the actual returned progressions/intervals and exact weights,
without replacing full-period laws by uncontrolled integer sampling.
The first-return-only p<8/7 refinement mentioned in the prior entry
remains a candidate, not a verified theorem and not needed here.

The actual energy bound is still O(sqrt(s)), with no bounded subsequence
proved. Escape and additional cycles remain open. The user's full
Collatz goal remains active. All processes are terminal. No agents,
installs, credentials, staging, commits, or other Git writes occurred.

## 2026-10-13: complete temporal budgets and a PLD-free escape criterion

The previous goal turn was verified progress (binary-image Lp theorem).
This turn made further progress on the actual-gradient question, without
proving the universal condition or full Collatz. Added:
  docs/ANNULUS-TIME-BUDGETS.md
  lean/AnnulusTimeBudgets.lean
  lean/BinaryConePredecessors.lean
  verify_annulus_time_budgets.py
  results/annulus-time-budgets/
README and ATTEMPT contain the result and reproduction command.

NEW WRITTEN SUFFICIENT CONDITION Q:
For every fixed source level k,
  (1/S) sum_(s<S) N^rev_(s,k) -> 0 as S -> infinity.
There is NO uniformity requirement across k. This is weaker than the
previous uniform complementary power norm or a uniform all-time budget.
It is NOT proved for all k. The proof of its implication is:
- On each fixed cell, parent and odd-child weights A_s,B_s decrease
  to limits, and the historical reversal flag is either always zero
  or eventually one. Thus the finite annulus reversed-negative average
  has a limit. Q makes that limit zero.
- The ordered negative averages also tend to zero, using the existing
  sum_(s,k) N^ord_(s,k)<=14. Nonnegativity of the finitely many cells
  yields A_inf*(A_inf-B_inf)_+=0 on every cell. Hence B_inf>=A_inf,
  including when A_inf=0.
- With exact even-child copying, h_k(x)=2^k f_inf(floor(2^k x))
  is nondecreasing in k. It starts at h_0=0 and its limit is <=1/x.
  Sum of squares of nonnegative increments is <= square of their sum,
  so sum_k integral(h_(k+1)-h_k)^2 <=1/2. This is limiting energy,
  NOT an assertion of a bounded subsequence of finite-offset E_s.

The criterion now has a more direct escape implication WITHOUT PLD,
real-scaling measure rigidity, or an external mixing theorem. Reuse
the old six-step inverse child from UniformInverseBranching, choosing
the false branch, and define v_0=1, v_(j+1)=child(v_j,false).
The new kernel induction proves:
  v_j>0, v_j%3!=0, U^(6j)(v_j)=1, wt_(6j)(v_j)=j,
  3 v_(j+1)=64 v_j-d_j with 4<=d_j<=32,
  29*64^j+32*3^j <=61*3^j*v_j <=61*64^j.
The child table for residue r=1,2,4,5,7,8 mod9 has offsets
16,32,80,104,148,160 after 192*floor(v/9), and errors
16,32,16,8,4,32 respectively. The construction works at every depth.

WRITTEN: r_j=3^j v_j/64^j decreases to c in [29/61,1], with
  0<=r_j-c<=(32/61)*(3/64)^j.
Therefore log2(v_j)=j*(6-log2(3))+log2(c)+o(1). Irrational rotation
(log2(3) irrational by prime factorization) and a shrinking error
make the binary significands dense, with arbitrarily late visits to
every open subinterval of [1,2]. Every binary cone
  C(n)={2^ell*n+r : ell>=0, 0<=r<2^ell}
therefore contains arbitrarily large known predecessors v_j of one.
This is leading-digit density, NOT positive natural density.

Under Q, positivity of f_inf(n) propagates to both 2n and 2n+1.
The new kernel binary_cone_closed lemma propagates such closure to
every member of C(n). A spine member in that cone has f_inf=0,
so f_inf(n)>0 is impossible. Thus Q implies W_inf=0 everywhere.
Only the prior WRITTEN packing/weight characterization is then needed
to exclude escape. Other cycles are NOT detected by W_inf and remain
open. Do not conflate this conditional reduction with proving Q.

Quantitative alternatives are also recorded. Define possibly infinite
  T_k=sum_s e_(s,k), R_k=sum_s N^rev_(s,k), L_k=sum_s L_(s,k).
Always L_k<=5/2, by telescoping parent and shifted-parent losses.
For J(S)=ceil(121S/50), K>=J(S), S>=1, the prior geometric tail
and N^rev_(s,k)<=sqrt(e_(s,k)/2) give the WRITTEN inequalities
  sum_(s<S) E_s <=sum_(k<K) T_k+73/20,
  sum_(s<S) E_s <=S/2+2 sum_(k<K) R_k+54.
Consequently a finite lower Cesaro source-level average a of T_k
gives an upper bound 121*a/50 for the lower Cesaro offset energy;
the corresponding average b of R_k gives 1/2+121*b/25. The weaker
charge R_k<=C L_k after summing time would give 1/2+121*C/10.
These hypotheses also imply Q, hence their escape implications now
avoid PLD. None is proved over unbounded source levels.

Exact all-time census: every sampled endpoint is directly checked to
enter {1,2}. Two further cycle steps settle the historical reversal
flag. Both weights multiply by 3/4 every two steps; the squared gap
and reversed negative product multiply by 9/16. The remaining tail
is exactly (16/7)*(cost_phase_0+cost_phase_1). Six new kernel roots
check known-cycle continuation, periodic count comparison, weight
data, and the finite geometric identity. Infinite sums remain written.

For all 32767 parent pairs n,3n+2 with 1<=n<32768 (levels 0..14),
the exact census includes EVERY future offset and verifies
  T_k<4, R_k<5/4, R_k<=L_k.
It also proves R_13>1. Selected display values, backed by rational
enclosures: T_14 about 3.146954, R_14 about 0.963368,
L_14 about 1.729177, and R_13 about 1.010606. The latest tail start
at level 14 is parent clock 214. No universal k bound follows.

The actual return cylinder r=48 mod64 was checked separately at
Q=2^L, M=9Q, L=0,2,4,6,8,10. It uses source [64Q,128Q), image
[M+8,2M+8), and progression x=9q+8, Q<=q<2Q. Its full future field
  G_L(x)=sum_(s>=0)[M*(f_(L+s)(x)-f_(L+s)(x-1))]^2
contributes (1/64)*mean_progression G_L to T_(L+5). This exact
original-source transport was checked. Certified moment enclosures
for p=1,2,4,8,12 are stored on both the progression and full interval.
The pairing with 9*1_(x=8 mod9) is retained exactly. At L=10 the
display means are interval 8.454073/progression 8.683249, and display
L12 norms are 60.893131/48.677974. This neither proves nor disproves
a uniform high power norm as L grows.

Fresh verification passed 2026-10-13T19:42:30.582547+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Seven
modules were built sequentially, and all twelve new roots use only
standard axioms, without warnings, sorry, or native evaluation.
Prior records reauthenticated: persistence 14 hashes, energy caps 16,
escape refinements 16, binary image 26, uniform inverse branching 8.
The final new manifest has 24 hashes, all reauthenticated.

Finite counts: 45052 pairs with certified cycle entry (32767 source
pairs plus 12285 returned-interval pairs), 2906007 exact pre-tail cost
terms, 180208 terminal-phase ratio checks, three complete rational
cross-checks, 45 annulus bounds, 1365 original-source transports, and
60 exact progression/interval pairings. Rounded aggregation used
outward enclosures with denominator 2^96; no floating decisions.
The inverse spine checked 1226 normalized growth bounds and 1225 direct
six-step links; 68 full trajectories were checked separately. By index
1225 it supplies exact cone witnesses for every root 1..1023. The last
new prefix 1023 uses binary shift 5398. Universal cone density remains
the WRITTEN irrational-rotation proof, not finite extrapolation.

Exploratory f64 scouts in /tmp/collatz-gradient-power-scout.rs and
/tmp/collatz-actual-energy-scout.rs ran to level 21 and are terminal.
They suggested testing correlated temporal means instead of assuming
uniform high moments. Their larger-range displays were not adopted as
certified results. A brief primary-source literature search supplied
no external theorem used here. No packages were installed.

NEXT: use the weaker local temporal condition Q as a direct target.
The required statement is now zero limiting reversed negative drift
on each fixed source annulus, or any proved sublinear temporal bound
there. Uniform high moments across annuli are unnecessary for this
criterion. Correlated mean estimates using the Lp return densities
remain possible, and the time-summed whole-annulus charge R_k<=C L_k
is still an alternative, supported only on the finite range above.
The spine/cone lemma applies to any set closed under both binary
children and disjoint from the basin of one; proving such closure
for the full nonconvergence set would also exclude other cycles, but
that closure is NOT proved. Preserve the distinction between escape
and all counterexamples.

Collatz remains unresolved and the full user goal remains active.
All jobs are terminal. No agents, installs, credentials, staging,
commits, or other Git writes occurred in this turn.

## 2026-10-13: cumulative affine return budgets and the 6/5 density range

The previous goal turn was progress. The full conjecture remains
unresolved and the active goal is unchanged. The new substantive result
is WRITTEN, with eight kernel arithmetic roots and exact finite support:

  K*_beta in Lp(mu_3) for 0<=beta<1/2, 1<=p<6/(5+2beta).

For beta=0 this improves p<10/9 to p<6/5. It does not prove the actual
gradient pairing, the temporal criterion Q, escape exclusion, or absence
of other cycles. The grade-sensitive weight considered at the beginning
of this turn was already exactly V_t in GRADE-WEIGHT-MOMENTS.md; no new
result was claimed for that duplicate construction.

Files:
  docs/RETURN-AFFINE-BUDGET.md
  lean/ReturnAffineBudget.lean
  verify_return_affine_budget.py
  results/return-affine-budget/verification.json
  results/return-affine-budget/replay.json and eleven build logs.

Let C_t=lambda_t+B_t=(3^a_t+N_t)/2^t. This is the formal affine image
of one under the sampled parity prefix, NOT generally the actual orbit
of the integer one. New KERNEL identities prove augmented-numerator
recurrence and lifting, exact composition
  C_(t+h)=lambda_continuation*C_t+B_continuation,
the parity-count generating polynomial for every natural argument,
finite drift telescoping with denominators cleared, and the sorted
fibre rank inequality 3^a*(j+1)<=3^a+N_j.

WRITTEN fixed-time moment: for 0<eta<1,
  r_eta=(2^(-eta)+(3/2)^eta)/2<1,
  sup_t E C_t^eta <= A_eta=1+2^(-eta-1)/(1-r_eta).
At a count return the existing fresh-prefix estimates give
  E lambda_tau^eta<=r_eta,
  E B_tau^eta<=m_eta=1+7eta/(1-2eta), for eta<1/2.
Killing at balanced fusion, composing C, and telescoping gives
  E sum_(j<N) C_(S_j)^eta
    <=M_eta=(1+m_eta*C_*)/(1-r_eta), eta<1/2,
  C_*=540*2^5180.
At eta=1/4 the bound is <=40+180*C_*. The sum includes j=0;
the occupation measure uses 1<=j<N and so is also bounded. No
independence between the continuation slope and correction is assumed.

WRITTEN fractional fibre estimate, alpha=p-1>0:
  ||kappa_(t,a)||_p^p <= p*2^(-t)*sum_selected C_t^alpha.
Sort the injective numerator quotients, use
  m^p<=p*sum_(j=1)^m j^(p-1),
then integrate each ternary fibre. Combining all t,a without paying
for their overlap would be invalid; the proof does pay that cost.

The full-period count is Binomial(t,1/2). Define typical counts by
  |a-t/2|<=2*sqrt(t*log(t+2)).
The elementary exponential-moment proof gives atypical mass
<=2*(t+2)^(-8). Holder against the fixed-clock half moment makes
the selected atypical density satisfy
  ||psi_t||_p^p << (t+2)^(17alpha-8),
so these norms are summable for p<6/5.
There are O(H^(3/2)*sqrt(log H)) typical (t,a) components in H<=t<2H.
Using the all-return C^eta budget and the prior occupation-clock tail
O((1+log H)/sqrt H), their combined density Delta_H satisfies
  ||Delta_H||_p^p << H^[3alpha/2-1/2+alpha/(2eta)]
                     *log(H+1)^[alpha/2+1-alpha/eta].
Choosing alpha/(1-3alpha)<eta<1/2 is possible exactly for alpha<1/5.
Dyadic Minkowski and monotone convergence give p<6/5. Column Holder
with the prior separation moments then gives p<6/(5+2beta).
Neither the endpoint nor optimality is claimed.

For beta=0 a complementary power strictly above six could suffice,
instead of strictly above ten. The actual accumulated gradient norm
is still unproved, and the Haar estimate is not an infinite-cutoff
trace bound on a fixed ordinary integer interval. The finite transfer
factor 1+3^H/M remains. This is the same substantive arithmetic gap.

Verification passed 2026-10-13T20:12:43.907413+00:00 on pinned
Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Eleven sequential fresh builds took 6.282 seconds; all eight new roots
have only standard axioms and no warnings, sorry, or native evaluation.
The manifest authenticates 28 files. Prior records reauthenticated:
binary image energy 26 hashes, return correction 21, occupation 29.

Exact finite replay checks 36864 compositions, 12288 lifts,
131071 full-period rows through clock sixteen, 102 generating-polynomial
identities, 17 fourth moments, 41109 full and 2232 selected image fibres,
459 full and 174 selected fractional component bounds, 65535 adjacent
return tests, and 2552 nonfused even return prefixes. A full source
period through clock fourteen checks 14109 cumulative return
compositions and eight finite killed-drift inequalities. Direct ternary
moments use 81162 power evaluations, plus 2480 exact dyadic/atypical
exponent checks and twelve weighted exponent checks. Fractional powers
are enclosed with integer roots at denominator 2^48. No floating
comparison decides a claim. Finite p=3/2 checks are explicitly NOT an
infinite integrability result at that exponent.

An editorial correction in ANNULUS-TIME-BUDGETS.md now states correctly
that source-level average budgets are weaker than its uniform charge
(3), but stronger than its qualitative condition Q. The complete
annulus verifier was rerun and passed at
2026-10-13T20:15:34.293783+00:00; its 24 hashes were reauthenticated.
The finite all-future cost results are unchanged. Both final manifests
were independently rehashed after these checks.

### Next candidate: a bounded potential at active gap steps (NOT adopted)

A potentially stronger stopping estimate was derived after the verified
6/5 milestone. It has not yet been written as a reviewed theorem,
formalized, or added to any verification manifest. Check it next rather
than rediscovering it. It may extend returned correction moments to
all eta<1, but no such extension is claimed in the authoritative note.

At absolute count gap d>=1, let W be the wait INCLUDING the next active
step. COUNT-RETURN-CLOCK gives E[W|prefix]<=v(d)+2 with
v(d)=v_2(3^d-1)<=d+1. The next active sign is fair, although W and
the coefficient data can be correlated. The holding time is NOT bounded
deterministically; only this uniform conditional expectation is needed.

For the affine coefficients lambda_W,b_W of either endpoint during
that block, bounded stopping followed by Fatou should give
  E lambda_W^eta <= r_eta,  0<eta<1, W>=1,
  E b_W <= E W/4,
  E b_W^eta <= ((v(d)+2)/4)^eta <= d+3.
Choose r_eta<q<1 and define the bounded half-line Green potential
  h(d)=2 sum_(j>=1) min(d,j)*q^(j-1)*(j+3).
Then h(0)=0, h>=0, and
  [h(d-1)+h(d+1)]/2 = h(d)-q^(d-1)*(d+3).
It is bounded by h(infinity)=(8-4q)/(1-q)^3, with
  h(1)=(8-6q)/(1-q)^2.
The correct closed form is
  h(d)=[8-4q-2*q^d*((d+4)-(d+2)*q)]/(1-q)^3.
A terminal exact rational calculation checked the finite-sum curvature
at d=1,2,7,31 with q=9/10; that calculation alone is not a global proof.

If a current cumulative coefficient is B>=0, put
  F(B,d)=q^d*B^eta+h(d).
Across the active block, B'=lambda_W*B+b_W and d'=d+-1. Thus
  E[q^d'*(B')^eta]
    <=q^(d-1)*(r_eta*B^eta+d+3)
    <=q^d*B^eta+q^(d-1)*(d+3).
The h term cancels the last cost exactly, suggesting F is a
nonnegative supermartingale at active epochs. Stop at gap zero or K
and use nonnegativity at K, then let K increase. The known a.s. finite
return would give E B_return^eta <= F(B_start,d_start).
For a fresh count-return cycle, even D returns in one step; odd D
departs to gap one after one step, with E b_1^eta=2^(-eta-1).
The prospective uniform conclusion is
  E b_tau^eta <= q*2^(-eta-1)+h(1) <= 1+h(1), eta<1.

If this audit succeeds, reuse E lambda_tau^eta<=r_eta to obtain
returned separation drift and all-return C and D moment budgets for
every eta<1, retaining the already proved C_* as the cycle-count
constant. In the present density proof, replacing eta<1/2 by eta<1
would improve the unweighted range to p<5/4 and the separation-weighted
range to beta<1, p<5/(4+beta). Atypical estimate (13) still works for
alpha<1/4. These are prospective consequences, NOT current results.
They would still leave ordinary-integer sampling and actual gradients
uncontrolled, so even a successful potential does not settle Collatz.

All jobs are terminal. A primary-source literature check added no new
external theorem. No agents, installations, credentials, staging,
commits, or other Git writes were used by the assistant. The user
committed the preceding milestone while work continued; preserve the
index and their concurrent changes.

## 2026-10-13: local two-coordinate-obstruction source review

The user explicitly pointed out their local clone and asked whether its
code could help solve Collatz. Reviewed the clean clone at
  /Users/jean/Personal/collatz-two-coordinate-obstruction
  a7275d5a73814d3d9a400c6fe6577de9542b03a3 (2026-10-08).
Use this source rather than redownloading the same manuscripts. The clone
was read only. No new external theorem was replayed or imported into the
local Lean dependency graph. Collatz remains unresolved; the goal is active.

Added:
  docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md
  verify_two_coordinate_review.py
  results/two-coordinate-review/verification.json
README and ATTEMPT link the review and distinguish its external inputs.

The review reads all four paper summaries, the envelope proof, the relevant
energy/occupation/Fourier sections, theorem maps, and selected Lean endpoint
proofs. Independent published-inventory checks authenticate 7,493 distinct
files in eight packages plus four paper/source/map sets. The module manifests
check 2,457 source entries; broader inventories contain 2,522 Lean files,
including audit/provenance sources. These are integrity checks, NOT fresh
Lean compilation or authentication of external compiled libraries. Seven
retained upstream execution records report PASS and are hash authenticated.
Density bundles use Lean 4.30.0-rc2; Fourier uses 4.35.0-rc3. Do not confuse
these records with our earlier completed 389-module PLD replay.

NEW WRITTEN EXTERNAL DEDUCTION: denote our full binary image density by b_t
to distinguish it from their Syracuse cylinder rho^S_k. Exact parity-word
enumeration gives b_0=1 and b_(t+1)=L b_t, where
  Lf(z)=f(2z)/2+(3/2)1_(z=2 mod3)f((2z-1)/3).
The new external envelope satisfies LE<=E POINTWISE, E>=c>0 on units,
E(n)=g(n)=delta G_n n D_n at every positive integer, and E in Lp for p<2.
Here delta=log(4/3)/2, G_n is the periodic Green factor, D_n the actual
weighted first-hit density. Write h=(3/2)1_(z=2 mod3). Then
  b_t=2^-t+sum_(j<t)2^(-(t-1-j)) L^j h
     <=2^-t+(3/c)(1-2^-t)E.
This proves externally dependent uniform full-image Lp bounds for every
1<=p<2 and b_t(n)<=2^-t+(3/c)g(n) at fixed positive integers. It improves
the previous time-growing bound for the full law, not the all-return law.
The integer majorant g is unbounded in every unit residue class.

A common-noise coupling with a stationary binary affine chain gives weak
convergence of b_t to the stationary law: the difference acquires a factor
3^a with a~Binomial(t,1/2). Uniform L2 bounds would then bound all stationary
cylinder L2 norms and contradict the external non-L2 theorem. This is a
written external consequence, not a local kernel theorem or a claim about
the optimal exponent of our selected return density.

For dyadic all-return block Delta_H, uniform per-clock Lq gives ||Delta_H||q
<=C_q H, while the existing L1 clock tail is O(H^-1/2 log H).
Interpolation yields p<3q/(2q+1); taking q<2 recovers p<6/5 only.
Our prior independent RETURN-AFFINE-BUDGET proof is unchanged. No stronger
all-return exponent, actual-gradient estimate, or infinite-cutoff integer
sampling bound follows from this review.

MOST USEFUL TARGETS IN THE CLONE:
- GammaFreeFirstHitCoefficient.lean discharges its reciprocal-density floor
  in the public endpoint; exact first-hit coefficients satisfy a_k(N)<=L N D_N
  at positive odd depths, including periodic targets. Its finite fan selects
  a unit nonperiodic predecessor with exponent <=6 and uses disjoint basins.
- MaskedEnergyPeriodicityEquivalence.lean proves E_K/(K+1)->0 iff every
  positive orbit is eventually periodic. E_K is the squared normalized
  Syracuse cylinder density at odd N<3^K with no return in <=K odd steps.
  This is NOT our dyadic E_s. The decomposition controls the no-small-ancestor
  portion by L epsilon(M)(2+3K+(64/81)^K(1+2K)), epsilon(M)->0. The remaining
  small-ancestor portion is on actual forward orbits of bounded seeds and
  remains open. Even a successful estimate permits additional cycles.
- RawOccupationDivergentExcess.lean proves that a divergent odd unit root
  forces liminf sum_(odd N<=R)D_N/log R >=1/log(4/3)
  +D_u/(P_infinity(u)log(3/2)), with a strictly positive additional term.
  The matching upper bound is open. ActualInverseHeightClock.lean proves an
  a.s. inverse-path height rate at fixed nonperiodic unit roots, without the
  expectation/uniform-integrability estimate needed for that upper bound.
- The Fourier theorem selects exact TOTAL-EXPONENT slices, uniformly in
  affine seed and total-exponent phase. It does not select arbitrary paired
  return histories. Polynomial slice mass does not repair this distinction:
  conditioning a uniform cyclic law on its first third of residues gives
  probability 1/3 and a primitive Fourier coefficient with modulus >=1/2.

Exact local finite checks passed: 2,047 direct binary residue rows, 2,047
independently generated affine words, 88,572 full ternary transfer values
through depth ten, 2,816 actual positive-target inverse-tree comparisons,
and four rational interpolation exponent tests. These certify finite
identities only. The written all-depth operator argument is in the review.

CURRENT UNADOPTED CANDIDATE: before the clone review, added
lean/ActiveGapPotential.lean. Its nine standalone kernel arithmetic roots
passed a development build using the existing temporary dependency objects:
min/Green curvature, nonnegative Green cap, two geometric polynomial
identities and caps, and exact fractional-slope constants. This has no final
verification manifest or completed analytic note yet. The prospective
eta<1 return moment and p<5/4 all-return range in the preceding entry are
still NOT adopted. Resume that audit without mistaking the development
module for a complete verified milestone.

No agents, installations, credentials, staging, commits, or other Git
writes were used. Preserve the user's index and existing changes. The next
research step can use the external majorant as an explicitly stated input,
or continue the independent active-gap potential; neither route has closed
the actual-gradient/integer-sampling gap.

## 2026-10-13: active-gap potential and the 5/4 density range

The previous local-clone review turn was progress. This turn completed
the formerly unadopted active-gap potential. The new infinite results are
WRITTEN, with nine kernel arithmetic roots and independent exact finite
checks. The Collatz objective remains active and unresolved.

Files:
  docs/ACTIVE-GAP-POTENTIAL.md
  lean/ActiveGapPotential.lean
  verify_active_gap_potential.py
  results/active-gap-potential/verification.json
  results/active-gap-potential/replay.json and twelve build logs.
README and ATTEMPT link the new result. The prior 6/5 note remains intact
as a verified earlier result. The local-clone review now links this later,
independent improvement; its own new stationary comparison is still an
external deduction and is not used in the active-gap proof.

At a nonzero absolute count gap d, the physical wait W INCLUDING the next
active step has conditional mean <=v_2(3^d-1)+2. Bounded physical stopping
and Fatou give, for either endpoint and every 0<eta<1,
  E lambda_W^eta <=r_eta=(2^-eta+(3/2)^eta)/2<1,
  E b_W <= E W/4,
  E b_W^eta <=d+3.
The last bound needs only v(d)<2d and concavity; no deterministic wait
bound is used. The two endpoint parities, wait, and active sign can be
correlated. Each marginal next parity is fair, and the next active sign
is conditionally fair under the coherent binary residue law.

Choose r_eta<q<1. The bounded half-line Green potential is
  h_q(d)=2 sum_(j>=1)min(d,j)q^(j-1)(j+3),
  h_q(0)=0, h_q(1)=(8-6q)/(1-q)^2,
  0<=h_q(d)<=(8-4q)/(1-q)^3,
  [h_q(d-1)+h_q(d+1)]/2=h_q(d)-q^(d-1)(d+3).
For current cumulative correction B, define F(B,d)=q^d B^eta+h_q(d).
Across an active block B'=lambda_W B+b_W and d'=d+-1. Using
q^d'<=q^(d-1) gives
  E[q^d' B'^eta]<=q^d B^eta+q^(d-1)(d+3).
The h curvature cancels this cost exactly. Thus F is a nonnegative
supermartingale at ACTIVE epochs. Finite active-step cutoffs followed
by Fatou are sufficient: the fair gap walk hits zero a.s. from every
finite gap, and every wait is finite a.s. by its finite expectation.
No optional-stopping equality or integrability of the full physical
return time is assumed.

For a fresh count-return cycle, even separation returns in one step.
Odd separation first departs to gap one. Both cases give the uniform
conditional bound
  E b_tau^eta<=b_eta:=1+h_q(1), all 0<eta<1.
This replaces eta<1/2. For eta=1/2,3/4,7/8 take q=63/64,127/128,255/256
and obtain b_eta=8577,33537,132609 respectively. These are coarse constants;
retain the older quarter-power constants when using the old EN estimate.

Use C_t=lambda_t+B_t, the FORMAL image of one under the sampled parity
word, and retain C_*=540*2^5180 as the bound on E N. Killing at balanced
fusion and finite drift telescoping prove
  E sum_(j<N) C_(S_j)^eta <=(1+b_eta C_*)/(1-r_eta),
  E sum_(j<N) D_j^eta <=(1+2b_eta C_*)/(1-r_eta), 0<eta<1.
These sums include j=0; the occupation measure uses 1<=j<N. Restricting
to even initial sources only decreases nonnegative integrals.

For eta>=1/2, concavity of 1-r_eta and the exact half-moment cap imply
1-r_eta>=(1-eta)/16. Choose q=1-(1-eta)/32. Then
  b_eta<=8193/(1-eta)^2,
  both occupation moment budgets <=B/(1-eta)^3,
  B=16(1+16386 C_*).
Choosing eta=1-1/log_2 u for u>=4 gives
  nu(C>u),nu(D>u)<=2B(log_2 u)^3/u,
  Pr(b_tau>u)<=16386(log_2 u)^2/u.
No endpoint first moment is asserted.

The previous fractional-fibre and binomial-concentration proof now takes
alpha/(1-3alpha)<eta<1, alpha=p-1, which is possible iff alpha<1/4.
The atypical exponent (17alpha-8)/p is still <-1. Dyadic Minkowski yields
  K*_0 in Lp for 1<=p<5/4.
Column Holder with D^gamma moments for gamma<1 gives the stronger range
  K*_beta in Lp for 0<=beta<1, 1<=p<5/(4+beta).
The method's limiting dyadic exponent is 2alpha-1/2. Its range is not
claimed optimal; stronger overlap or joint clock/coefficient control would
be needed to improve this component-counting argument further.

Holder against the existing O(H^-1/2 log H) clock tail and the near-one
moment constants also gives the written truncation rate
  ||K*_beta-K*_(beta,H)||1
    =O_beta(H^(-(1-beta)/2)(1+log H)^(1+2beta)), beta<1.
The unweighted complementary gradient exponent can now be any q>5.
Actual accumulated-gradient power bounds and infinite-cutoff integer trace
sampling are still unproved. The finite transfer still has its
1+3^H/M factor. The temporal criterion Q and exclusion of other cycles
remain open. No external stationary result was needed for these bounds.

Final verification passed 2026-10-13T21:00:53.975945+00:00 on pinned
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Twelve sequential fresh builds took 4.729 seconds. All nine new roots
use standard axioms only; no warnings, admitted proof or native evaluation
occurred. The manifest authenticates 31 files. The affine-budget,
occupation, and count-clock prior records had 28,29,11 hashes checked.

Exact finite replay checked 1,584 integer Green curvatures, 375 geometric
identity pairs, 1,152 exact series remainders, 384 rational curvatures/caps,
three fractional slope/budget constants, and 31 near-one chord comparisons.
It checked 270,816 actual active-block paths at gaps 1,2,3,4,8,16,31,32 and
varied affine offsets, retaining unfinished paths through clock caps
4,8,12; 404 bounded-stop slope/correction identity pairs; 1,488 active-time
sign balances; 3,348 partial terminal potential bounds with initial
correction 0,1,16; and 1,116 partial block moment comparisons.
Fresh-return tests covered 34,816 paths at eight starting separations,
plus 96 moment bounds. A complete binary period through clock fourteen
checked 20,239 cumulative compositions (including terminal fusion),
84,654 fractional moment values at nonfused returns, 48 killed drift
bounds and six finite total budgets. There are 3,120 exact density-exponent
and fifteen weighted-exponent checks. Fractional roots use outward rational
enclosures at denominator 2^48, reusing and authenticating the earlier
integer-root implementation. No float decides a verification inequality.

The review verifier was rerun after its follow-up link changed, passing at
2026-10-13T21:00:48.377013+00:00. Final independent rehashes checked all
31 potential files and all four review-local hashes; local links passed.

NEXT: the active-gap candidate is now completed, so do not restart it as
unadopted. The remaining problem needs information about actual gradients
or integer sampling, or a sharper structural treatment of the selected
return columns. A possible identity to audit if grouping by common odd
count helps: let A f=f(2z)/2 and B f=(3/2)1_(z=2 mod3)f((2z-1)/3).
For the FULL binary density pieces rho_(t,a), summing over t at fixed a
formally gives Sigma_0=2 and Sigma_a=(I-A)^(-1)B Sigma_(a-1), suggesting
Sigma_a=2 rho^S_a for the canonical Syracuse cylinder density. This is
only a recorded lead, not a new theorem or verification claim. A uniform
norm per count alone would still recover only p<6/5 with the current
clock tail; any improvement needs the selected-return structure as well.

All jobs are terminal. No agents, installations, credentials, staging,
commits, or other Git writes were used. Preserve the user's concurrent
work and index. The full positive-integer conjecture remains unresolved.

## 2026-10-13: fixed-integer return Cesaro limit from the local clone

This goal turn is progress. It completed a new WRITTEN, externally
dependent arithmetic consequence of the local obstruction repository:
  K*_(0,H)(n)/H -> 0 for EVERY FIXED positive integer n.
Here K*_(0,H)=sum_(1<=t<=H)kappa_t is the unweighted density accumulated
over all nonfused equal-count returns of even initial adjacent pairs.
This is a fixed ordinary-integer trace statement, not just Haar-a.e.
It is sublinearity of a truncated sum, NOT finite total occupation,
pointwise decay of kappa_t, uniformity for growing target intervals,
the temporal criterion Q, or the Collatz conjecture.

Files:
  docs/INTEGER-RETURN-CESARO.md
  lean/IntegerReturnCesaro.lean
  verify_integer_return_cesaro.py
  results/integer-return-cesaro/verification.json
  results/integer-return-cesaro/replay.json and four build logs.
README, ATTEMPT, and the local-clone review link this follow-up.

EXACT INTEGER BRIDGE:
Existing CollatzPacking.residue_image_bound already proves
  U^t(r)<3^a for r<2^t, a=wt(t,r).
It was NOT necessary to rediscover that bound. New kernel roots transfer
the packing definitions to CollatzAffine and prove that a matching
positive target column n=U^t(r) mod3^a has a unique nonnegative quotient
q=floor(n/3^a), hence a positive actual source m=2^t q+r reaching n.
Conversely every positive predecessor has this residue and quotient.
Thus b_t(n)=sum_(m>0,U^t(m)=n)3^wt(t,m)/2^t exactly. Balanced fusion
and count equality lift with the residue. Kernel source bound m<=2^t n
makes every finite-clock inverse sum finite. Balanced fusion persists,
so nonfusion at t implies nonfusion at every L<=t; its mask has period 2^L.

EXTERNAL INPUTS, NOT LOCALLY REPLAYED:
Clone still clean at a7275d5a73814d3d9a400c6fe6577de9542b03a3.
WeightedSourcePeriodicMean.lean proves, for ANY fixed periodic p in[0,1],
  X^-1 sum_(m<=X) w_n(m)p(m) -> D_n mean(p).
There is NO odd/unit support restriction in this source-mean theorem.
FirstHitWordWeights.lean gives lambda_firsthit=n*w_n(m)/m, w in[0,1].
ActualUnconditionalCanonicalTrace.lean proves zero logarithmic density
of first-hit ELAPSED SHORTCUT clock exceptions among odd basin sources,
with drift delta=log(4/3)/2. Its sources may be divisible by three.

IMPORTANT SUPPORT AUDIT:
PeriodicMarkedFirstHitMeanFromSources.lean's PUBLIC marked theorem has
odd-unit support and an odd-count clock. It is not directly applicable
to our nonfusion masks. The new deduction explicitly uses the more
general source mean plus the separate elapsed clock, not an unstated
strengthening of the public marked theorem.

WRITTEN PROOF:
For m=2^ell q with q odd and q>n, first-hit clocks satisfy
tau_n(m)=ell+tau_n(q). At fixed ell, the difference from
log(m)/delta is a fixed shift of the odd clock error. Thus each fixed
valuation layer inherits zero logarithmic exception density. The
remaining layers have harmonic mass at most 2^-J(1+log X). Take X->infinity
first and J->infinity next to extend the clock law to all positive sources.
Initial-halving hits are finite exceptions on each retained layer.

Partial summation gives sum_(m<=X)w_n(m)p(m)/m
=D_n mean(p)logX+o(logX). Squeeze the finite first-hit mass F_H^p(n)
using good-clock cutoffs exp(delta H/(1+-epsilon)); bad sources contribute
o(H) because every hit by H has m<=2^H n. Thus
  F_H^p(n)/H -> delta*n*D_n*mean(p).
No new unbounded-source tail estimate is needed.

Let B_t^p(n)=sum_(m>0,U^t(m)=n)lambda_t(m)p(m).
At a nonperiodic target, total visits through H equal first hits.
At a periodic target of least period R and ratio rho=3^a/2^R<1,
  sum_(t<=H)B_t^p(n)=sum_(jR<=H)rho^j F_(H-jR)^p(n).
The convergent first-hit mean gives F_h<=C(h+1), so geometric dominated
convergence proves
  H^-1 sum_(t<=H)B_t^p(n) -> g(n)mean(p),
  g(n)=delta*G_n*n*D_n, G_n=(1-rho)^-1 if periodic and 1 otherwise.
This is physical-time Cesaro, not the external Syracuse-depth statement.
Setting p=1 also identifies the Cesaro limit of our full b_t(n).

Now p_L(m)=nonfusion of (m,m+1) by L is periodic modulo 2^L with mean
q_L=Pr(T>L)->0 by our existing WRITTEN coherent-binary clock bound.
For t>=L, selected actual returns satisfy kappa_t(n)<=B_t^(p_L)(n).
Hence limsup_H K*_(0,H)(n)/H<=g(n)q_L for each fixed L. Send L->infinity.
This proves the claimed fixed-target limit. It is uniform over each
FIXED finite target set, implies zero time density of kappa_t(n)>=epsilon,
and implies the corresponding vanishing Abel average. There is no rate
uniform in the period 2^L or target n. The old proposed fixed-odd-count
identity Sigma_a=2rho^S_a was bypassed and remains only a recorded lead.

VERIFICATION:
Final record passed 2026-10-13T21:18:28.322266+00:00 on pinned Lean 4.33.1
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Four fresh sequential
builds took 1.327 seconds. All nine audited roots use standard axioms only;
no warning, admitted proof, or native computation. Thirteen local hashes,
eleven prior clock hashes, four review-local hashes, and nine specific
external source hashes were authenticated. The review was refreshed at
2026-10-13T21:18:26.254688+00:00 after the new link; all 7,493 distributed
hashes and its existing exact finite transfer checks passed again.

Exact finite checks through clock 12 and targets 1..128:
8,191 residue endpoint bounds; 15,832 positive column preimages;
1,664 complete residue/inverse-tree bijections; 15,615 first-hit weight
identities; 101,364 lifted mask/selection checks; 7,424 marked selection
bounds; 19,968 finite all-visit reconstructions with twelve periodic marks;
the known periodic targets 1 and 2; 10,668 dyadic first-hit clock transports;
2,322 exact dyadic harmonic tail identities. Rational finite averages are
diagnostics only, with no convergence-rate claim or nonperiodicity
inference from a finite search. No floating value decides a check.

NEXT GAP:
The new theorem handles fixed inverse targets. It does not control the
moving endpoints of a hypothetical divergent forward orbit, nor sum
actual gradient costs. Their target dependence can grow while every
fixed-target Cesaro limit still vanishes. A moving-target or joint
source/target estimate is still needed; do not infer Q from (1). The
external inverse Doob height clock likewise lacks the expectation/UI
bound needed for the raw occupation upper estimate. The independent
active-gap potential and p<5/(4+beta) range remain completed and valid.

All work is terminal. No agents, installations, credentials, staging,
commits, or other Git writes were used. Preserve the user's index and
existing changes. The Collatz goal remains active and unresolved.

## 2026-10-13: independent uniform harmonic return trace bound

This goal turn is progress. A new WRITTEN argument strengthens the last
integer Cesaro conclusion and REMOVES its external analytic dependencies
for that conclusion. It proves, for EVERY n>0 and integer H>=1,
  K*_(0,H)(n) <= Z_H(n) <= 350 C_star n G_n sqrt(H),
  C_star=540*2^5180.
Z_H counts ALL nonfused inverse visits, not just even-source equal-count
returns. G_n=1 for nonperiodic n and (1-rho)^-1 for a periodic target,
rho=3^a_R(n)/2^R at its least positive shortcut period R.
New kernel arithmetic proves G_n<=3n+1 in all cases. No unknown cycle
is assumed absent. The Collatz goal remains active and unresolved.

Files:
  docs/HARMONIC-RETURN-TRACE.md
  lean/HarmonicReturnTrace.lean
  verify_harmonic_return_trace.py
  results/harmonic-return-trace/verification.json
  results/harmonic-return-trace/replay.json and five build logs.
README, ATTEMPT, the earlier integer Cesaro note, and the clone review
link this stronger follow-up. The older marked full-image identification
g(n)*mean(p) REMAINS an external deduction; it was not reclassified.

NEW WRITTEN PROOF:
Let p_L(m) be nonfusion of (m,m+1) by clock L, and q_L its full binary
period mean. p_T<=p_L for L<=T; p_L has period 2^L; q_0=1.
Reuse the existing local WRITTEN fusion tail q_L<=A/sqrt(L), L>=1,
with A=14 C_star. No external density, clock or envelope input is used.

For any hit U^t(m)=n with t<=h, local arithmetic gives
  m<=2^h n,   2^h(n+1)<=3^h(m+1).
Thus any two positive sources u,v reaching n by h satisfy
  v<=3^h(u+1)<=2*3^h*u.
Their complete source interval meets at most 2h+2 binary ranges
[2^j,2^(j+1)), independently of n. This controls the RATIO of source
sizes, so no log(n) term or fixed-target asymptotic is needed.
The affine lower bound also gives lambda_t(m)/n<=1/m.

For a binary SOURCE range j and mask clock T, put L=min(j,T).
The mask p_L has exactly 2^j q_L marked points in that full range;
p_T<=p_L and 1/m<=2^-j imply
  sum_(2^j<=m<2^(j+1)) p_T(m)/m <= q_min(j,T).
The earlier mask is essential for small sources. At m=1, p_12(1)=1,
while q_12=655/1024. Replacing every band bound by q_T is false.
Write Q_T=sum_(j<T) q_j. Any interval meeting B source ranges has
harmonic p_T mass <=Q_T+B*q_T. From the square-root tail,
Q_T<=2 A sqrt(T) for T>=1 (the initial j=0 term is included).

Let F_H(n) count FIRST hits through H with coefficient lambda_tau and
mask p_tau. In a clock block T<=tau<2T, the sources lie in P_(2T-1)(n),
whose interval meets at most 4T binary ranges. Hence
  block mass/n <=Q_T+4T*q_T <=6 A sqrt(T).
Sum blocks T=1,2,4,...<=H. Their square roots sum to less than 4sqrt(H).
The clock-zero source m=n adds at most one after division by n.
Therefore F_H(n)<=25 A n sqrt(H), uniformly over n.

If n is nonperiodic, Z_H(n)=F_H(n). If it is periodic, each source's
later visits acquire factors rho^j and their nonfusion masks can only
decrease. Thus Z_H(n)<=G_n F_H(n). An actual positive cycle has an odd
step; the new positive-count coefficient inequality
  (3m+1)3^a_t(m)<=3*2^t*U^t(m) whenever a_t(m)>0
gives rho<=3n/(3n+1)<1 and G_n<=3n+1. This proves the stated bound.

CONSEQUENCES:
- sup_(n>0) K*_(0,H)(n)/(H n G_n)<=350 C_star/sqrt(H).
- For each fixed positive target, the previous vanishing Cesaro limit
  now has an independent O_n(H^-1/2) proof, also for the larger Z_H.
- Unnormalized convergence is uniform on all-target windows
  n<=R(H)=o(H^(1/4)); on nonperiodic targets, R(H)=o(sqrt(H)) suffices.
- For every sigma>1/2, the ACTUAL integer trace with a time discount
  sum_(t>=1)t^-sigma kappa_t(n) is finite, bounded by
  350 sqrt(2) C_star n G_n / (1-2^(1/2-sigma)).
- Its Abel average satisfies
  (1-z)sum_(t>=1)kappa_t(n)z^t
     <=350 C_star n G_n sqrt(z(1-z)), 0<z<1.
These are written consequences, not additional kernel real-analysis claims.

VERIFICATION:
Final record passed 2026-10-13T21:37:01.446836+00:00. Five fresh sequential
builds took 2.649 seconds on pinned Lean 4.33.1 commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Ten audited roots use standard
axioms only, with no warnings, admitted proofs, or native computation.
The manifest has fourteen local hashes and authenticates all eleven
hashes of the prior count-return-clock record. No external source or
compiled external library is needed for this proof.

Exact finite checks at clock cap 16 and 134 targets, including targets
2^40+1 and 2^80+17, passed:
131,071 direct residue masks; 983,041 positive-count correction bounds;
187 nested range population checks and 187 exact harmonic range bounds;
882 rational harmonic interval comparisons; 52,173 actual inverse paths
and coefficient checks; 2,278 predecessor span bounds; 670 first-hit
clock blocks; both known periodic targets 1 and 2; 2,144 nonfusion and
selected-return trace comparisons. A finite-table coefficient A=3 fits
the tested mask table ONLY; it is not an all-depth constant claim.
All verification decisions use integers or exact fractions.

The older review was refreshed after its new follow-up link at
2026-10-13T21:35:54.949033+00:00 (all 7,493 source hashes passed again).
The original integer Cesaro record was refreshed at
2026-10-13T21:35:58.316654+00:00 after the historical note gained the
independent-proof link. Its original full marked limit still depends
on the external theorems. No external Lean replay was done.

REMAINING GAP / NEXT RESEARCH:
The sqrt(H) bound still allows a persistent individual contribution at
a moving divergent-orbit target: lambda_t(m)/U^t(m)=W_t(m)/m may tend
to a positive number. Thus this does not prove Q or absence of escape.
Time-discounting the inverse returns does not pay for an arbitrarily
long future excursion following one fixed return prefix; actual gradient
costs and their correlations remain the issue. Finite total undiscounted
occupation at a fixed integer also remains open. The source/count
grouping lead Sigma_a=2rho^S_a remains unused, not adopted.

All jobs are terminal. No agents, installations, credentials, staging,
commits, or other Git writes were used. Preserve the user's index and
concurrent changes. The full Collatz goal remains active and unresolved.

## 2026-10-14: exact return-slope tilt and critical first moments

This goal turn is progress. The new WRITTEN change-of-measure argument
proves an exact fresh-return slope law and a sharp obstruction at the
first separation moment. The improved fractional estimates also lower
the logarithmic powers in occupation and clock-truncation tails. This
does not prove Q, exclude escape or other cycles, or solve Collatz.

Files:
  docs/RETURN-SLOPE-TILT.md
  lean/ReturnSlopeTilt.lean
  verify_return_slope_tilt.py
  results/return-slope-tilt/verification.json
  results/return-slope-tilt/replay.json and seven build logs.
README and ATTEMPT link the result. Earlier authenticated research
notes and records were not edited or reclassified.

LAW AND EXACT SLOPE:
Use the coherent full binary residue law, not one finite interval of
ordinary integer inputs followed forever. A fresh pair has positive
integer separation D. At the first positive count return tau its
endpoint slopes agree. For odd D, condition on either first input
parity and label F the initially odd endpoint and S the initially even
one. The lead k=a_F-a_S stays positive until the return.

Tilting by either endpoint's continuation slope changes its conditional
odd probability to 3/4. Active/holding status is predictable: both
endpoint parities flip with the fresh bit. At nonzero gap k the endpoint
relation is Y=3^k X+c. At least h holds requires
2^h | (3^k-1)X+c, allowing at most 2^v(k) source residues modulo 2^h,
where v(k)=v_2(3^k-1). The same count holds for either endpoint.
Every endpoint parity word has tilted mass at most (3/4)^h. Thus
  P_tilt(at least h holds | prefix) <=min(1,2^v(k)(3/4)^h) ->0.
Every active step is finite under the tilted laws as well.

The embedded walk under F tilt has outward probability 3/4, giving
zero-hit probability h_F(k)=3^-k. Under S tilt, inward probability
is 3/4 and h_S(k)=1. On [0,K] the respective probabilities are
  (3^(K-k)-1)/(3^K-1), (3^K-3^k)/(3^K-1).
Finite exit and the maximum principle identify them; then send K up.
Summing finite stopping cylinders proves
  E[lambda_sigma 1_(sigma finite) | prefix] = P_tilt(sigma finite).
No unbounded optional-stopping equality or UI is assumed. Original
return is almost surely finite by the existing fair-walk/holding proof.

At fresh odd D, the initial multipliers give
  E lambda_tau = (1/2)h_S(1) = (3/2)h_F(1) = 1/2,
conditional on either initial parity. For even D, tau=1 and the
unconditioned mean is one. Jensen gives E lambda_tau^eta<=2^-eta for
odd D, but even D retains r_eta; no uniform endpoint contraction follows.

CRITICAL MEANS:
Pathwise b_tau=(1/2)sum_(j<tau)1_odd(j)lambda_(j+1,tau).
Tonelli evaluates future slope factors using h_S and h_F above.
The original fair gap walk from 1 killed at 0 has expected visits
exactly 2 to EVERY positive level k (finite Green 2(K-k)/K).
It has mean one inward active step at each level. Each is odd for S
and has remaining expected slope one. Consequently E b_S=infinity.

For F the first correction costs 1/6. At a visit to k, the conditional
wait bound E W<=v(k)+2 and predictable holds give expected cost at most
(1/4)3^-k(v(k)+4/3). Sum Green visits and use v(k)<2k:
  E b_F <=1/6+(1/2)sum_(k>=1)3^-k(2k+4/3)=5/4.
The pathwise inequality b_S<=D_next+b_F+lambda_tau D then forces
E D_next=infinity, without subtracting infinite expectations.
All these statements hold for every odd D and either initial parity.

For our even-source adjacent occupation, the first endpoint is S.
Fusion contributes D_next=0 and has b_S=lambda_tau+b_F, of finite
mean. Removing fused paths therefore leaves infinite means of both
D and the cumulative formal C=lambda+B already at return index one.
Every nonfused integer D>=1, and each Haar column integrates to one.
Hence K*_beta is NOT in Haar L1 for beta>=1. The earlier beta<1 range
is sharp for L1; optimality of the separate density exponent p is unknown.
These are distributional statements, not ordinary-orbit divergence.

IMPROVED FRACTIONAL BOUNDS:
For 0<eta<1 set a=(3/2)^eta/2, b=(1/2)^eta/2,
z=2^eta[1-sqrt(1-(3/4)^eta)] and z_F=3^-eta z.
Both roots lie in (0,1), with a/z+bz=1 and b/z_F+a z_F=1.
The stopped physical processes lambda_S^eta z^k and
lambda_F^eta z_F^k are nonnegative supermartingales: active factors
have mean one and holding factors have mean r_eta<1.
Bounded stopping and Fatou give future slope moments <=z^k, z_F^k.

Subadditivity of correction contributions and Green visits imply
  E b_S^eta <=2^-eta sum_(k>=1)[(v(k)+1)z^k+z^(k-1)].
The earlier valuation prefix mass sum_(k<=N)(v(k)+2)<=9N/2 and
Abel summation bound this by 9/[2(1-z)]. The root identity gives
1-r_eta=(1-z)[1-b(1+z)]<=1-z. The existing chord estimate
1-r_eta>=(1-eta)/16 for eta>=1/2 yields the UNIFORM fresh correction
budget b_eta=72/(1-eta). F follows from Jensen and its finite first
moment; even D is one step. For eta<1/2 the prior bounds remain valid.

With C_star=540*2^5180 and B_star=16(1+144 C_star), the existing
killed-return drift gives
  integral C^eta dnu, integral D^eta dnu <= B_star/(1-eta)^2.
For u>=4 this gives fresh tail <=144 log_2(u)/u and occupation tails
<=2 B_star(log_2 u)^2/u. Holder against the existing occupation-clock
tail improves weighted truncation to
  O_beta(H^(-(1-beta)/2)(1+log H)^(1+beta)), 0<=beta<1.
The established density range p<5/(4+beta) is unchanged.

VERIFICATION:
Record passed 2026-10-13T22:05:51.227230+00:00 (2026-10-14 local).
Seven fresh sequential builds took 4.753 seconds on pinned Lean 4.33.1
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Nine audited roots
use standard axioms only, with no warnings, admissions, or native
computation. Twenty-two hashes record the new sources and artifacts;
the prior active-gap, correction, clock, and occupation records had
31, 21, 11, and 29 authenticated hashes respectively.

Exact independent checks passed:
- 2,142 finite biased hitting/exit values and 2,016 fair Green values,
  obtained by rational tridiagonal elimination on intervals through 64.
- 513 geometric fast-correction budgets and four fractional root
  enclosures, using integer-root intervals at precision 2^48.
- 419,328 actual fresh-return paths for D=1,3,5,9,31,63, clocks 8,12,16.
  Both initial parities are checked separately; unfinished paths remain
  in the bounded-stop identities and are NOT declared returned.
- 300,141 returned separation comparisons; 24,155 even-source fusion
  correction identities; 36 conditional bounded-stop identity groups;
  144 stopped fractional-potential pairs and 144 partial-moment groups.
- Six even-separation one-step laws; 98,208 actual tilted holding paths
  and 480 tail pairs at eight nonzero count gaps and six offsets.
No floating value decides a verification check. Finite partial means
do not prove the infinite means; those follow from the written argument.
No external analytic theorem or external compiled library is used.

NEXT GAP:
The slope contraction and below-one moments still do not control the
actual future gradients after a return. The infinite first separation
moment rules out extending that particular occupation budget to eta=1.
It does not refute the needed actual-gradient average. Correlations
between returned columns and future orbit losses, or a stronger direct
temporal argument, remain necessary. Q, escape exclusion, additional
cycle exclusion, and full Collatz are unresolved.

All work is terminal. No agents, installations, credentials, staging,
commits, or other Git writes were used. The user committed the preceding
milestones during the turn; their index and changes were preserved.
The unbounded Collatz goal remains active.

## 2026-10-14: summable cumulative slopes over all count returns

This goal turn is progress. A new WRITTEN argument proves, for adjacent
inputs under the coherent binary residue law,
  E sum_(1<=j<=N) Lambda_j <=44,
  E sum_(1<=j<=N) Lambda_j h_j <=70.
Here S_j is the jth positive equal-count return, Lambda_j=3^a_j/2^S_j
is the CUMULATIVE slope, h_j=S_j-S_(j-1), and N is first balanced
fusion. The terminal fusion and every one-step return are included.
This does not improve E N or the unweighted physical fusion clock.
Collatz, the actual-gradient estimate and Q remain unresolved.

Files:
  docs/RETURN-SLOPE-OCCUPATION.md
  lean/ReturnSlopeOccupation.lean
  verify_return_slope_occupation.py
  results/return-slope-occupation/verification.json
  results/return-slope-occupation/replay.json and eight build logs.
README and ATTEMPT link the result. Earlier authenticated notes were
not modified; the previous critical first-moment result remains valid.

RETURN-CONDITIONED TILT:
Fix one endpoint and tilt the entire binary law by its slope martingale.
At a fresh odd separation, its next parity is odd with probability 3/4.
That positive signed count excursion returns with probability 1/3;
the initially even case, probability 1/4, returns with probability one.
Total tilted return probability is therefore 1/2, at EVERY such prefix.

Condition on a return. The harmonic factor 3^-k changes the outward
3/4 active walk to inward 3/4. In the initially even case it already
has inward probability 3/4. Holds preserve k, so their return-probability
factor cancels under conditioning. Their tilted tail remains
min(1,2^v(k)(3/4)^h), where v(k)=v_2(3^k-1).
Hence expected wait, including the next active step, is <=3v(k)+4:
split the tail at 3v(k), using (27/32)^v<=1, then sum the geometric tail.

The inward walk's finite Green row from one on [0,K] is
4(3^(K-k)-1)/(3^K-1), increasing to 4*3^-k at each k>=1.
Using v(k)<2k and adding the initial departure yields
  E_tilt[tau | return] <=1+4 sum_(k>=1)3^-k(6k+4)=27.
Thus the ORIGINAL fresh E[lambda_tau*tau]<=27/2 for odd D, including
either conditional initial parity. For even D the unconditioned mean
is one because tau=1. All unbounded change-of-measure identities sum
nonnegative finite return cylinders, without a UI assumption.

GROUPED DRIFT AND ALL RETURNS:
At equal counts with D>0, exactly v_2(D) consecutive one-step returns
occur before D becomes odd. Common parity gives D'=D/2 or 3D/2 with
tilted probabilities 1/4,3/4, and removes one factor two each step.
There is no fusion during those positive-separation steps.

Set ell(D)=log_2(D+1). The polynomial identity
  (3D+2)^3(D+2)+18D^2+28D+11=27(D+1)^4
and 3^5<2^8 give E_tilt ell(D')<=ell(D)+1/5. Since v_2(D)<=ell(D),
the odd separation Dbar after that run satisfies
  E_tilt ell(Dbar)<=6 ell(D)/5.

New kernel arithmetic gives numerator(t,n)+2^t<=3^t, and at EQUAL
counts D_next+1<=(3/2)^tau(D+1). This is not a bound at intermediate
opposite-parity steps. The tilted returned clock bound therefore gives
  E_tilt[ell(D_next) 1_return | Dbar] <=ell(Dbar)/2+81/10.
Fusion contributes ell(0)=0.

Group each complete zero-gap run with the following odd-separation
excursion. Stop on fusion or a tilted excursion that never returns.
Let q_j be the mass starting a nonfused group and l_j its ell(D) mass.
Then q_0=1, l_0=ell(D_0),
  q_(j+1)<=q_j/2,  l_(j+1)<=3 l_j/5+81 q_j/10.
Finite telescoping yields
  sum q_j<=2, sum l_j<=(5/2)ell(D_0)+81/2.
Each group supplies expected return count <=ell(D)+1/2 and returned
excursion-length cost <=ell(D)+27/2, including a terminal fusion.
Tilted occupation equals original slope-weighted occupation by Tonelli.
This gives general bounds
  (5/2)log_2(D_0+1)+83/2,
  (5/2)log_2(D_0+1)+135/2,
and 44,70 for D_0=1. No use of the huge earlier E N constant is needed.

IMAGE CONSEQUENCE / PRECISE REMAINING OVERLAP:
For each even-source nonfused prefix, p_i=2^-t_i and
F_i=3^a_i 1_(z=x_i mod3^a_i). Its individual squared Haar norm is
  ||p_i F_i||_2^2=p_i^2 3^a_i=p_i Lambda_i.
Therefore sum_i ||p_i F_i||_2^2<=44 and the same sum with weight h_i
is <=70. Excursions of age greater than L contribute diagonal mass
at most 70/L. The age h_i is NOT the total source clock t_i.
This is NOT an L2 bound for K*_0=sum_i p_i F_i; cross terms are missing.
Actual prefixes (t,r,a,x)=(6,48,2,8) and (7,74,3,17) have disjoint
binary sources but nested ternary images and cross inner product
9/8192. The finite verifier includes all cross terms in truncated norms.

VERIFICATION:
Final record passed 2026-10-13T22:33:13.602180+00:00 (2026-10-14 local).
Eight fresh sequential builds took 3.246 seconds on pinned Lean 4.33.1
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Thirteen audited
roots use only standard axioms; no warnings, admissions or native
computation. Twenty-three hashes record the new sources and artifacts.
The prior slope-tilt 22 hashes and occupation 29 hashes were authenticated.
All probability, logarithmic, infinite Green and occupation steps remain
written. No external analytic theorem or compiled library is used.

Exact finite checks passed:
2,016 inward Green values, 128 conditioned active-transition pairs,
512 partial clock budgets, 1,089 tail-shift comparisons, 1,025
logarithmic polynomial values, 516 rational grouped-drift budgets;
209,664 conditioned holding paths, 1,152 direction-ratio checks,
144 bounded wait means; 1,536 zero-gap paths and 132 logarithmic
drift checks; 174,578 affine correction cap pairs; 26,112 fresh
return paths, 17,486 equal-count separation caps and 24 conditional
clock budgets; 69,888 all-return paths through clocks 8,12,16,
93,309 completed return/age contributions and 18 grouped-drift pairs.
Three exact column-diagonal identity pairs, 1,597 ternary cylinder
energy terms, one independent whole-period energy calculation, and
three positive overlap witnesses passed. Logs use 32 positive atanh
terms plus an explicit remainder and outward rounding to precision
2^40. No floating-point value decides any check.

At H=16 the all-source partial slope sum, INCLUDING fusion, is
3396379515/4294967296; the age-weighted sum is 211291431/67108864.
The even-source NONFUSED diagonal squared mass is
461042127/4294967296, whereas the full truncated squared norm is
3820172355/4294967296. These are finite values, not limit estimates.
Unfinished paths remain unfinished.

EXPLORATION AND NEXT ACTION:
A separate floating exploratory census measured full future squared
gradients on the fixed return progression x=9q+8, 2^k<=q<2^(k+1),
3<=k<=13. Every tested trajectory reached the known cycle; its tail
was then summed geometrically. Mean gradient costs stayed around
6.5--9.3, while sixth norms grew roughly 18--40. These are exploratory
displays only, not exact certificates or a uniform norm claim; the
finite data neither prove nor refute the desired gradient estimate.

The new exact slope budget controls individual image columns but not
their overlap. A next useful target is the cross sum, or a direct
estimate retaining correlations of those columns with actual future
losses. Do not promote the diagonal bound to Haar L2, an ordinary
integer sampling theorem, or Q. Escape and other positive cycles
remain unexcluded.

All jobs are terminal. No agents, installations, credentials, staging,
commits, or other Git writes were used. Preserve the user's concurrent
index and source changes. The unbounded Collatz goal remains active.

## 2026-10-14: finite energy from nested binary source prefixes

This goal turn is progress. The new WRITTEN argument controls all
return-column cross terms from nested binary source prefixes, leaving
exactly the disjoint-source cross sum unresolved in the Haar L2
decomposition. It does not prove Q, bound actual forward gradients,
exclude escape or other positive cycles, or solve Collatz.

Files:
  docs/RETURN-ANCESTRAL-OVERLAP.md
  lean/ReturnAncestralOverlap.lean
  verify_return_ancestral_overlap.py
  results/return-ancestral-overlap/verification.json
  results/return-ancestral-overlap/replay.json and nine build logs.
README and ATTEMPT link the result. Existing authenticated research
notes were not changed. The previous slope and separation results
retain their stated scope.

SECOND CLOCK MOMENT:
Condition the endpoint slope tilt on a fresh odd-separation return.
The absolute active gap is the inward-3/4 walk. At each finite prefix
with gap k, W includes the next active step and is stochastically
bounded by 3v(k)+G, with v(k)=v_2(3^k-1)<2k, E G=4, E G^2=28.
Consequently E W<=6k+4 and E W^2<=36k^2+48k+28.

Set V(k)=6k^2+20k. Its inward-walk curvature is 6k+4; bounded
active-block stopping gives mean remaining physical clock <=V(k).
In the square expansion, bound the next-state potential by V(k+1)
before multiplying by W. This avoids assuming duration/direction
independence. The per-visit cost is
  c2(k)=72k^3+468k^2+616k+236.
The Green row 4*3^-k gives 4 sum_k 3^-k c2(k)=6316.
Add the initial departure and the earlier mean remaining clock 26:
  E_tilt[tau^2 | return]<=1+52+6316=6369.
Apply the expansion at finite active-block cutoffs first; the bounds
there are finite and monotone convergence supplies the full moment.

SLOPE-WEIGHTED LOGARITHMIC OCCUPATION:
For the grouped return chain, ell(D)=log_2(D+1), q is surviving
mass, l its ell mass, and m its ell^2 mass. Initially q=l=m=1.
The preceding result gives sum q<=2 and sum l<=43.

On a zero-gap common step, delta=ell(D')-ell(D) has mean <=1/5,
and mean square <=13/25 under tilted parity probabilities 1/4,3/4.
After v=v_2(D)<=ell(D) steps, with L=ell(D),
  E ell(Dbar)^2<=36L^2/25+12L/25.
The odd excursion returns with probability 1/2 and satisfies
ell(Dnext)<=ell(Dbar)+(3/5)tau. Its two clock moments yield
  m_next<=18m/25+492l/25+57321q/50.
Finite telescoping gives
  sum m<=(50+984*43+57321*2)/14=78502/7<11215.

The one-step returns in a group have total mean logarithmic cost
<=11L^2/10+L/10. Odd-return costs are the next group-start logs;
their sum is <=42, and fusion contributes zero. Therefore
  E_tilt sum_(all completed returns) ell(D_j)<=61914/5<12383.
Summing the finite return-cylinder likelihood ratios gives
  E_original sum_(j=1..N) Lambda_j ell(D_j)<=12383.
This is cumulative slope, and the law is the coherent binary residue
law, not a fixed finite interval of integers followed forever.

ORIGINAL-LAW RESTART AND NESTED OVERLAPS:
For arbitrary D, the earlier killed fourth-root drift gives a
return-count hitting tail <=D^(1/4)q^n/400 for entry into D<=400^4,
where q=399/400. The kernel inequality 2*399^400<400^400 and
n0=ceil(100log_2(D+1)) make the tail after n0 sum to at most one.
Uniform compact-state attempts cost at most C_star=540*2^5180.
Thus at every fresh finite prefix,
  E_original N<=C_star+100log_2(D+1)+2.

For a proper binary ancestor i of j, a_i<=a_j, and
  p_i p_j integral F_i F_j<=Lambda_i p_j.
The continuation prefix has conditional probability p_j/p_i.
Sum over future returns using the restart bound, then over ancestors
using the preceding total slope 44 and the new logarithmic bound:
  diagonal+2*nested_cross_sum<=88C_star+2476820.
Any two binary cylinders are nested or disjoint. Hence full K*_0
belongs to Haar L2 iff the remaining disjoint-source cross sum is
finite. Neither that finiteness nor its failure is proved here.
Full L2 is not asserted necessary for Collatz or sufficient by itself.

VERIFICATION:
Final record passed 2026-10-13T23:03:05.536117+00:00 (14 October local).
Nine fresh sequential builds took 3.517 seconds on pinned Lean 4.33.1
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Twelve audited
arithmetic roots use standard axioms only; no warnings, admissions
or native computation. Twenty-seven source/artifact hashes were
recorded. Prior slope-occupation, occupation-density and correction
records authenticated 23, 29 and 21 hashes respectively.
The infinite probability, logarithm and energy steps remain written;
no external analytic theorem or compiled library is used.

Exact finite checks passed:
257 geometric second-moment identity pairs; 2,016 finite inward-clock
potential values and 63 killed second-moment budgets; 129 group-square
telescoping budgets; eight logarithmic restart tail comparisons through
D=2^128; 8,188 actual zero-gap paths and 44 square/total-log bounds;
17,408 fresh odd-separation paths with 16 partial second-clock bounds.
All-return trees use 69,888 paths through clocks 8,12,16, with 66,510
nonfused logarithmic costs and 18 capped group-square drift checks.
The overlap audit counts 3,778 binary ancestor pairs, of which 129
have compatible images, and 777 source-path image intersections.
Three exact path/prefix identifications and two independent all-pair
decompositions passed, with 840 positive finite pair products.
Logarithms use the authenticated rational enclosure at precision
2^40; no floating-point value decides a check. Unfinished paths remain
unfinished, and finite sums are not extrapolated.

At H=16, the even-source nonfused energy splits as
  diagonal = 461042127/4294967296,
  nested-source cross = 8819973/536870912,
  disjoint-source cross = 822142611/1073741824,
  full squared norm = 3820172355/4294967296.
The cross terms here already include their factor two.

LOCAL CLONE AND EXPLORATION:
The user-provided clone was reconfirmed clean at
a7275d5a73814d3d9a400c6fe6577de9542b03a3. The existing source review
is docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md. Its external stationary
majorant supplies uniform full-image Lp for p<2, but not the selected
return cross correlations. No new external Lean replay was performed.

A separate exact exploratory tree through H=22 gave full return
squared norm 8824364377245/4398046511104, about 2.00643.
For the FULL binary-image density b_t=L^t1, algebra gives
  ||b_(t+1)||_2^2=||b_t||_2^2+
    (1/2) integral b_t(y)b_t(3y+1) dmu_3.
Finite computations through 22 kept the correlation <=1; no uniform
correlation bound, linear energy theorem, or limiting growth law was
proved or adopted from those computations. The external Fourier
total-exponent selection still does not cover our paired return masks.

NEXT ACTION:
Study the disjoint-source cross sum or an estimate retaining its
correlation with actual forward losses. The nested-source estimate
does not bridge Haar integration to an infinite cutoff on actual
integer intervals. The actual-gradient criterion Q, escape and other
cycles remain unresolved.

All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes were used. The user's existing
index and concurrent changes were preserved. The full goal stays active.

## 2026-10-14: lower-endpoint coefficient and grouped component energy

This goal turn is progress. The new WRITTEN argument controls the
complete fixed-clock, fixed-count image energies of smaller endpoints
at grouped returns. It includes internal cross terms from disjoint
binary sources. The endpoint convention and the selected return set
differ from K*_0; no full norm, Q or Collatz conclusion is established.

Files:
  docs/LOWER-RETURN-ENERGY.md
  lean/LowerReturnEnergy.lean
  verify_lower_return_energy.py
  results/lower-return-energy/verification.json
  results/lower-return-energy/replay.json and thirteen build logs.
README and ATTEMPT link the result. Earlier authenticated notes and
verification records were preserved.

FORMAL MINIMUM:
At an equal-count prefix, the two formal images of starting values
one and two are Lambda+B0 and 2Lambda+B1. Put
  P=min(Lambda+B0,2Lambda+B1).
Their separation is the actual positive integer D. Their ordering is
also the ordering of the actual endpoints: the latter add the same
Lambda*(n-1). The formal values are P and P+D, although they need not
be iterates of the ordinary integers one and two.

At a fresh equal-count return,
  Pnext=lambda*P+min(b_lower,lambda*D+b_higher).
The kernel lower_formal_identity checks
  2^t min(U^t(n),U^t(n+1))+3^a=3^a*n+lowerAugmented(t,n).
If endpoint n+e is the smaller one, its augmented coefficient is at
most lowerAugmented. For even sources, choosing e in {0,1} preserves
distinct source inputs and keeps them inside the same full period.

CLIPPED SLOW CORRECTION:
At odd separation, label the initially odd endpoint F and initially
even endpoint S. The existing conditional laws are
  E lambda=1/2, E b_F<=5/4, E b_S=infinity.
The new estimate is instead
  E min(b_S,lambda*D)<=12log_2(D+1).

Condition on the first parity and use the S endpoint slope tilt.
Its first multiplier is 1/2; subsequent parity bits are iid with
odd probability 3/4. S has inward active probability 3/4, so its
return has tilted probability one. Let
  R_h=(1/3) sum_(j=1..h) 1_odd(j) product_(i<j) m_i^-1,
where m_i=3^epsilon_i/2. Then b_S/lambda=2 R_(tau-1).
For 1/2<=eta<1, subadditivity gives
  E_tilt R_infty^eta <= 3^(1-eta)/(4(1-r_(1-eta))),
  r_u=(2^-u+(3/2)^u)/2.
The kernel root comparisons give r_(1/2)<31/32; convexity gives
1-r_u>=u/16 for 0<=u<=1/2.

The finite-cylinder change of measure, including the initial factor
one half, therefore gives
  E min(b_S,lambda D)
  <=(3/8)(2/3)^eta D^(1-eta)/(1-r_(1-eta))
  <=6 D^(1-eta)/(1-eta).
For odd D>=3 choose eta=1-1/log_2(D+1), obtaining 12log_2(D+1).
For D=1 the bound E lambda=1/2 is enough. No first moment of the
reciprocal-slope perpetuity or optional-stopping equality is assumed.

GROUPED MINIMUM BUDGET:
If the lower endpoint is F, bound the extra minimum by b_F.
If it is S, use b_F+min(b_S,lambda D). The two initial parity cases
have probability one half. Consequently
  E Pnext<=P/2+5/4+6ell(D), ell(D)=log_2(D+1), D odd.
For the first adjacent return a simpler selection of F gives the
sharper all-source bound E Pnext<=2 (conditional bounds 7/4 and 9/4).

Before an odd-separation excursion there are v=v_2(D) one-step
returns. Under the ORIGINAL fair law, E Pbar=P+v/4, while D has
constant mean and Jensen gives E ell(Dbar)<=ell(D). Since v<=ell(D),
  E P_group_next<=P/2+49ell(D)/8+5/4.
Kill the process at fusion. If q,l,p are group-start probability,
logarithmic separation mass and formal-minimum mass, then
  8p_next<=4p+49l+10q.
The old return-count and fourth-root budgets give
  sum q<=C_star, sum l<=328+2880C_star.
The latter follows from log_2(D+1)<=8D^(1/4), with harmless slack.
Finite telescoping yields
  sum p<=4020+(70565/2)C_star<4100+36000C_star.
Nonfused grouped returns are exactly the next group starts.
This does NOT sum the coefficient over every intervening one-step
return; that would require an additional mixed moment with v_2(D).

COMPONENT ENERGY:
For even-source, nonfused grouped-return prefixes, let y be the
smaller endpoint and form kappa_low_(t,a) from every prefix with that
fixed physical clock t and common count a. Distinct even sources give
distinct chosen endpoints r+e in [0,2^t). Existing quotient injection
and the new coefficient comparison yield
  ||kappa_low_(t,a)||_2^2
       <=2 sum_(i at t,a) 2^-t C_lower_i
       <=2 sum_(i at t,a) 2^-t P_i.
Hence sum_(t,a)||kappa_low_(t,a)||_2^2<=8200+72000C_star.
Unlike an individual-column diagonal bound, this includes every
disjoint-source collision INSIDE each component.

Products BETWEEN different components remain missing. The squared
pair gradient is unchanged by relabeling the smaller endpoint first,
but the one-endpoint sampling density is changed. No argument here
allows omitting the one-step returns from the whole energy transport.
Neither the original all-return K*_0 nor the sum of these new
components has a proved full L2 bound.

VERIFICATION:
Final record passed 2026-10-13T23:33:51.847484+00:00 (14 October local).
Thirteen fresh sequential builds took 4.972 seconds on pinned Lean
4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Eleven roots use standard axioms only; no warnings, admissions or
native computation. Thirty-four hashes record sources and artifacts.
Prior affine-budget, slope-tilt and correction records authenticated
28, 22 and 21 hashes respectively.

Exact finite checks passed:
65,536 minimum-continuation inequalities; 2,860 geometric identities;
129 finite grouped telescoping checks; four fractional chord/clipping
comparisons; 4,352 independently enumerated tilted perpetuity words;
8,188 zero-gap paths and 44 mean/logarithmic drift groups.
Fresh return trees used 419,328 actual paths, retaining unresolved
ones, with 300,141 clipping/formal identities and 36 conditional
partial budgets. Grouped trees used 69,888 paths through 8,12,16,
93,309 equal-count formal identities, 10,068 even-source grouped
path visits and 18 capped grouped drift checks.
The image audit checked 1,501 quotient fibres and 88 whole component
energy bounds. Two independent full pair decompositions counted 799
positive column products. Powers use precision 2^48 and logarithms
2^40; no float decides a check. Infinite analysis remains written.

At H=16, the even-source lower grouped density has 1,486 columns in
58 clock/count components. Its exact finite values are
  minimum coefficient cost = 945335273/4294967296,
  selected endpoint augmented cost = 43888745/268435456,
  column diagonal = 243856827/4294967296,
  sum of entire component norms squared = 246148317/4294967296,
  internal disjoint-source cross energy = 1145745/2147483648,
  cross-component energy = 198196641/1073741824,
  full truncated squared norm = 1038934881/4294967296.
The finite cross terms include their factor two; no limit was inferred.

OTHER EXPLORATIONS / NEXT ACTION:
An exact backward correlation recursion for the full image law b_t
was explored using J_t(k,c)=integral b_t(x)b_t(3^k x+c).
For k>=1, c divisible by three gives 2^-t. Otherwise the next value
is one quarter times the (k,2c) and (k+1,3^k+2c) values; for c=2
mod3 add three quarters times (k-1,(2c-1)/3) and
(k,3^(k-1)+(2c-1)/3). At k=0 use translation symmetry and the
three mixed/even branches, plus the both-odd branch when 3 divides c.
The scout matched J_18(1,1)=381080939/536870912, about 0.709819.
It was deliberately stopped when its state count exceeded 3.5 million,
and is terminal. No all-depth correlation bound was proved or adopted.

Grouping the full image law by count rather than clock still suggests
Sigma_a=2rho^S_a, as recorded earlier. That lead alone does not control
selection by paired return histories. A proposed real-interval
disjointness shortcut is FALSE: first-odd words 1100 (t=4,a=2,N=5)
and 10001 (t=5,a=2,N=19) have the same image residue 2 mod9 and
nested real image intervals [5/16,14/16), [19/32,28/32).
Thus prefix-free words with fixed count do not suffice for that
disjointness assertion.

The next useful targets are the cross-component sum for these lower
images, a justified treatment of the intervening common-parity returns,
or a direct estimate of the actual gradient pairing. Do not promote
componentwise square summability to the squared norm of their sum.
Q, escape exclusion, additional cycles and full Collatz remain open.

All processes are terminal. No agents, installs, credentials, staging,
commits or other Git writes were used. Preserve the user's concurrent
index and changes. The unbounded Collatz goal remains active.

## 2026-10-14: every lower return, including the common-parity runs

The preceding goal turn was progress, as its current sources and
verification record confirm. This goal turn is also progress: the new
WRITTEN argument closes the omitted one-step-return part of the lower
coefficient budget. It does not settle the cross-component sum, Q,
escape, additional cycles, or Collatz. The full goal remains active.

Files:
  docs/ALL-RETURN-LOWER-ENERGY.md
  lean/AllReturnLowerEnergy.lean
  verify_all_return_lower_energy.py
  results/all-return-lower-energy/verification.json
  results/all-return-lower-energy/replay.json and sixteen build logs.
README and ATTEMPT link the result. Earlier authenticated research
notes and verification records were left unchanged.

FAST CORRECTION RESTART AND ENTROPY:
At any finite prefix with positive lead k of the initially odd endpoint
F, its remaining expected slope is 3^-k. The return-conditioned tilted
remaining clock is at most V(k)=6k^2+20k. The original fair active Green
row from k is 2 min(k,l), bounded by 2l. Summing the expected new
correction contributions gives a uniform restart mean at most two.
This is the NEW correction after the prefix, not the old correction
multiplied by its future slope.

For a fresh odd-separation excursion, write b_F=sum_j w_j, with
w_j=(1/2)1_(F odd at j) lambda_(j+1,tau). The exact geometric budgets
give E sum_j w_j (tau-j-1)<=315/4. For h>=1, split contributions at
physical clock h. Earlier contributions on tau>2h cost <=315/(4h);
later contributions cost <=2 Pr(tau>h)<=28/sqrt(h), allowing the
factor two for conditioning on the initial parity. Hence
  E[b_F 1_(tau>2h)]<=107/sqrt(h).
Dyadic summation gives E[b_F log_2 tau]<430. The finite entropy
inequality and log_2,+ w_j <=(3/5)(tau-j-1) give
  E[b_F log_2,+ b_F]<=480.
The initially even correction still has infinite mean. No moment
of b_F above power one is asserted.

MIXED DRIFT:
Let P be the smaller formal endpoint and L=log_2(D+1). At odd D,
P'=lambda P+c, with c<=b_F+Q and Q=min(b_S,lambda D).
The prior tilted clock moments give
  E[lambda L']<=L/2+81/10,
  E[lambda tau^2]<=6369/2.
The reciprocal perpetuity half-moment gives E[Q^2/lambda]<=10D^(3/2),
so Cauchy gives E[Q tau]<=179D^(3/4). The clipped mean costs 12L.

For b_F L', Young's entropy inequality uses
Y=1+lambda+b_F+b_S. The conditional quarter-moment of b_S is bounded
by NINE, explicitly allowing a factor two over the old unconditioned
9/2 bound; consequently E Y^(1/4)<13. The final constants are
  E[b_F log_2 Y]<=2024,
  E[b_F L']<=2034D^(3/4).
Together with the clipped cost (768+108)D^(3/4), these give
  E[P'L']<=PL/2+(81/10)P+3000D^(3/4).
Do not use the smaller pre-audit intermediate constants 1984/1994.
The final source and verification use 2024/2034.

ALL RETURNS:
At a group start, v=v_2(D)<=L. During its common-parity run,
  E Pbar=P+v/4,
  E[Pbar ell(Dbar)]<=(6/5)PL+(2/5)L^2,
  E Dbar^(3/4)<=D^(3/4).
The first part of the mixed bound uses slope tilting; the additive
correction part uses its exact mean and the deterministic log cap.
After the odd excursion,
  E[Pnext ell(Dnext)]<=(3/5)PL+(81/10)P+3030D^(3/4).
For killed group-start means m,p,z, previous results supply
  sum p<=B_star=4100+36000C_star,
  sum z<=Z_star=257+36864C_star.
Finite telescoping gives sum m<=5/2+(81/4)B_star+7575Z_star.

The entire completed common-parity block costs exactly
  E sum_(h=1..v) P_h=vP+v(v+1)/8<=PL+9D^(3/4).
Including the nonfused odd-excursion ends yields
  E sum_(1<=j<N) P_j
    <=4072431/2+280341576 C_star
    <A_star=2100000+281000000 C_star.
All nonfused returns are included. C_star remains 540*2^5180.

COMPONENT ENERGY / PRECISE REMAINDER:
The lower-image fixed-clock/fixed-count component squared norms sum
to at most 2 A_star. This includes internal disjoint-source collisions.
The earlier nested-source bound transfers because its pair estimate
only uses p_i p_j integral F_i F_j<=Lambda_i p_j, not the chosen
image residue. Thus within-component products plus proper nested-source
products have total at most 2 A_star+88 C_star+2476820.
The full lower-image L2 norm is finite iff the remaining DISJOINT-source
cross sum BETWEEN distinct clock/count components is finite. Neither
direction of its finiteness/divergence is established. Actual-gradient
pairing and infinite-cutoff ordinary-integer sampling remain separate
gaps. The original first-endpoint K*_0 is not relabeled silently.

VERIFICATION:
Final record passed 2026-10-14T10:35:33.279231+00:00.
Sixteen fresh sequential builds took 17.845 seconds on pinned Lean
4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Thirteen
audited roots use standard axioms only, without admissions, warnings
or native computation. Forty-one source/artifact hashes were recorded
and reauthenticated. Prior lower-energy, ancestral-overlap and slope-tilt
records authenticated 34, 27 and 22 hashes. The complete analytic
proof is written, not kernel formalized; no external analytic input
was adopted.

Exact finite checks passed:
129 correction/age series pairs; 10,416 finite fair Green row values;
129 mixed-drift telescoping identities; 18,423 actual common-parity
paths and 99 block mean/occupation/mixed bounds; 39,936 actual
positive-gap continuation paths and 39 conditional restart budgets.
Fresh trees used 279,552 paths, with 5,717 independent suffix-age and
entropy decompositions, 96 conditional clock-tail checks, 72 fresh
mixed-drift checks and 24 entropy/age/clipping budget groups.
All-return trees used 69,888 paths through clocks 8,12,16, with
93,309 formal-minimum identities, 14,164 selected path visits and
18 capped mixed-drift checks. Image checks covered 2,545 fibres,
88 entire component bounds, 81 compatible nested-source pairs,
1,113 positive independent pair products and two exact three-way
energy decompositions. Logarithms use precision 2^40 and powers
2^48 with outward rational bounds. No float decides a check.
Unfinished paths remain unfinished.

At H=16 there are 2,552 lower-return columns in 58 components,
including 1,066 common-parity columns omitted by the previous note.
Exact finite values:
  all-return minimum cost = 1889028813/4294967296,
  common-parity minimum cost = 235923385/1073741824,
  chosen endpoint augmented cost = 178610703/536870912,
  individual column diagonal = 461042127/4294967296,
  sum entire component norms squared = 465484653/4294967296,
  within-component cross energy = 2221263/2147483648,
  nested-source cross energy = 617805/536870912,
  disjoint-source cross-component energy = 368521587/1073741824,
  full truncated squared norm = 1944513441/4294967296.
Cross terms include their factor two. No limiting norm is inferred.

NEXT ACTION:
The common-parity omission is now closed for the lower coefficient
and component-energy argument. Study the remaining disjoint-source
cross-component sum, or retain its correlation with actual future
gradients in a direct transport estimate. Do not promote summability
of separate component squared norms to the squared norm of their sum.

All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes were used. Preserve the user's
concurrent index and changes. The unbounded Collatz goal remains active.

## 2026-10-14: joint total clocks and full lower-image powers below 4/3

The preceding goal turn is classified as progress after authenticating
its 41 source/artifact hashes. This turn is progress: the new WRITTEN
argument handles all lower-image overlap terms in subcritical power
norms. It does not prove full L2, Q, escape exclusion, exclusion of
additional cycles, or Collatz. No live process needed resumption.

Files:
  docs/LOWER-RETURN-CLOCK-MOMENTS.md
  lean/LowerReturnClockMoments.lean
  verify_lower_return_clock_moments.py
  results/lower-return-clock-moments/verification.json
  results/lower-return-clock-moments/replay.json and seventeen build logs.
README and ATTEMPT link the new result and reproduction command.
The preceding authenticated proof sources and records are unchanged.

CLOCK/LOG OCCUPATION:
The existing measure on all nonfused returns has clock tail
O((1+log H)/sqrt(H)) and all separation powers below one. Holder
therefore gives finite integrals of (1+S)^u ell(D)^r for EVERY
u<1/2 and every finite r>=0. No clock/separation independence is used.
Group starts are a subset of these returns plus time zero.

ONE GROUP'S DURATION:
For 0<q<1/2 the previous conditional fast tail yields
  E[b_F tau^q]<=F_q
    =(5/4)2^q+107*2^(2q)/(1-2^(q-1/2)).
The old slope-clock and clipped-clock estimates yield
  E[P' tau^q]<=(27/2)P+F_q+179D^(3/4)
at any odd-separation departure. The group duration is G=v+tau,
v=v_2(D), with incoming L=ell(D). Combine subadditivity, the common
block means and the old grouped minimum drift to obtain
  E[Pnext G^q]<=PL/2+(27/2)P+608D^(3/4)+F_q.
The constant 608 is 392+10+27+179. Fusion may be included before
dropping its nonnegative cost in the killed next state.

TOTAL CLOCKS:
Put R_j=E[P_j^g (1+T_j)^q; group j exists], where T_j is the TOTAL
group-start clock, not its age. Then
  R_(j+1)<=R_j/2
    +(49/8) E[L_j(1+T_j)^q]+(5/4) E[(1+T_j)^q]
    +(1/2) E[P_j^g L_j]+(27/2) E[P_j^g]
    +608 E[(D_j^g)^(3/4)]+F_q Pr(group j exists).
Every forcing sum is finite by the clock/log occupation and the
preceding coefficient/mixed budgets. Finite telescoping proves
  sum_j E[P_j^g (1+T_j)^q]<infinity, q<1/2.
This statement includes the coefficient power ONE at group starts.

At a common-parity step h<=v, concavity gives
E P_h^theta<=P^theta+h^theta, for 0<theta<1. The complete block
cost is at most
  L P^theta(1+T)^q + P^theta L^(q+1)
    +L^(theta+1)(1+T)^q+L^(q+theta+1).
Holder bounds the P terms using the preceding first moment and
the finite clock/log occupations, e.g.
  integral P^theta(1+T)^q L^r
   <=(integral P(1+T)^q)^theta
     (integral (1+T)^q L^(r/(1-theta)))^(1-theta).
This proves the ALL-return joint moment
  E sum_(1<=j<N) P_j^theta(1+S_j)^q<infinity
  for theta<1, q<1/2.
Do NOT claim theta=1 with positive q for all returns; restoring
the common blocks at that endpoint still needs another mixed moment.

FULL LOWER-IMAGE DENSITIES:
For p=1+alpha<4/3, the selected-endpoint fibre bound gives
  ||kappa_low_(t,a)||_p^p<=p sum_(i at t,a) 2^-t P_i^alpha.
The new kernel inequalities P<=C_first and equality of the chosen
endpoint count allow the old binomial exceptional-count estimate:
atypical density power is O(t^(17alpha-8)), with summable Lp norms.

A dyadic typical-clock block has O(H^(3/2) sqrt(log H)) components.
Choose 3alpha/2<q<1/2 and use the new joint moment. The full block
power norm, keeping all cross terms, is
  O(H^(3alpha/2-q) (1+log H)^(alpha/2)).
Minkowski and monotone convergence give
  K_low,0 in Lp for 1<=p<4/3.
Separation-weight interpolation with any integrable K_low,gamma,
gamma<1, gives
  K_low,beta in Lp for beta<1, p<4/(3+beta).
For beta>=1 its L1 mass is infinite by the existing first separation
moment, independent of the chosen endpoint label.

The unweighted Lp tail has every rate
  ||K_low,0-K_low,0,H||_p=O(H^-delta),
  0<delta<(4-3p)/(2p), 1<p<4/3.
Finite integer power means retain factor 1+3^H/M. This does NOT
permit an infinite cutoff on a fixed integer interval. The new norm
is for the LOWER-endpoint density, not the original first-endpoint
K*. A suitable unweighted complementary gradient power above FOUR
could now suffice, but the actual-gradient and arithmetic sampling
estimates are still absent.

VERIFICATION:
Final record passed 2026-10-14T10:54:47.136056+00:00.
Seventeen fresh sequential builds took 12.679 seconds on pinned Lean
4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Seven new
arithmetic roots use standard axioms only; no warnings, admissions
or native computation. Forty-five hashes record the new proof and
finite artifacts. Prior all-return lower, slope-tilt, occupation and
affine-budget records authenticated 41, 22, 29 and 28 hashes.
All infinite probability and power norm arguments remain WRITTEN.
No external analytic theorem was adopted.

Exact finite checks passed:
2,795 rational exponent/rate windows; 384 dyadic fast-clock partial
sums; 195 total-clock telescoping identities; 256 exact binomial
exception bounds; 24 complete common-word mean checks and 288
common-block fractional clock bounds.
The actual trees use 69,888 paths through clocks 8,12,16, retaining
40,295 unfinished paths at the largest cap. They check 93,309
minimum/first-coefficient identities, 63 group-duration budgets and
54 total-clock drift bounds. Image checks cover 264 entire fractional
component bounds, six independently enumerated whole-period power
norms, twelve integer-interval comparisons, 27 joint moment sums and
18 full dyadic component-sum bounds. Power precision is 2^48,
logarithm precision 2^40, all with outward rational bounds. No float
decides a check.

At H=16 the same 2,552 even-source lower-return columns give the
following enclosures for the FULL pth power integral, with denominator
2^32:
  p=9/8:   [927061695, 927061696]/2^32,
  p=5/4:   [978772778, 978772779]/2^32,
  p=13/10: [1004891881,1004891882]/2^32.
These are finite quantities, not estimates of the infinite norm.

EXPLORATION / NEXT ACTION:
A temporary native C++ census at /tmp/collatz_lower_overlap.cpp matched
the independently checked H=16 squared-energy decomposition, and ran
through H=28. That deeper exploratory result has 8,237,115 columns,
full squared norm 110317192810534872/72057594037927936, and lower
coefficient cost 68353195546900554/72057594037927936. It was not
independently replayed at H=28 and is not a kernel or asymptotic result.
The finite growth establishes neither boundedness nor divergence.
All scout processes are terminal.

Use the improved full subcritical norm when investigating actual
gradient pairing, while retaining the lower-endpoint and finite-integer
sampling conventions. A full L2 bound, its remaining disjoint-source
cross-component sum, and both parts of Collatz remain open. No need
to repeat the preceding component-budget or common-parity arguments.

No agents, installations, credentials, staging, commits or other Git
writes were used. Preserve the user's concurrent index and changes.
The full unbounded Collatz goal remains active.


## 2026-10-14: known-basin nonfusion traces are infinite at one and two

The user resumed after an accidental interruption. No live process needed
resumption. The preceding lower-clock result and all 45 of its recorded
hashes were authenticated. This turn records an obstruction to one larger
integer majorant, not a solution of the actual-gradient or Collatz gaps.

Files:
  docs/KNOWN-BASIN-NONFUSION-TRACE.md
  lean/KnownBasinNonfusionTrace.lean
  verify_known_basin_nonfusion_trace.py
  results/known-basin-nonfusion-trace/verification.json
  results/known-basin-nonfusion-trace/replay.json and eight build logs.
README and ATTEMPT link the result and reproduction command. Earlier
verified research documents and their records were left unchanged.

KNOWN-BASIN DEFECTS:
Let B be the basin of one and D={n in B: the pair (2n,2n+1) never
balanced-fuses}. The second endpoint need not be known to converge.
The WRITTEN strengthening is sum_(n in D) 1/n=infinity. This cannot be
inferred just by restricting the old divergent defect sum to a subset.

For uniform x in [1,2), mark an odd binary edge whose parent n_k is in D.
Its probability is d_k/2, where d_k is the D fraction on [2^k,2^(k+1)).
On the set S of paths with finitely many marked edges, any later known-
basin visit starts an infinite balanced refinement chain. The new kernel
unmarked_known_chain verifies the finite implication without presupposing
the odd child's convergence. The old fixed-root polynomial bound makes
such infinite chains a null set. Hence the known-basin indicators tend
to zero almost everywhere on S, giving limsup q_k<=Pr(infinitely many
marked edges). External PLD at one gives limsup q_k>=delta>0. Borel--
Cantelli therefore gives sum d_k=infinity, and the band bound
sum_(n in D, 2^k<=n<2^(k+1))1/n>=d_k/2 gives the harmonic divergence.
No independence, full Collatz, natural density, or passage mixing is used.

INTEGER GREEN SUBSERIES:
Before first arrival at one, the path has distinct odd inputs. The local
WRITTEN reciprocal packing bound gives sum 1/u<=8192, so its first-hit
weight satisfies c0=exp(-8192/3)<=w_1(n)<=1 uniformly on B.
For n in D, source m=2n is convergent and never balanced-fuses with m+1.
Its first coefficient at one is w_1(n)/(2n). Subsequent visits occur
every two shortcut steps with coefficient ratio 3/4. Thus its COMPLETE
contribution at one is 2 w_1(n)/n, and at two it is 4 w_1(n)/n.
Nonnegative summation proves that both restricted subseries are infinite.
Consequently Z_H(1), Z_H(2) -> infinity, even on these convergent even
sources. These Z are ALL-clock nonfusion inverse traces, not K* or K_low.
The existing O_a(sqrt H) upper bound still holds, hence Z_H(a)/H->0 at
these targets. Discounts sigma>1/2 make their per-clock series finite;
no result is claimed for 0<sigma<=1/2 or for a lower growth rate in H.

Do not infer divergence of either selected equal-count return density
from divergence of a larger majorant. Finiteness of K*_0(n), K_low,0(n),
the required actual-gradient norms and sampling estimates, Q, escape,
other-cycle exclusion, and Collatz remain unresolved. The new result
rules out proving undiscounted finiteness by first dropping the equal-
count restriction and bounding all nonfused clocks at those targets.

VERIFICATION:
Passed 2026-10-14T11:23:30.762339+00:00. Eight fresh sequential builds
on pinned Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
took 6.224 seconds. Eight new roots have standard axioms only, with no
warnings, admissions or native computation. The new record has 31 hashes.
Prior records authenticated 22 (dyadic defects), 15 (weighted dissipation),
14 (harmonic trace), 24 (annulus time), and 45 (lower clock moments).

Finite exact counts:
  208385 first-arrival links,
  131072 certified sources and first-hit weights,
  2054 independent first-arrival replays,
  5380352 independently followed paired steps,
  65535 grade-vs-paired-trajectory classifications,
  131070 full future source Green identities,
  16 harmonic band lower bounds and eight exact harmonic cross-checks,
  142799 inverse source/forward/mask checks through clock 32,
  18 exhaustive small inverse-layer cross-checks,
  129 independently summed finite geometric identities.
There are 26806 defective parents among 1<=n<65536, with both endpoints
in the known basin in this finite census. The complete target-one Green
contribution from these finite sources is about 8.673416892 (display only;
the record stores its exact dyadic fraction), and target two is twice
that. No asymptotic inference is based on these numbers.
Exact full inverse trace values at H=32:
  Z_32(1)=17448416503/1073741824,
  even-source Z_32(1)=13221224439/2147483648,
  Z_32(2)=16652118755/536870912,
  even-source Z_32(2)=53772161509/4294967296.
Harmonic enclosures use denominator 2^80. All verification decisions are
integer/rational; finite source traces use exact geometric cycle tails.

EXTERNAL REPLAY RETENTION ISSUE:
The old validate_external function in verify_dyadic_coalescence_defects.py
now fails because all 389 temporary external .lean sources and the root
lake-manifest.json are missing under /private/tmp/collatz-density-audit/
assembled. All 389 previously built .olean objects and all repository
build logs remain. The new verifier freshly authenticates those object
and log hashes, checks all 389 recorded source hashes against the retained
archive-authentication inventory, and checks its recorded manifest hash.
It explicitly records zero freshly authenticated live project sources,
389 missing source files, and no new external build. The historical
completed replay remains the external input; do not describe this turn
as a new external source replay. The old verifier was not modified, to
preserve its recorded provenance and dependent hashes. Reconstructing a
fresh external source tree would require the original authenticated
archives (the old temporary ZIP files are also absent).

NEXT:
Retain the equal-count selection in any integer-trace estimate, or keep
a time discount. The stronger lower-return Haar p<4/3 norm is unchanged.
The larger all-clock integer majorant cannot be made finite at 1 or 2.
The previous gradient scouts already ran through level 21; repeating them
would add no certificate. Actual forward gradients remain a separate
open target, and the new obstruction supplies no uniform power bound.

All jobs are terminal. No agents, installations, credentials, staging,
commits or other Git writes were used. Preserve concurrent user changes.


## 2026-10-14: conditional power obstruction from remaining arrival clocks

The preceding goal turn was progress: its known-basin nonfusion trace
result and all 31 hashes were authenticated. The goal is active again
in the goal tool. This turn is progress: a written conditional theorem
rules out a broad uniform-gradient ingredient under full convergence.
It does NOT prove either full Collatz or a counterexample. All earlier
selected-density theorems and their scopes are unchanged.

Files:
  docs/CONDITIONAL-GRADIENT-POWER-OBSTRUCTION.md
  lean/GradientClockObstruction.lean
  verify_gradient_clock_obstruction.py
  results/gradient-clock-obstruction/verification.json
  results/gradient-clock-obstruction/replay.json and seven build logs.
README and ATTEMPT link the result and reproduction command. Prior
verified source documents and records were not rewritten.

CONDITIONAL THEOREM:
Assume EVERY positive integer reaches one. At M=2^k, M<=n<2M, define
  G_k(n)=sum_(s>=0)[M f_(k+s)(n)-3M f_(k+s)(3n+2)]^2.
This is the unhalved cell energy from the annulus-time note. For every
p>1 there are c_p>0 and K0 such that
  sum_(k<K) mean G_k^p >= c_p K^((p+1)/2), K>=K0.
Therefore sup_k mean G_k^p=infinity. The maximum Lp norm through K
is at least c_p^(1/p) K^((p-1)/(2p)); this is not an every-level rate.
The analytic theorem is WRITTEN, and its universal-convergence premise
is NOT established by the finite checks. No external density theorem
is used in the new proof.

ARRIVAL CLOCKS:
Let tau(n) be the first shortcut arrival at one and T_k(n)=tau(n)-k.
On a complete binary source band, tau>=k and U^k(n)>=3^(a_k(n))>=2^a,
so tau(n)>=k+a_k(n). The exact band mean of a_k is k/2. Consequently
F_k=mean T_k>=k/2. These lower-clock and parity-mass facts have new
kernel proofs; they are not an assumed stopping-time asymptotic law.

Even children preserve T. For the odd child put
  Delta_k(n)=tau(2n+1)-tau(n)-1.
The exact mean identity is
  2 F_K=sum_(k<K) mean Delta_k, F_0=0.
Individual Delta may have either sign. If (2n,2n+1) has balanced-fused
by physical clock k+1, neither first arrival can precede that clock,
so their first-arrival times agree and Delta=0. Their normalized weight
profiles also agree for every future offset, so G=0 on that same set.

The even residue mask on this actual band has fraction eta_k bounded
by 28 C_star/sqrt(k+1), with C_star=540*2^5180 from the improved local
mean cycle budget. Hence Q_K=sum eta_k<=A sqrt K, A=56 C_star.
No fair bits are assumed beyond the source sampling depth k+1.
Holder on the disjoint union of these finite supports immediately gives
  sum_(k<K) mean |Delta_k|^p >= (2F_K)^p/Q_K^(p-1)
                              >=A^(1-p)K^((p+1)/2).
This conditional clock-increment result does not require packing.

FROM CLOCKS TO ACTUAL PROFILES:
The local written simple-path packing bound gives a uniform first-hit
weight floor c=exp(-8192/3). Normalized child profiles are at least c/2
through their remaining first-arrival clock, then decay by 3/4 every
two steps on the known cycle. Choose J with (3/4)^J<=c/4 and set
R=2J, C=16/c^2. Between the earlier arrival plus R and the later arrival
there are (|Delta|-R)_+ clocks with squared gap at least c^2/16. Thus
  |Delta_k| <= R 1_(nonfused prefix) + C G_k.
Together with the mean identity this gives
  K <= R Q_K + C sum_(k<K) mean G_k.
For K>=4R^2A^2, the last sum is at least K/(2C). Holder on the support
of G gives the stated theorem with c_p=(2C)^(-p) A^(1-p).

This applies also to the BROADER adjacent field on a whole dyadic band:
  mathcalG_j(m)=sum_(t>=j)[2^j(f_t(m)-f_t(m+1))]^2.
Exactly mathcalG_(k+1)(2n)=G_k(n); its full mean is at least half the
even-source mean. Thus uniform full-interval accumulated-gradient powers
above one are incompatible with universal convergence. This does not
prove an unconditional divergence result or produce a counterexample.
It does not decide a norm on a particular returned progression, a
pairing weighted by the actual return density, or reversed negative
terms alone. Uniform first moments T_k=mean G_k/2 and bounded fixed-
offset E_s remain possible. Q and both parts of Collatz remain open.

FINITE VERIFICATION:
Final record passed 2026-10-14T11:56:15.261510+00:00. Seven fresh sequential builds
took 3.881 seconds on Lean 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Twelve new roots use standard
axioms only, without warnings, admissions, or native computation.
The record has 30 hashes. Prior hash counts: finite-path-packing 12, count-return-clock 11, return-correction-moments 21, annulus-time-budgets 24, known-basin-nonfusion-trace 31.

Exact finite work certifies first arrivals for 65536 sources, using
104145 cached trajectory links and 2053 independent full replays. All
these finite first-hit weights are at least 3/4; the observed minimum
is exactly 1840049047529878113/2305843009213693952. This finite floor
is NOT substituted for c in the infinite theorem.

Checks include 65535 remaining-clock lower bounds, 32767 actual-band
versus even-residue masks, 17392 fused edges with equal arrival clocks,
16 exact parity/arrival means, and 15 mean-clock telescoping identities.
For 553 selected cells, the full future energy was recomputed with
23996 pre-tail terms and 2212 exact cycle-tail ratio checks. Their
arrival windows contain 7192 independently evaluated profile terms.
With the finite floor 3/4, the exact bound checked is
  G_k >= (9/256)(|Delta_k|-12)_+,
  |Delta_k| <=12 1_E+(256/9)G_k.

Previously certified ALL-cell energy moments on levels 0..14 were
reauthenticated and reused, not recomputed for every cell. Seventy-five
finite clock-increment Holder bounds and 75 finite energy-moment lower
bounds passed for p=1,2,4,8,12. Seven of the finite energy lower bounds'
clock margins are nonzero (K=9..15). At K=15:
  F_K=480101/8192,
  Q_K=145077/16384,
  2F_K-12Q_K=22435/2048,
  sum mean |Delta_k|^2=19991031/2048,
  its clock-derived lower bound=230496970201/148558848.
All decisions use integer/rational arithmetic. Neither this finite
census nor its finite 3/4 weight floor establishes universal convergence.

EXPLORATION AND NEXT DIRECTION:
A terminal in-memory inverse-tree scout retained equal-count selection
at target one through clock 38. Its displayed truncated values were
about 0.166187715 for the first endpoint and 1.194213709 for the lower
endpoint. No new independent certificate or asymptotic inference was
made from these exploratory values. The selected integer traces remain
open; this scout does not show convergence or divergence of their sums.

The actual-profile clock identity produced a stronger route distinction:
when using lower-image Lp bounds, do not assume a uniform broad full-
interval accumulated-gradient power above one as an unconditional
lemma compatible with full Collatz. Keep return restrictions, signs,
clock aggregation or correlations. The time-summed reversed negative
budget R_k, its weaker local Cesaro criterion Q, and density-adapted
pairings remain possible targets. The conditional theorem does not
control those quantities or rule them out.

The earlier external source-retention issue is unchanged. This new
verifier uses no external validation routine or external analytic theorem;
its first-arrival memoization helper is a finite local computation only.
All jobs are terminal. No agents, installations, credentials, staging,
commits or other Git writes were used. Preserve concurrent user changes.
The full Collatz goal remains active and unresolved.

## 2026-10-14: signed arrival windows isolate upward growth and reversed costs

The user resumed after an accidental interruption. The last completed
milestone was the conditional gradient-power obstruction; its 30 hashes
were reauthenticated. The interrupted exploration had not produced a new
artifact or left a live job. This turn is progress: the written argument
now locates the forced power growth on the upward side and decomposes
the distinct reversed-negative cost. Collatz remains unresolved and the
goal stays active. No general reverse budget has been proved.

Files:
  docs/SIGNED-ARRIVAL-WINDOWS.md
  lean/SignedArrivalWindows.lean
  verify_signed_arrival_windows.py
  results/signed-arrival-windows/verification.json
  results/signed-arrival-windows/replay.json and eight build logs.
README and ATTEMPT link the result and reproduction command. Previously
verified source documents and verification records were not changed.

ORIENTED WINDOWS:
At M=2^k and M<=n<2M, set q=3n+2 and keep
  A_s=M f_(k+s)(n), B_s=3M f_(k+s)(q).
Let R_s flag a historical count reversal a_t(n)>1+a_t(q). Define
  G_k^+=sum_s(B_s-A_s)_+^2,
  G_k^-=sum_s(A_s-B_s)_+^2,
  J_k=sum_s R_s A_s(A_s-B_s)_+.
The previous G_k=G_k^++G_k^- and mathcal R_k=mean J_k/2.
For a pair known to reach one, alpha=tau(n)-k, beta=tau(q)-k,
Delta=beta-alpha=tau(2n+1)-tau(n)-1, and D_+=Delta_+, D_-=(-Delta)_+.
Both clocks are nonnegative. Off the same prefix nonfusion set E_k,
all these costs and delays vanish.

With c=exp(-8192/3) from local written simple-path packing, choose
J so (3/4)^J<=c/4 and put R=2J. In the window from the early arrival
plus R to the late arrival the later profile is >=c/2 and the earlier
one <=c/4. When the parent is later, its endpoint X>=2 while the
child endpoint Y is 1 or 2. If a<=b+1, then A/B=3^(a-b-1)Y/X<=1,
contradicting the downward gap. The CURRENT count order is reversed;
therefore so is the historical flag, without an extra hypothesis.
The written window bounds are
  G_k^+ >= c^2/16 (D_+-R)_+,
  G_k^- >= c^2/16 (D_--R)_+,
  J_k >= c^2/8 (D_--R)_+,
  D_+ <= R 1_E +16/c^2 G_k^+,
  D_- <= R 1_E +8/c^2 J_k.
These are lower drift bounds from delays, NOT upper drift estimates.

CONDITIONAL UPWARD POWER GROWTH:
Assume EVERY positive integer reaches one. The exact clock identity is
  sum_(k<K) mean D_+ = 2F_K+sum_(k<K) mean D_- >= K.
The old nonfusion mass Q_K<=A sqrt K, A=56 C_star, is unchanged.
With C=16/c^2 and K>=4R^2A^2, the upward window alone gives
  sum_(k<K) mean G_k^+ >= K/(2C),
  sum_(k<K) mean (G_k^+)^p
    >=(2C)^(-p)A^(1-p)K^((p+1)/2), p>1.
Thus the preceding conditional obstruction is already carried by the
UPWARD accumulated squared gradients. The signed clock identity supplies
no analogous lower growth for D_-. No boundedness or unboundedness of
the downward powers or reversed budgets on all bands is established.
The universal hypothesis is never inferred from the finite replay.

WHAT THE ARRIVAL CLOCKS MISS:
Let H_k be the reversed-negative cost before min(alpha,beta). The
reversed cost before the parent's arrival consists of H_k followed
by at most D_- terms, each <=1. From the parent's first arrival onward,
the exact known-cycle square sum is 25 A_alpha^2/7<=25/7. Therefore
  J_k <= H_k+D_-+(25/7)1_E,
  H_k+D_- <= (1+8/c^2)J_k+R 1_E.
On convergent bands, uniform first-moment bounds for J and H+D_- are
equivalent up to fixed constants. Neither is proved on all bands;
these arrival clocks are not defined for an unknown nonconvergent pair.

The exact witness n=823, k=9, q=2471 has tau(n)=tau(q)=86 and
  D_+=D_-=0,
  J_9(823)=H_9(823)=6289513358589/491370708992000>0.
Hence J<=C D_- is false for every multiplier C. This does not refute
a charge with an additive constant or an averaged bound. The full
finite census finds 321 equal-arrival cells with positive reversed
cost in levels 0..14, all at levels 9 and above.

VERIFICATION:
Final record passed 2026-10-14T12:34:25.994528+00:00. Eight sequential
fresh builds took 3.748 seconds on Lean 4.33.1, compiler commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Eleven new roots have only
standard axioms, with no admissions, warnings or native computation.
They check odd arrival transfer, cycle continuation, prearrival
endpoint size, current reversal, window arithmetic, partition,
denominator-cleared negative product and positive clock accounting.
The real profiles, packing, geometric limits, Holder and conditional
infinite power theorem remain written.

The record has 34 hashes. Revalidated prior hash counts: gradient-clock
obstruction 30, annulus-time-budgets 24, finite-path-packing 12,
count-return-clock 11, return-correction-moments 21. No external
analytic theorem, validation routine or external rebuild is used.

Exact finite checks covered all 32767 parent pairs in levels 0..14,
using the 65536-source first-arrival memo (104145 links, 2053 independent
full replays). Every pair was followed independently, including both
actual first arrivals and the known cycle. The pair first-hit floors
were checked 65534 times, all >=3/4. This is a finite floor only.
The finite constants are R=12, G^+>=9/256(D_+-12)_+,
G^->=9/256(D_--12)_+, J>=9/128(D_--12)_+.

The replay evaluated 2139918 pre-tail signed cost terms, certified
393204 cycle-tail ratios, checked 163835 pointwise window bounds and
32767 prearrival partitions/tail bounds. It checked 289075 upward
window terms and 99796 negative window terms with CURRENT count
reversal. Seven independent exact rational whole-cost sums agree with
the older complete_pair implementation. Fifteen clock-band comparisons
and 30 old annulus enclosure comparisons passed. All decisions use
integers or fractions, including 75 upward Holder bounds; nine prefixes
have a nonzero positive-clock margin.

At K=15 the exact cumulative statistics are
  Q_K=145077/16384,
  sum mean D_+=40787/256,
  sum mean D_-=172491/4096,
  sum mean D_+-12Q_K=217361/4096.
The resulting lower bound on sum mean (G_k^+)^2 is
1275636716667/3245317554176. These are finite checks only.
For orientation, at level 14 the DISPLAY means are approximately
G^+=4.622117, G^-=1.671791, J=1.926736, H=0.053462,
the middle late-parent cost=1.700410 and the post-parent-arrival
cost=0.172865. The mean negative advance is exactly 18955/4096.
No asymptotic inference is made from these displays.

NEXT DIRECTION:
The conditional obstruction now explicitly concerns the upward sign.
A useful reversed estimate must bound the pre-arrival overlap cost
and negative arrival advances together, or bypass arrival clocks and
control the actual reversed integrand. A negative-delay bound alone
does not pay for the equal-arrival witness. Conversely, the large
upward power theorem does not rule out the desired reversed bound.
The small finite H means do not prove a uniform H estimate. Avoid
assuming new fair bits after the finite source sampling depth or
transferring Haar image bounds to infinite-cutoff integer samples.

A brief targeted web search for adjacent stopping-time correlation
results supplied no lemma adopted in this turn. It is not an exhaustive
literature audit or a claim that no relevant theorem exists.
All processes are terminal. No agents, installations, credentials,
staging, commits or other Git writes were used. Preserve concurrent
user changes. Q, escape and additional cycles remain open.

