# Collatz project memory — archive part 8 of 8 (2026-11-21)

Archived verbatim from MEMORY.md on 2026-11-21 when the file was split
for size. Contents: previous 2026-11-21 milestones from fair record transfer back through tilt singularity, scale mixing, height transport, stationary odd-record law, successive records, waiting laws, correction tails, fixed-total energy, uniform power tail and first-passage distortion.
Original MEMORY.md lines 410-1889.

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_7.md](MEMORY_7.md). Newer part: [MEMORY.md](MEMORY.md) (current).

---

2026-11-21 PREVIOUS MILESTONE: FAIR RECORD TRANSFER AND CENTRAL MASS

New artifacts:
- docs/RECORD-FAIR-TRANSFER.md
- lean/RecordFairTransfer.lean
- verify_record_fair_transfer.py
- results/record-fair-transfer/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

FAIR ATOM BOUND WITHOUT MIXING:
Use fair positive gaps Pr(a)=2^-a, outermost-first A_j,L_j,C_j,
R_n={all L_j<1}, and actual canonical terminal odd-record event
E_n contained in R_n. n counts letters. r=35/36 is the old
rational multiplier envelope rate. For fixed n,total t, numerator
injection and C_n<=n/3 give
  Pr(Y=y,R_n,A_n=t)<=2^-t+n/(3*3^n).
Sum from h_n=min{t:3^n<2^t} through4n:
  Pr(Y=y,R_n,A_n<=4n)<=(2+4n^2/3)*3^-n.
Since E(4/3)^a=2, Pr(A_n>4n)<=(81/128)^n. For a set of
endpoints multiply the atom bound by its size, adding this tail ONCE.
Numerator/rank arithmetic is KERNEL; counting/probability is WRITTEN.

ACTUAL RECORD COMPARISON AND FULL-DEPTH FAIR APPROXIMATION:
The existing sufficient margin is R_n,Y>2n3^s,L_j<=1/2 forj>s.
Pr(exists j>s:L_j>1/2)<=72r^s. Thus
  Pr(R_n minus E_n)<=epsilon(n,s)
   =(n3^s+1)*(2+4n^2/3)*3^-n+(81/128)^n+72r^s.
At central total2n, p_n=4^-n binom(2n-1,n-1)>=1/(4n), so
  Pr(R_n minus E_n | A_n=2n)<=chi(n,s)
   =4n*[(n3^s+1)*(4^-n+n/(3*3^n))+72r^s].
These require neither the old uniform Lp density bounds nor (J).

For every n>=36,b=floor(n/36),s=35b, kernel budgets imply
  epsilon<=2(n+1)^3*(3/8)^b,
  chi<=4(n+1)^3*(3/8)^b.
The key constants are r^35<3/8, (81/128)^36<3/8,
3^35/4^36<3/8, and1/3<3/8. The all-three gap word proves the
fair actual event positive for every n. Let mu_n=law(Y|E_n), and
sigma=law(F_infinity|R_infinity), the stationary record law. Since
q_infinity>1/4, nested conditioning gives
  TV(mu_n,sigma mod3^n)<=4*(epsilon+36r^n)
    <=12(n+1)^3*(3/8)^floor(n/36), n>=36.
At n4608 this is<2^-128; the central event discrepancy also is.
The large population is NOT ENUMERATED. The complete probability
theorems are written, with kernel constants. This compares with
sigma's OWN projection, not its uniform lift from a coarse depth.
The source cutoff varies with the word, not a fixed uniform interval.

FIRST COEFFICIENT EXIT AND CENTRAL LIKELIHOOD:
T=first j with L_j>1. At a finite exit a_T=1 and
A_T=H_T=floor(T*log_2(3)). Kernel proof: with p=3^(j-1)<=q=2^Aprev,
2^a q<=3p forces a1, then2^A<3^j<2^(A+1).
Let b_j count exit words and u_j=b_j*2^-H_j. Then
  q_infinity=1-sum u_j, 0<=u_j<=r^j.
Surviving composition counts c_j(t)=1_(t>H_j)*sum_(v<t)c_(j-1)(v)
give b_j by summing the discarded counts; all are at total H_j.
A separate binary-prefix recurrence stops first when3^j>2^t.
Both recurrences agree through j2048, shortcut clock3246.

For a prefix of length j<n,total s, its conditional/fair weight
ratio under A_n=2n is
  R(n;j,s)=2^s binom(2n-s-1,n-j-1)/binom(2n-1,n-1)
   =prod_(i1..j)(1-i/n)*prod_(i0..s-j-1)(1-i/n)
       /prod_(i1..s)(1-i/(2n)).
Put D=s-2j, h(j,s)=(2j+3D-D^2)/4. For j<=s<=2j,n>=16j^2,
  |R(n;j,s)-1-h(j,s)/n|<=8j^4/n^2.
WRITTEN proof: log remainder<=4j^3/n^2, |h|<=j^2,
|log R|<=2j^2/n<=1/8; exponential remainder<=3j^4/n^2.
Kernel checks the linear polynomial coefficient and finite weighted
martingale identity for h, using increments of mean0, variance2.
No imported local limit theorem or unbounded optional stopping.

THE FIRST-ORDER CENTRAL MASS CORRECTION:
Let d_j=2j-H_j and
  c=sum_j u_j*(d_j^2+3d_j-2j)/4 = -sum_j u_j*h(j,H_j).
All terms are nonnegative. 3^5<2^8 gives2j<5d_j. Forj>=3,d_j>=2
and d_j^2+3d_j>=5d_j>2j; j1 has h=-1/2 andj2 h=0. Thusc>=1/4.
The exact central record probability is
  q_n_cen=1-sum_(j<n) b_j*binom(2n-H_j-1,n-j-1)/binom(2n-1,n-1).
There is no exit at j=n when total2n. Set M4=sum j^4 u_j<15080.
For1<=M<n,16M^2<=n,
  |q_n_cen-q_infinity-c/n| <=8M4/n^2+36(4n+1)r^(M+1)
     +r^(M+1)/n*[36(M+1)^2+2520(M+1)+89460].
Take M=floor(sqrt(n)/4) to obtain O(n^-2). Central actual/coefficient
discrepancy is exponential, so the SAME expansion holds for
  Pr(E_n | A_n=2n)=q_infinity+c/n+O(n^-2).
Fair Pr(E_n)=q_infinity+O(n^3*(3/8)^floor(n/36)). The record
event probabilities differ at order1/n BEFORE normalization.
DO NOT infer a lower TV bound between the two record-conditioned
endpoint laws merely from this mass difference.

CERTIFIED WRITTEN ENCLOSURES FROM EXACT PYTHON + TAILS:
  .2863153965300013<q_infinity<.2863153965300015,
  .6789045671350545<c<.6789045671350547,
  M4<15080 (partial about15079.726128955623).
At N2048, q tail<=36r^(N+1),about3.0754e-24;
c tail<=r^(N+1)*[36(N+1)^2+2520(N+1)+89460],about1.3361e-17.
Exact geometric moments sum k^ell*r^k,ell0..4, are
36,1260,89460,9526860,1352724660. Kernel checks their recurrences;
the infinite-series identification and remainder assembly are WRITTEN.
The fourth-moment tail is about5.8112e-11. Separate arithmetic also
makes (17) informative at n2^26,M2048: remainder<2^-35 for
the COEFFICIENT record probability; that population is not enumerated.

VERIFICATION passed2026-11-21T04:31:43.823375+00:00:
- 19 new kernel roots,3 reused injection/rank/margin roots audited.
  Four fresh sequential modules through RecordFairTransfer,8.376s;
  standard axioms only,no native evaluation; Lean4.33.1 compiler
  819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 2048 independent gap/binary first-exit matches through clock3246.
- Direct central surviving counts match first-exit decomposition for
  every n1..256; ten larger exact probabilities through n2048 are
  finite illustrations, not evidence substituting for the expansion.
- 573 rational likelihood remainder checks,69 independent binomial
  ratio matches,192 finite weighted martingale identities.
- 65535 positive words of total<=16,20130 actual records,
  12709 fixed-total atom cells,155763 margins. Canonical actual
  trajectories are replayed, eight full central populations included.
- Authenticated70 parent manifest entries; new manifest18.
- Reproduce: python3 verify_record_fair_transfer.py --threads 16

All this lane's jobs are terminal. No new external analytic input,
web research, agents, installations, credentials, staging or commits.
Preserved the concurrent power-saving files and Claude's new
FIRST-PASSAGE-COUNT work and handoff. Index entries SHA256 still
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
NEXT: the fair actual/coefficient comparison no longer needs a
mixing hypothesis, but uniform lifting of sigma and conditional
fine-digit control remain separate. Central record masses have an
intrinsic first-order bias; any sharper restart must retain it.
Neither the exponential population approximation nor this explicit
bias controls exceptional deterministic trajectories. The concurrent
first-passage count module now formalizes the finite counting input;
its probability/asymptotic parameter choices remain written.

2026-11-21 PREVIOUS MILESTONE: DESCENDING RECORD TILT SINGULARITY

New artifacts:
- docs/RECORD-TILT-SINGULARITY.md
- lean/RecordTiltSingularity.lean
- verify_record_tilt_singularity.py
- results/record-tilt-singularity/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

BIAS, POSITIVE RECORD MASS AND STATIONARITY (WRITTEN PROBABILITY):
Fix p=5/8,q=3/8, independent positive gaps Pr(a)=p*q^(a-1).
For outermost-first words of length n, let A_j be prefix total,
L_j=3^j/2^A_j,C_j=(1/3)*sum L_i,R_n={all L_j<1}.
E_n is the ACTUAL canonical terminal odd-record event for the
reversed chronological word, endpoint Y_w<2*3^n. E_n is a subset
of R_n. Here n counts letters; r below counts first-record blocks.
Kernel constants3^5<2^8 and2^24<5^5*3^8 give negative logarithmic
coefficient drift and an entropy deficit, respectively.

For theta=1/32,rho=9999/10000,
  E[(3*2^-a)^theta]=5*3^(1/32)/(8*2^(1/32)-3)<rho.
Kernel rational brackets, denominator10^12:
  3root<1034927767080/10^12, 2root>1021897148654/10^12.
The first gap a1=2 has mass15/64 and L1^theta<119/120.
Finite stopping of the nonnegative supermartingale, then a limit,
gives Pr(R_infinity)=q_infinity>1/512. Thus
  Pr(R_n minus R_infinity)<=10000*rho^(n+1),
  Pr(exists j>s:L_j>1/2)<=20000*rho^(s+1).
The stopping and geometric probability assembly is WRITTEN.

Maximum-split stationarity generalizes since p^K*q^(A-K) is
preserved by reversal. sigma_p=law(F_infinity | R_infinity) is
stationary for first-record affine maps with these block weights.
The weights sum to1 because Pr(K>j)<=rho^j. After m blocks every
initial residue modulo3^m is forgotten. Written renewal/Wald give
q_infinity=1/E_p K and E_p A=E_p K/p<infinity.

NEW POINTWISE ATOM BOUND AND ACTUAL-RECORD TRANSFER:
At fixed n,total t, numerator B=2^t C identifies the positive
word (reused KERNEL injection). In one residue fibre it has spacing
3^n and B<=n*2^t/3 on R_n. Therefore its count is at most
1+n*2^t/(3*3^n). Set h_n=min{t:3^n<2^t}. Summing its biased
weight for t>=h_n, using2q<1, gives the WRITTEN probability bound
  Pr(Y_w=y,R_n)
   <=(p/q)^n*[q^h_n/(1-q)+n*(2q)^h_n/(3*3^n*(1-2q))]
   <=(8/5+8n/3)*c0^n, c0=sqrt(75/512).
This is an UNNORMALIZED atom bound, not a bounded Haar density.

The reused KERNEL margin says R_n,Y>2n3^s,all late L_j<=1/2
imply E_n. Hence
  Pr(R_n minus E_n)<=eta(n,s)
    =(n3^s+1)*(8/5+8n/3)*c0^n+20000*rho^(s+1).
For n=2s>0,eta<4(n+1)^2*2^-s+20000*rho^(s+1), since
3c0^2=225/512<1/2. Thus the actual discrepancy is exponential,
without Tao or premise(J). For actual law mu_n^p=law(Y_w|E_n),
  TV(mu_n^p,sigma_p mod3^n)
    <=512*[eta(n,floor(n/2))+10000*rho^(n+1)]
when E_n has positive mass. Nested conditioning proves this.
The canonical source cutoff varies with the word; DO NOT call
this uniform sampling from a fixed positive integer interval.

EXPLICIT HAAR COVERS AND SINGULARITY:
For n=8b, let B_n contain all residues coded by length n and
total<=13b. Every such word has weight>=p^(8b)*q^(5b). Therefore
  Haar(B_n)<=beta^b,
  beta=2^39/(5^8*3^13)=549755813888/622782421875<9/10.
At z=40/39, E z^a=25/24; Markov gives
  Pr(A_n>13b)<=alpha^b,
  alpha=(25/24)^8/(40/39)^13
       =9199831362739684875/9223372036854775808<399/400.
Thus sigma_p(B_n)>=1-512alpha^b and
mu_n^p(B_n)>=1-alpha^b/Pr(E_n). Summable Haar cover masses and
summable sigma_p complements prove sigma_p is singular (WRITTEN).
The uniform lift of ANY law from depth m has Haar density<=3^m.
So its fine-lift TV is >=1-512alpha^b-3^m beta^b for sigma_p,
and >=1-alpha^b/Pr(E_n)-3^m beta^b for the actual law.
Both tend to1 for fixed m and even m=floor(b/16), since
3beta^16<9/16. All constant reductions are KERNEL checked.

EXPLICIT ACTUAL FINITE-PARAMETER THEOREM, NOT ENUMERATION:
At n=2^20=1048576,s=n/2,b=n/8=131072,m=n/128=8192,
kernel dyadic blocks give
  rho^256<39/40, (39/40)^64<1/4,
  (399/400)^256<8/15, (8/15)^16<2^-14,
  3*(9/10)^16<9/16, (9/16)^8<2^-6.
Since s=32*16384,4(n+1)^2<2^44,s>108:
  Pr(R_n minus E_n)<20001*2^-64<1/1024,
  Pr(E_n)>1/1024.
Also1024alpha^b<2^-438 and3^m beta^b<2^-6144. The final
comparison2^5706+1<2^5744 is kernel proved generically, yielding
  TV(mu_(2^20)^(5/8),its uniform lift from depth8192)>1-2^-400.
The complete statement is WRITTEN probability/counting with
kernel constants, not a Lean theorem about probability measures.

RETAINED CLOCK/COUNT BRIDGES AND EXPONENTIALLY RARE FAIR MARKS:
For r independent first-record blocks retain S_r=(A,K). Tuple
weights2^-A (fair) and p^K q^(A-K) (biased) are constant on each
mark fibre. Their conditional tuple/endpoint laws are IDENTICAL;
the finite cancellation is KERNEL, no local-limit approximation.
For r=n=8b, biased endpoint mixture is exactly sigma_p mod3^n
by stationarity and forgetting. Write nu_s for the common
conditional law,w_s=Pr_p(S_r=s). Linearity of lifting and TV
convexity give
  sum_s w_s*[1-TV(nu_s,uniformlift_m(nu_s))]
    <=512alpha^b+3^m beta^b.
Most biased marks therefore have fine-lift failure near1.
Biased SLLN gives K/A->5/8. On the region5K>=3A,
  likelihood R=5^K*3^(A-K)/4^A,
  R^5>=(1125/1024)^A, A>=2r,
  Pr_fair(5K>=3A)<=(1024/1125)^(2r/5).
The power redistribution is KERNEL; probability/SLLN assembly
is WRITTEN. Nearly maximal fine-scale failure thus occurs inside
an exponentially rare fair-model event. This does NOT contradict
unnormalized premise(J), whose inverse-power error can absorb it.
It does NOT demonstrate any nonconvergent actual Collatz source.

VERIFICATION passed2026-11-21T04:08:35.545461+00:00:
- 18 new kernel roots plus2 reused roots audited, standard axioms
  only, no native evaluation. Three fresh sequential modules:
  RecordCorrectionTail,SyracuseEnergy,RecordTiltSingularity,2.02s;
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- All65535 positive words of total<=16;20219 coefficient records,
  20130 actual records,155763 record-margin checks. Independent
  block-shape convolution agrees in213 retained-mark cells.
- 64 exact binomial/negative-binomial cover checks, through n512.
- 135 conditional mark fibres,1801 residue cells; exact biased/fair
  cancellation, three truncated-mixture convexity checks and rare
  likelihood comparisons. Truncation scope is explicit in JSON.
- Authenticated121 parent manifest entries; new manifest22.
- Reproduce: python3 verify_record_tilt_singularity.py --threads 16

All this lane's jobs are terminal. Tavily search worked; exploratory
conditioning/tilting search results supplied no imported theorem.
User also allows normal web search if Tavily fails. No agents,
installations, credentials, staging, commits or resets. Concurrent
power-saving-descent files and the separate Claude handoff above
were preserved. Index entries still SHA256
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
NEXT: uniform normalized fine control over ALL mark histories is
false, even though their blocks descend. Seek typical fair-mark
conditional control with explicit exceptional mass, or a pointwise
rigidity mechanism. Neither averaged coarse mixing nor biased
singularity decides the exceptional deterministic orbits.
An UNDEVELOPED follow-up: the same atom-rank bound for FAIR gaps
can be summed after truncating total A<=4n; Markov at z=4/3 gives
Pr(A_n>4n)<=(81/128)^n, while the finite atom sum is polynomial(n)
times3^-n. This may remove the mixing input from fair actual vs
coefficient record approximation; no new theorem is recorded yet.

2026-11-21 PREVIOUS MILESTONE: SQUARE-ROOT RECORD SCALE MIXING

New artifacts:
- docs/RECORD-SCALE-MIXING.md
- lean/RecordScaleMixing.lean
- verify_record_scale_mixing.py
- results/record-scale-mixing/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

EXACT BLOCK DECOMPOSITION AND STOPPED VARIANCE (WRITTEN PROBABILITY):
Let K,A be one first odd coefficient-record block's odd count and
shortcut clock, h_k=min{t:3^k<2^t}, D=A-2K, L=A log2-K log3>0.
The first shortcut coefficient drop cannot be an odd-input step,
so tau_star=h_K. The previously known continuation gives
  A=h_K+G, Pr(G=g)=2^(-g-1), G>=0.
G is independent of the WHOLE block shape (K and its first K-1
valuation letters): if that prefix total is t, the last letter is
h_K+g-t, and the word weight is2^(-h_K-g). Each allowed shape has
probability2^(1-h_K). In particular Pr(K=1)=1/2,Pr(K=2)=1/8,
h_1=2,h_2=4. No Tao input is used for this model decomposition.

For fair future bits eps_i, the odd-record clock A is a stopping
time including eps_A=1. Since eps_0=eps_A=1,
  D=sum_(i=1..A)(1-2eps_i).
The generic finite binary stopping-tree identities are KERNEL
proved: E stopped sum=0, E squared stopped sum=E stopped clock.
The written L2 limit uses EA<infinity and yields
  ED=0, VarD=EA=2EK<7.
The probability interpretation and infinite limit remain written.

MOMENT/COVARIANCE ENCLOSURES:
For k with h_k<=512, count noncrossing prefixes by total t. If
c_(k,t) is that count, p_k=2^(1-h_k)*sum c, and
s_k=2^(1-h_k)*sum (-1)^(h_k-t)c, put d_k=h_k-2k.
For I=indicator(final residue1 mod3), exact summands are
  Pr(K=k,I=1)=p_k/2+s_k/6,
  EK^2=sum k^2 p_k, Cov(D,I)=sum s_k*(3d_k-1)/18.
The last identity uses ED=0; G has E(-1)^G=1/3 and
E[G*(-1)^G]=-1/9. A second independent fair-bit recurrence agrees
at all323 odd counts through first-drop clock512.

Use the existing tau tail q=7/9, H=512,B=H/8:
  p_tail=(3/4)*q^B,
  T1=(3H/4+27)*q^B,
  T2=H^2*p_tail+q^B*((96B+48)/(1-q)+96q/(1-q)^2).
These bound Pr(tau>H), E[tau; tau>H], E[tau^2; tau>H].
K<=tau and |d_K|<=tau bound omitted moments. Together with the
authenticated old EK enclosure, the exact rational arithmetic gives
  VarK<28.548169<29,
  -.014855420<Cov(D,I)<-.014841237<-1/100,
  -.185636413<Cov(K,I)<-.185593621<-1/10.
The infinite remainder is a WRITTEN geometric sum, not Lean or a
finite empirical estimate. All decimals above are outward rounded.

EXPLICIT TWO-DIMENSIONAL TRANSLATION SMOOTHING:
Let S_N=sum_(i<=N)(A_i,K_i),N>=1. For integer shift(a,k),
  TV(law S_N,law(S_N+(a,k)))
   <=|a-2k|/(2*sqrt(2N-1))+2|k|/sqrt(N+1).
Proof: extract a1/4 mixture component where K is fair on{1,2}.
Conditional on mixture indicators/residual values, the mark is
fixed+(T,0)+B_M*(2,1), where T is a sum of N independent geometric
variables and B_M is fair binomial, independent. M~Bin(N,1/4).
The unit-translation TV of a unimodal lattice law equals its peak.
The negative-binomial peak is at most1/(2*sqrt(2N-1)); the fair
binomial peak is at most1/sqrt(M+1). Cauchy--Schwarz and
E[1/(M+1)]=4*(1-(3/4)^(N+1))/(N+1) finish the bound.
This is a self-contained written smoothing argument, not an
imported local-limit theorem. Supporting peak arithmetic is Lean.

DECOUPLING AND MATCHING LOWER RATE:
For r>m>=1 the final residue modulo3^m depends only on the last m
blocks. Replace their (A,K) sum by an independent copy and apply
translation smoothing to N=r-m earlier blocks. The expected shift
magnitudes are <=sqrt(2m VarD),sqrt(2m VarK). Therefore
  TV(law(Lambda_r,Z_r),law(Lambda_r)*(rho_R mod3^m))
   <=sqrt(m VarD/(4N-2))+sqrt(8m VarK/(N+1))
   <18*sqrt(m/(r-m+1)).
This also retains the whole last m-block tuple or replaces Lambda_r
by physical model height X_r=Lambda_r*U, U independent uniform.

For fixed m>=1 this rate is exactly Theta_m(r^-1/2), not all-orders.
Let gamma=EL=EK log(4/3), sigma^2=VarL>0, and
c=Cov(L,I)=log2*Cov(D,I)+log(4/3)*Cov(K,I)<0. The final residue
mod3 uses just the last block. Centered characteristic functions
phi(u)=E exp(iu(L-gamma)), chi(u)=E[exp(iu(L-gamma))*(I-EI)] have
phi(u)=1-sigma^2*u^2/2+o(u^2), chi(u)=i*u*c+o(u).
For -log X_r=sum L_i+independent Exp(1), the joint/product bounded
test difference is phi(t/sqrt r)^(r-1)*chi(t/sqrt r)/(1-it/sqrt r).
Its absolute value times sqrt r tends to |t*c|exp(-sigma^2*t^2/2)>0.
Thus liminf sqrt(r)*TV>=half that constant. Projection to mod3 and
the upper bound prove the fixed-depth Theta rate, also for scale.
All characteristic expansions and probability limits are WRITTEN.

ACTUAL PHYSICAL-HEIGHT TRANSFER:
Separate initial lift depth ell from final residue depth m<r.
Let e=(2^H+1)/3^(n-ell)+H/(6*3^n), and
E0=kappa_n(ell)+Delta(3^(n-ell),2^H)+mu_n(Y<=3^H).
On total model clock<=H, Lambda_r>=3^r/2^H. Binning physical
Y_r/(2*3^n) into J intervals costs <=2(J+1)*2^H*3^-r*e.
The joint actual law (initial address,physical bin,final residue)
is within
  E0+Pr(sum A_i>H)+2(J+1)*2^H*3^-r*e
       +18*sqrt(m/(r-m+1))
of current initial marginal * model physical-bin law * rho_R mod3^m.
Before scale/residue decoupling, omit the square-root term and
retain the CORRELATED model. If both laws are censored at H,
also omit the model clock tail: programs agree on finite nonentry.

For canonical populations b=floor(n/16),r=b,H=8b,ell=floor(sqrt b),
J=2^(8b). All terms before square-root are smaller than every
inverse power, with prior Tao input and additionally WRITTEN(J)
for the central law. The boundary bases are2^24/3^17 and2^16/3^17,
both<1; clock tail<=.999^b. Taking final m~sqrt n gives O(n^-1/4)
and conditional residue convergence for height events of probability
>=n^-beta,beta<1/4. Fixed m gives O(n^-1/2),beta<1/2.
Conditional TV costs at most twice the displayed error divided by
the observed event probability; no arbitrary rare-event assertion.

The LOWER rate also transfers to actual PHYSICAL BINS at fixed m.
On A_total<=8b,U>=3^(-b/2), J*X_r>=3^(b/2). A logarithmic test
evaluated at the bin midpoint differs exponentially little from
the continuous model test. The complement is exponentially small;
actual-to-correlated-model coupling has all inverse-power errors.
Thus the actual binned-height/final-residue joint law is at TV
Theta_m(n^-1/2) from the product of ITS OWN marginals, under the
stated dependencies. It is NOT a claim comparing a discrete real
law in TV with a continuous one. Cemetery outcomes remain included.

VERIFICATION passed2026-11-21T03:35:47.518027+00:00:
- 12 new kernel roots, standard axioms only, no native evaluation.
  Six fresh sequential modules through RecordScaleMixing:3.44s;
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 323 shape/bit probability matches,64 finite survival checks;
  exact moment certificate through clock512 reuses old clock rows.
- 131070 fair words,16 finite stopped mean/square identities.
- 257 binomial peaks,128 reciprocal identities,119 negative-binomial
  translation checks (87 informative upper bounds), exact rationals.
- 65535 valuation words,total<=16,1541 first-record words and36
  joint(D,residue) cells match the compact shape calculation.
- First-record block cutoff192,missing mass about9.115216e-6;
  exact(D_sum,last residue) convolutions at r=1,2,4,8,16 give five
  positive full-model TV lower bounds after subtracting(2r+1)*missing.
  At r=16 the lower bound is about.0023692756. This is finite
  evidence only; it is not used to extrapolate the asymptotic rate.
- 88533 UNIFORM odd sources in complete intervals below2*3^n,
  n4..10,166471 odd records,126 censored correlated-model physical
  transfers,14822 observed cells;18 upper bounds belowone.
  These finite sources differ from the canonical populations of
  the written asymptotic application. No missing record called infinite.
- Authenticated90 parent manifest entries; new manifest24.
- Reproduce: python3 verify_record_scale_mixing.py --threads 16

All jobs are terminal. No agents, web dependencies, installations,
credentials, staging, commits or resets. Preserved the concurrent
power-saving-descent files. Index entries still SHA256
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
NEXT: a restart cannot use all-orders independence of PHYSICAL
height and residue; the new square-root lower bound rules that out.
Retain the conditional joint scale/residue law (possibly tilted by
accumulated clock/odd count) and seek control of finer digits at the
new height, or a pointwise rigidity argument beyond these averages.
Current physical bins still contain many integers per controlled
residue class; no new arbitrary parity window or exclusion of
exceptional individual orbits follows. Full Collatz goal stays active.

2026-11-21 PREVIOUS MILESTONE: JOINT RECORD HEIGHT TRANSPORT

New artifacts:
- docs/RECORD-HEIGHT-TRANSPORT.md
- lean/RecordHeightTransport.lean
- verify_record_height_transport.py
- results/record-height-transport/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

QUANTILE COUPLING (WRITTEN PROBABILITY, KERNEL ARITHMETIC):
For any law mu_n on positive odd Y< S=2*3^n, retain Z0=Y mod3^m.
Let kappa be its TV from the uniform lift of its current coarse law.
Write N=3^(n-m), M=2^H, N=Mq+u. In a coarse class, the uniform lift
is y_a+2*3^m*k, 0<=k<N, with fractional offset theta=y_a/(2*3^m).
Its future H parities are a bijective relabeling of k mod M.
Given class r, write k=r+M*h. The class size K_r is q+1 or q.
If V is independent uniform[0,1), U=(h+V)/K_r is uniform[0,1)
independently of r and Z0. Exact cleared quantile inequalities give
  |k/N-U|<=M/N, |Y_lift/S-U|<=(M+1)/N.
Maximally couple the class to a uniform one using randomness
independent of U. Its mismatch probability is
  Delta(N,M)=u*(M-u)/(M*N).
First coupling mu to its lift preserves Z0 and costs kappa.
Thus U, Z0 and the entire fair comparison future (extended after H)
are mutually independent. Except on mass kappa+Delta, future H bits
agree with the actual orbit and |Y/S-U|<=epsilon0=(M+1)/N.
Empty residue classes when N<M cause no problem.
Do NOT claim TV convergence of a discrete real height to continuous
uniform; that TV is always one. Use coupling/Lipschitz tests or bins.

ACTUAL ODD-RECORD TRANSPORT (WRITTEN):
For r comparison blocks W=(w1,...,wr), let A=sum clocks, K=sum odd
counts, Lambda=3^K/2^A<1. If Y>3^H, A<=H and coupled bits agree,
the all-pairs theorem makes entire actual/model block words agree.
At the actual record, 2^A*Y_r=3^K*Y+B. Every reversed suffix
multiplier is below one, so C=B/2^A<=K/3<=H/3. Therefore
  V_r=Y_r/(S*Lambda), V_r-Y/S=B/(3^K*S)>=0,
  |V_r-U|<=epsilon=(2^H+1)/3^(n-m)+H*2^H/(6*3^n).
The failure probability is at most
  D=kappa+Delta+mu_n(Y<=3^H)+Pr(A1+...+Ar>H).
All absent actual records, including requests after arrival atone,
keep cemetery marks. No individual eventual-entry assumption.
The physical height has a direct, sharper coupling:
  |Y_r/S-Lambda(W)*U|<=epsilon0+H/(6*3^n).
It retains the full model joint law of scale, blocks and residue.

FINITE-BIN PRODUCT LAW:
Let B_J(v)=floor(Jv) on[0,1), with separate overflow and cemetery.
The boundary union has probability<=2*(J+1)*epsilon, hence
  TV(law(Z0,B_J(V_r),W_actual),
     law_mu(Z0)*Unif_J*law(W)) <=D+2*(J+1)*epsilon.
Appending the endpoint residue is a deterministic operation using
the actual initial residue and block maps modulo3^m. For r>=m,
exact ternary forgetting makes the model final residue independent
of Z0 with law rho_R mod3^m. Taking marginals gives
  TV(law(Z0,B_J(V_r),Y_r mod3^m),
     law_mu(Z0)*Unif_J*(rho_R mod3^m)) <=D+2*(J+1)*epsilon.
The finite-clock censored version has the SAME bound.

CONCRETE ASYMPTOTICS AND LIMITS:
b=floor(n/16), r=m=2b,H=15b,J=2^(2b). Clock error<=.999^b,
small-state error O(3^(-n/32)); J*epsilon0 is bounded by
2*(2^(17/16)/3^(7/8))^n, and additive J error by
(n/6)*(2^(17/16)/3)^n. Both bases<1. Together with kappa this gives
all inverse-power rates for the increasing joint discrete partition.
DEPENDENCIES: Tao plus WRITTEN(J) for central actual populations;
Tao plus previous written density results for independent-gap ones.
No new measure-theoretic formalization. Inverse-power-probability
conditioning retains all-orders bounds; an individual exponential
bin or full history does not follow.
V_r is normalized using the RANDOM accumulated Lambda. Exact
independence of Lambda and final residue is FALSE for every r>=1:
Lambda=(3/4)^r implies K=r,A=2r by unique factorization. Each block
has K_i>=1 and a one-odd-step first-drop block has A_i>=2, so all
blocks equal(2). This event has probability4^-r and final residue1
mod3. A last block(3) has mass1/8 and yields residue2, so rho_R(2)
is at least1/8. The joint scale/residue TV from the product of its
marginals is consequently at least4^-r/8. This exponential lower
bound does not rule out useful approximate independence.
Physical height Lambda(W)*U must still be paired with the joint
scale/residue model; selecting physical height may bias residue.
The preceding full canonical restart obstruction
still applies; no unlimited fresh parity windows are obtained.

CRITICAL JACOBIAN DOES NOT ESTABLISH A TILE:
Each block has real Jacobian3^K/2^A and ternary Haar Jacobian3^-K,
whose product is its weight2^-A. But for D=[0,1)*Z3, valid blocks
(2) and(1,4) map x to(3x+1)/4 and(9x+5)/32 respectively.
Their images intersect in[1/4,7/16)*(1+9Z3), volume1/48.
This rules out disjointness of these images of THIS rectangle only,
not of an unknown stationary support and not joint absolute continuity.
Primary literature reviewed: Wolfgang Steiner and Jorg M. Thuswaldner,
Rational self-affine tiles,
https://www.math.tugraz.at/~tichy/publications/padic.pdf
Their rational expanding/finite digit setting has not been verified
for our countably many varying record maps. Context only; no tile
theorem imported. Tavily search/extract worked; normal-web fallback
was unnecessary. No installation or credential access was needed.

VERIFICATION passed2026-11-21T03:11:51.467372+00:00:
- 10 new kernel roots, standard axioms only, no native evaluation.
  Fresh sequential modules CollatzAffine,RecordWaitingLaw,RecordRenewal,
  RecordStationarity,RecordHeightTransport:3.248s. Lean4.33.1 compiler
  819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 280041 quantile parameter cases,862848 rational quantile endpoints,
  1440 exact progression/bin laws (584 bounds belowone).
- 1024 large starts,4601 actual strict odd records, clocks through64;
  normalized and physical affine error bounds checked exactly.
- 125475 central words,44962 retained record words,2419280 original
  shortcut steps,189 joint transport inequalities,17658 observed cells.
  ONLY FIVE actual bounds are belowone (depth10,one record,clocks4or8).
  They are not extrapolated. Missing finite records are censored.
- Reused authenticated clock probabilities and stationary kernel
  modulo27,block cutoff48; added m times missing mass explicitly.
  No repeated depth256 or long clock calculation was needed.
- 65535 valuation words through total16,20219 complete record
  block sequences,unique scale witnesses for r=1,...,8. The infinite
  family and probability lower bound remain written, not Lean.
- Authenticated68 parent manifest entries; new manifest22.
- Reproduce: python3 verify_record_height_transport.py --threads 16

All work is terminal. No agents, installs, credentials, staging,
commits or resets. Index entries still SHA256
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
Preserved concurrent power-saving-descent edits and previous files.
NEXT: control the joint accumulated clock/odd count and ternary
address after restricting the NEW physical height, or find a
pointwise rigidity principle beyond average-population transport.
The current result supplies an explicit joint comparison, not a
fresh canonical restart or exclusion of exceptional infinite waits.

2026-11-21 PREVIOUS MILESTONE: STATIONARY ODD-RECORD LAW AND RESTART LIMIT

New artifacts:
- docs/RECORD-STATIONARITY.md
- lean/RecordStationarity.lean
- verify_record_stationarity.py
- results/record-stationarity/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

UNCONDITIONAL WRITTEN STATIONARITY:
For outermost-first independent gaps P(a=k)=2^-k, use
L_j=3^j/2^A_j, C_j=(1/3)*sum L_i, R_n={L_j<1 for1<=j<=n}.
The preceding envelope implies L_j->0 almost surely. On R_infinity,
the largest L_j, j>=1, is attained at a unique finite index k.
Reverse the first k letters: their chronological prefix multipliers
are L_k/L_(k-i)>1 before the last step, and their final multiplier
is L_k<1. This is exactly a first ODD coefficient-descent block.
The remaining tail, divided by L_k, satisfies R_infinity again.
Conversely concatenating such a block and record tail gives the
unique maximum split. Product geometric weights are preserved.

For a chronological first-descent block w, length k and total A,
Phi_w(x)=3^k*2^-A*x+C_(reverse w), with probability p_w=2^-A.
The normalized law rho_R=law(F_infinity | R_infinity) satisfies
  rho_R=sum_w p_w*(Phi_w)_*rho_R.
The probabilities sum to one. This invariant law is for RANDOM
rational affine maps, not deterministic positive-integer Collatz.
The same split preserves the joint real/ternary series (C_inf,F_inf)
under R_inf; its real coordinate has the preceding exponential tail.
No mixing is needed for these written measure identities. Tao is
needed to identify the density f^R/q_inf in every finite Lp.

FINITE RENEWAL AND EXACT NORMALIZATION:
The finite maximum split gives unnormalized measures
  f_N^R = sum_(k(w)<=N) p_w*(Phi_w)_*f_(N-k(w))^R, f_0=delta_0,
including convolution of the retained total valuation.
For masses q_N, q_0=1 and q_N=sum_(k=1..N) P(K=k)*q_(N-k).
As q_N->q_inf, generating functions Q(z)=1/(1-P(z)) imply
q_inf=1/EK by letting z increase to1. EK is finite since
P(K>j)<=(35/36)^j. This limit argument is WRITTEN, not Lean.

At the first shortcut coefficient drop tau_*, the next odd endpoint
is reached after an independent G>=0 with P(G=g)=2^(-g-1).
Thus the odd-record shortcut clock A=tau_*+G, and its odd count
K=J_(tau_*). The event tau_*>i is measurable before bit i, giving
  EK=(1+E tau_*)/2, EA=1+E tau_*, q_inf=2/(1+E tau_*).
The preceding mean enclosure now gives the WRITTEN exact interval
  0.2863153965297 < q_inf < 0.2863153965302.
This coefficient-record probability is NOT a convergence probability.
It improves the earlier coarse lower bound q_inf>2^-17.

EXACT TERNARY FORGETTING:
Couple two stochastic starting states using the same blocks. After r
blocks their difference is3^(sum k)*2^(-sum A)*(x-y), and sum k>=r.
For r>=m their residues modulo3^m agree EXACTLY. Invariance then
identifies that law with rho_R mod3^m for every starting state and
proves uniqueness of the stationary ternary law. The kernel checks
the affine difference, degree budget and equality of finite residues.
Probability and projective-measure assembly remain written.

ACTUAL COARSE-ADDRESS REGENERATION (WRITTEN WITH DEPENDENCIES):
Let Y_r be the r-th subsequent strict ODD record from a previous
canonical endpoint Y~mu_n, with a cemetery mark if it does not exist
(including requests after arrival atone). Put Z0=Y mod3^m.
For r>=m, one shared future block and the previous all-pairs bound give
  TV(law(Z0,Y_r mod3^m), law(Z0)*(rho_R mod3^m))
   <=kappa_n(m)+Delta(3^(n-m),2^H)+mu_n(Y<=3^H)
      +Pr(A_1+...+A_r>H).
The H-th future bit is included to detect an odd block endpoint.
Censoring/restoring costs at most the model clock tail; the actual
cemetery mark is retained. No convergence assumption is introduced.

At z=257/256, E z^A < (41/40)/(2-z)=1312/1275 and
(1312/1275)^2/z^15 <999/1000. These rational constants are kernel
checked; the expectation and geometric factorization are WRITTEN.
Take b=floor(n/16), r=m=2b, H=15b. The model clock error is at
most(999/1000)^b, the small-endpoint error O(3^(-n/32)), and the
progression error at most(1/4)*(2^(15/16)/3^(7/8))^n.
The existing fine-scale bound makes the total error O_B(n^-B) for
every B>0: Tao plus(J) for the central population, Tao alone for the
independent-gap population. It keeps the CURRENT initial marginal,
so no initial central1/n bias is imported. Later coarse residues
forget that initial address without restarting the full word law.

FULL-LAW RESTART OBSTRUCTION:
After j additional odd steps ending in a new record Y', always
Y'<Y<2*3^n. At the EXTENDED word depth N=n+j its law is supported
on at most3^n of the3^(n+j) odd representatives. Thus its normalized
density g has ||g||_p>=3^(j*(1-1/p)); in particular ||g||_2^2>=3^j.
A fresh canonical record law at depth N has uniformly bounded Lp
density under the previous inputs, so the TV distance from the
continued law is at least1-C_p*3^(-j*(1-1/p)). It tends to ONE.
For a central extension of total2j, the original source is still
below2*4^n and C_N<=N/3, giving Y'<2*3^N/4^j+N/3. The cleared
affine bound is kernel proved. Conditioning on this small-source
restriction can cost exponentially; the polynomial-history theorem
does not automatically cover it.
This does not conflict with coarse stationarity. Finer residues and
the shrinking real height need simultaneous control before a restart.

VERIFICATION passed2026-11-21T02:41:43.275684+00:00:
- 14 new roots, standard axioms only. Fresh sequential builds of
  CollatzAffine,RecordWaitingLaw,RecordRenewal,RecordStationarity:
  2.405s, Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 65535 words through total16,20219 maximum splits,899 retained
  total/residue cells and7380 convolution pairs modulo27.
- First odd-record block kernel through clock48:8499 block cells,
  47 exact clock-identity checks, all27 rows identical after3 blocks,
  27 exact stationarity cells,8 sharp degree-one forgetting examples.
  Its omitted block mass is about0.0075855911, explicitly retained.
- Independent record DP atdepth256,total cutoff768,modulo27; exact
  scalar renewal mass about0.286315397075693. The DP's missing total
  is bounded by an exact binomial tail. Its TV from the truncated
  stationary kernel is about0.0017832662, below the explicit
  comparison bound0.0227567752. These decimals are illustrations.
- 125475 central words,26 continuation cases (21 nonempty),63
  actual joint-forgetting inequalities. ONLY TWO of these finite
  upper bounds are below one; they are not extrapolated.
- Atold depth8,extension2:305 word weights,247 endpoints; TV from
  fresh depth10 is about0.9852493. The infinite obstruction is proved
  by the support argument, not inferred from this example.
- Authenticated51 parent manifest entries; new manifest17 rechecked.
- Reproduce: python3 verify_record_stationarity.py --threads 16

No new web source, installation, credential access or external build
was needed. All jobs are terminal. The staging entries retain SHA256
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
No staging, commits, resets or changes to concurrent parent files.
NEXT: seek a joint real-height/ternary-residue transport law for
continued record populations. Coarse stationary regeneration is now
available, but it cannot be substituted for a fresh full canonical
population; exceptionally small histories and individual convergence
remain the pointwise gap.

2026-11-21 PREVIOUS MILESTONE: SUCCESSIVE RECORDS FROM ONE SHARED BLOCK

New artifacts:
- docs/RECORD-RENEWAL.md
- lean/RecordRenewal.lean
- verify_record_renewal.py
- results/record-renewal/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

KERNEL ALL-PAIRS COMPARISON:
If y>3^H and s<=H, the affine lower bound gives
  y <= 2^s*T^s(y), hence T^s(y)>3^(H-s).
Apply the previous descent comparison to every remaining suffix.
For 0<=s<t<=H,
  T^t(y)<T^s(y) iff 3^J_t*2^s < 3^J_s*2^t.
Thus the COMPLETE finite lists of strict records agree with the
coefficient path, with no repeated approximation or resampling.
The new kernel checks orbit/count shift identities, the pair order,
record-list program congruence, and the running-minimum/count link.
Only CollatzAffine and RecordWaitingLaw are imported; no native
certificate or logarithmic irrationality theorem is used.

THE COMPARISON RENEWAL LAW (WRITTEN PROBABILITY):
The initial endpoint is odd. Its first waiting time has law tau_*
from the preceding note. Later strict SHORTCUT records can be even:
their waiting law is nu=(delta_1+law(tau_*))/2, independently.
The bit at a record time has not yet been inspected. Concatenating
the first-hit bit cylinders gives exact joint factorization; this
does not assert fresh randomness on an actual deterministic orbit.
The later-wait mean mu=(1+E tau_*)/2 satisfies
  3.492651852185 < mu < 3.492651852190.
Actual waiting vectors use zero absorbing marks after reaching one
and infinity marks after a descent that never occurs. These are not
counted as additional genuine strict records.

JOINT TRANSFER:
Retain either preceding normalized actual endpoint law mu_n and
its CURRENT coarse address Z=Y mod3^m. Let kappa_n(m) be its TV
distance from its uniform coarse lift. Set N=3^(n-m), M=2^(H-1),
u=N mod M, Delta=u*(M-u)/(M*N). For R>=1 and H>=1,
  TV(law(Z,D_1,...,D_R), law(Z)*law(tau_*)*nu^(R-1))
   <= kappa_n(m)+Delta+mu_n(Y<=3^H)+Pr(S_R^*>H).
Here S_R^* is the sum of the first R comparison waits. Censoring
the whole vector and then restoring it costs at most the COMPARISON
tail mass. Actual infinity atoms remain allowed.
The existing normalized L2 bound gives the small-endpoint error
O(3^((H-n)/2)); previous kappa bounds retain their dependencies.

EXPLICIT COMPARISON CLOCKS:
Every coefficient record decreases the old minimum by at most two.
At H=16b, J_H<=9b and 3^9<2^15 force more than b records.
The generic running-minimum budget and this count are kernel proved.
Written Bernoulli Markov gives
  Pr(S_b^*>16b) <= (7/8)*(8^16/(7^7*9^9))^b
                < (7/8)*(9/10)^b.
A stronger bound uses z=257/256, r=7/9, H0=1024. The remaining
exponential moment is at most
  (3/4)*z^8*(z^8*r)^(H0/8)/(1-z^8*r).
Exact finite recurrence plus this WRITTEN infinite geometric sum gives
  E z^tau_* < 41/40, E_nu z^D < 2597/2560,
  (2597/2560)^4/z^15 < 999/1000.
The last rational comparison and z^8*r<1 are kernel checked.
Product Markov then gives
  Pr(S_(4b+1)^*>15b) <= (41/40)*(999/1000)^b.
This bound can exceed one for small b; its role is asymptotic.

LINEAR JOINT RENEWAL THEOREM (WRITTEN WITH DEPENDENCIES):
Take b=floor(n/16), R=4b+1, H=15b, m=floor(n/4). The joint TV
above is O_A(n^-A) for EVERY A>0. Progression, small-endpoint and
comparison-clock errors are exponentially small; the fine-scale
error uses Tao, and also written (J) for the central population.
With that probability the actual orbit makes R genuine records in H
steps without yet reaching one. No restart of a randomness model
is needed between these records.
A general written Chernoff argument covers R=floor(lambda*n) for
any 0<lambda<1/mu, approximately0.2863153965: choose lambda*mu<c<1
and H=ceil(c*n), then a sufficiently small exponential parameter.
This is not claimed as an optimal actual continuation threshold.

CONDITIONING AND THE REMAINING GAP:
Let delta_n be that joint TV error. For any event A determined by
the coarse address and first k waits, 1<=k<R, of actual probability
p>0, the remaining waits differ from nu^(R-k) by at most2*delta_n/p.
Hence histories with p>=n^-B retain all inverse-power errors,
uniformly in the history and k. This resolves some successive-history
conditioning inside ONE block, not conditioning on the full old word.
Exponentially rare histories can still amplify the error to order one.
Exact abstract examples with event mass2^-k and joint TV2^(-k-1)
have conditional TV1/2; they are probability examples, NOT Collatz
counterexamples. A single central word has exponentially small mass.
The analysis neither eliminates each infinity atom nor supplies a
new independent block after the initial linear window. Universal
descent, exclusion of all cycles/divergence, and Collatz remain open.

VERIFICATION passed2026-11-21T02:18:01.210817+00:00:
- 21 new kernel roots, standard axioms only. Fresh sequential builds
  of CollatzAffine, RecordWaitingLaw and RecordRenewal took2.094s,
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 34944 complete binary words at clocks8,12,16; 24 full censored joint
  laws for1..8 records;6425 exact tuple cells;549888 record-floor checks.
- Exact comparison moments through1024,64 rational binomial tails,
  and6 integer-convolution joint-clock checks through129 records/480
  steps. The displayed infinite MGF uses the WRITTEN tail remainder.
- 1280 large actual sources, both parities, at horizons8..128;
  63488 prefixes,2825216 pairwise orders,1280 whole record-list
  agreements,880 nonvacuous many-record cases.
- 125475 central words through depth10,44962 strict-record words,
  2419280 canonical shortcut steps,144 joint-transfer checks and
  167052 nonvacuous vector agreements. Finite nonentry is censored.
- 128 exact finite conditioning checks. Authenticated38 parent
  manifest entries; new manifest13 entries rechecked after passing.
- Reproduce: python3 verify_record_renewal.py --threads 16

No new web source, installation, credential access or external build
was needed. All jobs are terminal. Index entries retain SHA256
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
No staging, commits, resets or changes to concurrent parent files.
NEXT: investigate closure of endpoint laws after the original linear
window, or an estimate with pointwise force on the exponentially rare
histories. The old full-past independence obstruction is still exact.

2026-11-21 PREVIOUS MILESTONE: NEXT-RECORD WAITING DISTRIBUTIONS

New artifacts:
- docs/RECORD-WAITING-LAW.md
- lean/RecordWaitingLaw.lean
- verify_record_waiting_law.py
- results/record-waiting-law/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

WRITTEN NEXT-RECORD LAW, WITH EXPLICIT DEPENDENCIES:
Retain the actual strict record event E_n for canonical odd endpoints
Y_w<2*3^n. Two populations are treated:
  C: lengthn,total2n words uniformly sampled, then condition onE_n;
     this is the existing central integer mark and uses Tao plus(J).
  G: independent P(a=k)=2^-k words of lengthn, then condition onE_n;
     the source cutoff varies by word, so this is NOT one uniform
     interval of integers. This version needs Tao only, no(J).
In both, the record mass tends toq_infinity=P(R_infinity)>2^-17,
so conditioning is defined and bounded away fromzero for large n.

Define sigma(y)=0 ify=1, otherwise the first shortcut time of a
strict descent belowy, with infinity if it never happens.
The comparison tau_* has initial odd parity followed by independent
fair bits and stops at the firstt with3^J_t<2^t. It is finite a.s.
For either population, the new WRITTEN theorem is
  dTV(law(sigma(Y)|E_n),law(tau_*)) <<_A n^-A, EVERY A>0.
The actual law explicitly keeps an infinity atom. In particular,
waiting longer than K_A*log(n+1) has probabilityO_A(n^-A).
This does NOT say each population's infinity atom is zero.

MECHANISM -- FUTURE PARITIES AFTER RETAINING A RECORD:
Let mu_n be the normalized actual endpoint law, bar(mu_n)^m its
uniform coarse lift and kappa_n(m) their TV distance. The previous
record result gives
  C population: kappa_n(m)<<_B n*m^-B+n^-B;
  G population: kappa_n(m)<<_B m^-B+n^-B.
For G, first transfer the coefficient-record law to actual records
using the preceding integer margin and all-total L2 bound:
P(R_n\E_n)<<sqrt(n)*3^((m-n)/2)+r^m, r=35/36.
Take m=sqrt(n). The projection of the limiting f^R differs fromf_m
by lost massP(R_m\R_infinity)=O(r^m), so f^R has all-orders fine
L1 approximation as well. This establishes the G estimate with Tao.
For C, the already derived restricted(J), p_n>=1/(4n), and the
all-orders actual/coefficient record comparison give the C estimate.

Within one coarse ternary residue, fine odd lifts are y_a+2*3^m*k,
0<=k<N=3^(n-m). For M=2^L andu=N modM the exact binary class TV is
  Delta(N,M)=u*(M-u)/(M*N)<=M/(4*N).
The odd residue modulo2^(L+1) bijects with the L future parities
atT(Y),...,T^L(Y). Thus, JOINTLY withY mod3^m,
  dTV(law(coarse_address,future_bits),law(coarse_address)*Unif_L)
    <=kappa_n(m)+Delta(N,2^L).
It uses the CURRENT coarse marginal, not its limiting density; no
1/n conditioning bias is imported. For anyc<log_2(3), this is
O_(A,c)(n^-A) uniformlyL<=c*n by choosingm a suitable fraction ofn.
The full past word still determines the future. Its joint distance
from a fresh fair block remains EXACTLY1-2^-L, even after retaining
E_n. Do not iterate this as independence from an arbitrary history.

KERNEL ACTUAL-DESCENT COMPARISON:
Use CollatzAffine's exact2^t*T^t(y)=3^J*y+B_t. A new all-prefix
proof gives B_t+2^t<=3^t, by removing the first parity. Therefore
  y>3^H, t<=H => [T^t(y)<y iff3^J_t(y)<2^t].
The positive integer coefficient gap is at least1 and B_t<y.
A kernel first-hit-search congruence proves equality of the two
censored waiting times throughH. This needs no irrationality
estimate or the older native19456cutoff. Only CollatzAffine was
imported and rebuilt; no native certificate enters the new closure.

COMPARISON TAIL AND MEAN:
Since3^5<2^8, tau_*>8b forcesJ_(8b)>=5b+1, hence at least5b
ones among8b-1fair future bits. Exponential Markov withbase5/3 gives
  P(tau_*>8b)<=(3/4)*(4^8/(3^3*5^5))^b<(3/4)*(7/9)^b.
The integer inequality9*4^8<7*3^3*5^5 is kernel checked; finite
Bernoulli expectations and the probability assembly are WRITTEN.
ForH=8b, the comparison mean remaining pastH is at most27*(7/9)^b.
Exact recurrence throughH1024 gives the rigorously bracketed
WRITTEN infinite comparison mean
  5.98530370437 < E tau_* < 5.98530370438.
Its first masses are1/2at2,1/8at4,1/8at5,3/64at7,7/128at8.

WAITING-LAW BOUND AND LIMIT OF MOMENTS:
WithH=8b, L=H-1, N=3^(n-m), censor waits greater thanH. The
future-bit approximation and deterministic large-y test give
  dTV(actual censored,model censored)
    <=kappa_n(m)+Delta(N,2^(H-1))+mu_n(Y<=3^H).
Restoring the tail costs at most the COMPARISON tail mass, not
an assumption that actual waits are finite. The normalized endpoint
L2 bound gives mu_n(Y<=3^H)<<3^((H-n)/2) forH<=n.
Takem=floor(n/2), b=ceil(K*log(n+1)), K sufficiently large.
All errors are thenO_A(n^-A), including the comparison tail.

For each fixed integerp>=1 and everyA>0, the resulting bounded
observable statement is
  E[min(sigma(Y),n)^p]=E[tau_*^p]+O_(p,A)(n^-A).
At an infinite actual wait, min(infinity,n)^p=n^p. These estimates
do NOT prove finiteness of the untruncated actual moment. An actual
central word has exponentially small mass, roughly4^-n times a
polynomial, so all inverse-power error bounds can still hide it.
Constants depend onA; choosingA arbitrarily does not erase a fixed
exception. No universal next-record theorem or Collatz proof follows.

VERIFICATION passed2026-11-21T01:58:16.927988+00:00:
- Fresh sequential builds ofCollatzAffine andRecordWaitingLaw,
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
  12new roots, only standard axioms, no native evaluation.
- Exact comparison recurrence toclock1024,1023normalization checks,
  128rational tail bounds and independent replay of32768binary words.
  Rational comparisons verify the displayed mean bracket with its
  written infinite-tail remainder, not by floating-point evaluation.
- 5120actual large sources,126976prefixes throughclock64; exact
  numerator bounds, all-prefix descent and first-hit agreement.
- 1830269central words atdepths2..12,633211strict-record words,
  42628904shortcut steps in canonical trajectory identities.
- 160joint coarse/future transfer inequalities,40censored waiting
  inequalities,627350nonvacuous large-endpoint comparisons.
- Waiting replay cutoff128. Atdepth12,55record WORDS have censored
  waits; they are NOT labeled infinite. Measured censored-law TV
  there is about0.0021763276 (illustration, not an asymptotic proof).
- Authenticated26entries fromrecord-correction-tail,horizon-transfer,
  coefficient-stopping. New manifest12entries all rechecked.
- Reproduce: python3 verify_record_waiting_law.py --threads 16

No new web source, installation, credential access, or external build
was needed. All jobs are terminal. The staging entries retainSHA256
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea;
no staging, commits, resets or changes to concurrent parent files.
NEXT: the finite-population next-record wait is now controlled under
the stated mixing assumptions. The remaining gap is a guarantee for
each actual orbit or sufficiently uniform control after successive
history restrictions. Full-past independence is explicitly false.

2026-11-21 PREVIOUS MILESTONE: EXPONENTIAL CORRECTION TAILS AT RECORD MINIMA

New artifacts:
- docs/RECORD-CORRECTION-TAIL.md
- lean/RecordCorrectionTail.lean
- verify_record_correction_tail.py
- results/record-correction-tail/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

UNCONDITIONAL WRITTEN RECORD-CORRECTION BOUND:
Use independent outermost-first gaps P(a=k)=2^-k. Set
  A_j=sum_(i<=j)a_i, L_j=3^j/2^A_j,
  C_n=(1/3)*sum_(j=1..n)L_j, B_n=2^A_n*C_n,
  R_n={L_j<=1 for every j<=n}.
The rational C_n reduced modulo3^n is the Syracuse offset F_n.
Actual strict odd records imply R_n by the already kernel-checked
suffix affine identities. Conversely R_n alone is insufficient.

The rational envelope W_j=(7/4)^j*(5/7)^A_j dominates sqrt(L_j),
by 48^j*49^A_j<=49^j*50^A_j, and E W_j=r^j, r=35/36.
Thus P(R_m\R_n)<=36*r^m, also for n=infinity.
Kill L on its first value above1, with zero future rewards, and
add L_j/3 on each accepted step. Let Z_n be that killed reward sum.
The function V(z)=1+sqrt(z) satisfies
  E[exp(next_reward/24)*V(next_state) | z] <= V(z),
since exp(v^2/72)(1+v)<=(1+v/71)(1+v)
 <=1+(73/71)*v for0<=v<=1, and73*35=2555<2556=71*36.
Finite-horizon induction gives
  E exp(Z_n/24)<=2,
  E[exp(C_n/24)*1_R_n]<=2,
  P(R_n,C_n>Q)<=2*exp(-Q/24),
  E[C_n^k*1_R_n]<=2*k!*24^k.
No unbounded optional stopping or mixing is used. The expectation,
exponential series and geometric letter law are WRITTEN, not Lean.
The positivity estimate P(R_infinity)>2^-17 follows by choosing
a_1=16 and bounding later crossings;245*5^16<2*7^16 is kernel checked.
This is positivity in the independent-word law, NOT an escaping orbit.

FIXED TOTAL AND ALL-TOTAL DENSITIES:
Let d_(n,t)=3^n P(F_n=r,R_n,A_n=t) on full ternary Haar.
At a fixed total, ordered distinct numerators in one fibre imply
C_n(w_i)>=i*lambda, lambda=3^n/2^t<1. The part with C_n<=Q
has pointwise density at most1+Q. Consequently, unconditionally,
  integral_A d_(n,t)<=delta*[2+24*log(2/delta)], 0<delta<=1,
  ||d_(n,t)||_p^p<=2*p!*25^(p-1) for integerp>=1,
  integral exp(d_(n,t)/50)<=27/25.
These are UNNORMALIZED mark bounds. They do not give an L-infinity cap.
For f_n=sum_t d_(n,t), weighted Holder with1/[t(t+1)] gives
  ||f_n||_p^p <= p*n^(1-p)*E[(A_n(A_n+1)(1+C_n))^(p-1)*1_R_n]
               <<_p n^(p-1).
Use Cauchy--Schwarz, E A_n^k=O_k(n^k), and the correction moments.

FIRST ANALYTIC LAYER -- TAO ONLY, NO (J):
Replace R_n by R_m at mass costO(r^m). Conditional on a length-m
prefix, the remaining offset is an affine pushforward of the
independent Syracuse law of lengthn-m. For m=floor(n/2), Tao's
existing L1 mixing and the exponentially small restriction error
give f_n->f^R inL1 with every inverse-power rate. Interpolating
the INCREMENTS f_(n+1)-f_n with the polynomial Lq bounds above,
for arbitrarily large finiteq, proves
  f^R in every finiteLp, ||f_n-f^R||_p<<_(p,B)n^-B,
  sup_n||f_n||_p<infinity, all finitep>=1.
The limit has massP(R_infinity)>0 and is different from unrestricted
rho, which is not inL2. No assertion atp=infinity.

SECOND ANALYTIC LAYER -- ADD WRITTEN (J):
For coarse depthm, replace R_n by R_l withl=floor(m/2).
For each prefix of lengthl, use (J) on the remaining word and
remaining total, at coarse depthm-l. Prefix weights sum<=1;
affine pushforward preserves TV. The restriction errorO(r^l)
is exponential. Hence the restricted fixed-total law inherits (J).
This argument is NOT available for a generic unknown survival event.

For g_n^R=d_(n,2n)/p_n, p_n=4^-n*binom(2n-1,n-1), use
the preceding central-prefix likelihood bound<=4 and p_n>=1/(4n).
Then (g_n^R)^[m]<=4*f_m, and its L1 difference fromf_m is
O(m^2/n+(81/128)^m+n*r^m). Fine-scale L1 mixing costs at most4n;
all fixed finiteLq norms have polynomial bounds from d_(n,t).
Setm=floor(n^epsilon),0<epsilon<1/2. Interpolation proves
  ||g_n^R-f^R||_p << n^-beta, sup_n||g_n^R||_p<infinity,
  for ALL finitep>=1 and EVERY0<beta<1/p.
Unlike unrestricted central densities, there is no strongL2 barrier
after this record filter. Constants depend on p,beta.

ACTUAL INTEGER RECORDS:
Construct the canonical positive odd sourceN_w<2^(A_n+1), with
terminal oddY=oddLift_(3^n)(F_n)<2*3^n. LetE_n be a STRICT actual
record at that endpoint. E_n implies R_n. For0<=m<=n,
  R_n and Y>2*n*3^m and L_j<=1/2 for everyj>m
  imply E_n.
For j<=m, integrality givesq<=2*3^m*(q-p),p=3^j,q=2^A_j;
forj>m, q<=2*(q-p). Together with B_j<=n*q these force
B_j<(q-p)Y in qY=p*x_prior+B_j. The margin tests are kernel roots.
The late multiplier exception has independent-word probability
<=72*r^m. The small-Y set has ternary size<=n*3^(m-n).
Using the preceding centralL2 bound and p_n>=1/(4n),
  P(R_n\E_n | central) << sqrt(n)*3^((m-n)/2)+n*r^m.
Withm=n^epsilon this is smaller than every inverse power.
The actual central record densitya_n satisfies0<=a_n<=g_n^R;
interpolation gives the SAME all-finite-Lp limits and rates.
Thus actual central-mark source transfer is
  P(central mark,E_n,Y inA)<=C_eta*p_n*delta^eta, EVERY0<eta<1.
This exceeds the unrestricted exponent1/2 because it RETAINS
actual records. It does NOT establish the linear endpointeta1,
force records to occur, or sum transport over arbitrarily late times.

VERIFICATION passed2026-11-21T01:39:23.932995+00:00:
- Fresh coreLean4.33.1 build, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6;
  15supporting roots, standard axioms only, no native evaluation.
- Exact replay of ALL65535positive compositions with total<=16;
  20219coefficient-record words,20130strict actual records,89different.
  Examples include gap(2), canonicalstart=end1, so not a strict record.
- 524288actual suffix affine identities,36134nonvacuous margin checks,
  12709fibre-rank checks,76254extremal-target split inequalities.
- Rational upper bounds check the one-step exponential inequality
  at91states with32explicit gaps and a geometric infinite-gap tail.
- Independent numerator-moment DP to depth128,total256,orders0..4;
  78enumeration cross-checks,640truncated moment inequalities.
  This is not a source-trajectory census through2^256, and omitted
  totals are not treated as absent. Finite exponential checks use
  rigorous rational upper enclosures, with no float comparison.
- Authenticated28entries from central-bridge-density,
  record-minimum-transfer and syracuse-energy; new manifest12.
- Reproduce: python3 verify_record_correction_tail.py --threads 16

The initial verifier hit Python's integer-to-string digit limit on
an enormous exact rational sum. It was replaced by DYADIC UPPER
ENCLOSURES before summation; the complete revised run passed.
No analytic conclusion is inferred from the finite moment census.

Tavily search completed; no new verified time-uniform passage input
was found or adopted. The analytic dependencies here are the already
recorded Tao theorem and local written(J), with no new external build.
All verification handles are terminal. Index-entry SHA256 remains
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea;
no staging, commits, resets or edits to concurrent parent files.
NEXT: the record restriction removes the generic high-moment barrier.
The missing pointwise information is occurrence/time of the next
record, or another bound on eternal survival. Improving target
exponents alone does not establish that missing event.

2026-11-21 PREVIOUS MILESTONE: CONSTANT FIXED-TOTAL ENERGY AND CENTRAL DENSITIES

New artifacts:
- docs/CENTRAL-BRIDGE-DENSITY.md
- lean/CentralBridgeDensity.lean
- verify_central_bridge_density.py
- results/central-bridge-density/{verification.json,axioms.txt,finite-checks.json}
README and ATTEMPT, including reproduction, are updated.

UNCONDITIONAL WRITTEN COEFFICIENT IDENTITY:
For a positive outermost-first gap word of length n and total t,
  B(w)=sum_i 3^(i-1)*2^(a_(i+1)+...+a_n), y(w)=B(w)/3^n,
  F_n(w)=2^(-t)*B(w) mod3^n.
The previous fixed-total numerator injection and fibre-rank bound give
  3^n*4^(-t)*sum_r m_(n,t)(r)^2 <= H_n(t),
  H_n(t)=3^n*4^(-t)*sum_(A(w)=t)(1+2*y(w)).
Previously each coefficient was bounded by their sum 1+2*n/3.
Keep t: let u(z)=3*z/(4-z), v(z)=z/(2-z),
Y_n(z)=sum_w 3^n*4^(-A(w))*y(w)*z^A(w).
Then Y_0=0, Y_(n+1)=u*Y_n+(u/3)*v^n, and
  (1-z)*(u^n+2*Y_n)=(3-2*z)*u^n-(2-z)*v^n.
Let G_n(t)=3^n*4^(-t)*binom(t-1,n-1),
V_n(t)=2^(-t)*binom(t-1,n-1), both zero below n,
and D_n(t)=sum_(s<=t)(G_n(s)-V_n(s)). Coefficient extraction gives
  H_n(t)=D_n(t)+2*G_n(t)-V_n(t) <= 3
because D<=1, G<=1, V>=0. Thus EVERY fixed-total unnormalized
collision energy is at most3, for all n>=1,t>=n, without mixing.
Arbitrary-target transfer costs at most sqrt(3)*sqrt(delta).
The proof assembles finite counts and formal power series in WRITING;
only its rational recurrence and coefficient arithmetic are kernel
checked here. No external analytic theorem is used for this bound.
Summing over totals introduces cross terms, so this does NOT bound
the unconditioned energy uniformly. The finite coefficient maximum
5/4 through total18 is data, NOT a claimed all-depth optimal constant.

CONDITIONAL WRITTEN CENTRAL-DENSITY THEOREM:
For independent P(a=k)=2^-k, p_n=P(A_n=2n)=4^-n*binom(2n-1,n-1),
g_n=3^n*P(F_n=r | A_n=2n) on full ternary Haar, and the existing
unconditioned limit rho, for 1<=p<2 and 0<beta<(2-p)/p,
  ||g_n-rho||_p << n^-beta, sup_n||g_n||_p < infinity.
Inputs: WRITTEN joint fixed-total mixing (J) from
docs/INTEGER-HORIZON-TRANSITION.md, and WRITTEN unrestricted Lq
convergence for all q<2 and all inverse-power rates from
docs/PROFINITE-ERGODICITY.md Prop2.11, using Tao's external mixing.
The new computations establish neither analytic input.

For b_r(t)=2^-t*binom(t-1,r-1), the consecutive ratio gives
mode2r-1, sup_t b_r(t)<=2*p_r, and r*p_r increasing. Therefore
p_n>=1/(4*n), and every particular prefix of length m<=n/2
has likelihood ratio b_(n-m)(2n-s)/p_n <=4. Its lifted ternary
projection satisfies g_n^[m]<=4*rho_m.
Sampling n-1 successes without replacement among 2n-1 positions
and truncating after4m bits gives prefix TV at most
  8*m^2/(2n-1)+5*(81/128)^m, n>=2m+1.
The new energy bound gives ||g_n||_2^2<=48*n^2 (a deliberately
coarse polynomial bound). Dividing (J) by p_n costs at most4n.
Take m=floor(n^epsilon), 0<epsilon<1/2; L1/L2 interpolation kills
the fine-scale difference at all inverse-power rates, and L1/Lq
interpolation on the dominated coarse densities gives the claimed
beta range. At p=2 the norms cannot stay bounded because rho is
not in L2. This does NOT decide the critical weak L2 estimate.

FINITE-CONDITIONING BIAS:
For the first outer gap,
  P(a_1=k | central)=2^-k*[1+(-k^2+7k-8)/(4*n)
                                  +O((1+k^4)/n^2)]
uniformly for k<=n^(1/4), with tails controlled by the factor4.
Even geometric moments are 1/3,8/9,80/27. Hence
  P(F_n=1 mod3 | central)=1/3+4/(27*n)+O(n^-2).
TV from rho is at least c/n eventually, so the unrestricted
all-orders rate does NOT transfer unchanged to central words.
The upper Lp rate for p>1 is not claimed optimal.
At the actual central integer mark of the earlier barrier note,
  P_n(A)<=C_eta*p_n*delta^eta << n^-1/2*delta^eta, 0<eta<1/2.
This normalized-cost improvement uses (J); the unconditional
sqrt(3)*sqrt(delta) bound lacks the factor p_n. They have different
exponents and dependencies. Neither applies after conditioning on
ascent/survival or bounds a linear weighted tail of orbit minima.

VERIFICATION passed2026-11-21T01:17:28.712610+00:00:
- Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
  17new supporting roots, only standard axioms, no native evaluation.
- Exact Python:262143positive words over ALL totals through18;
  171coefficient identities against their integer numerators;
  146253nonempty fibre-rank checks;1830270central words through12.
- 24896negative-binomial ratios and mode checks,2048central
  recurrence/lower bounds,56776prefix ratios (largest8/3),
  40prefix TV comparisons (7nontrivial bounds),11independent
  prefix projections, rational enclosures of central3/2moments,
  515first-digit laws through8192. Finite bias checks are not an
  asymptotic proof. No new actual-orbit convergence census.
- Authenticated24manifest entries from central-moment-barrier,
  integer-horizon-transition and syracuse-energy; new manifest12.
- Reproduce: python3 verify_central_bridge_density.py --threads 16

Other leads reviewed this turn were already in the project:
MINIMUM-TAIL-RIGIDITY gives a 0-or-at-least1 gap for the uniform
linear minimum tail; fractional moments cannot replace it.
DENSITY-BRANCH-LEAKAGE reduces divergence to summable relative
branch densities; the needed relative Harnack bound remains open.
PREDECESSOR-DENSITY-FLOW's uniform decay is INSIDE a fixed basin,
not along arbitrary divergent forward targets. No new bound for
these missing steps was proved. Tavily worked; the search found
no new verified analytic input. No installation or external build.

NEXT: actual survivor or relative predecessor structure is still
needed to force minimum one. The critical weak L2 question is also
open, but solving it alone would not settle Collatz. All jobs ended.
Git index entries retain SHA256a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea;
no staging, commits, resets or alteration of concurrent parent files.

2026-11-21 PREVIOUS MILESTONE: UNIFORM POWER TAIL FROM A FINITE BASE RANGE

New artifacts:
- docs/UNIFORM-MINIMUM-BOOTSTRAP.md
- lean/UniformMinimumBootstrap.lean
- verify_uniform_minimum_bootstrap.py
- results/uniform-minimum-bootstrap/{verification.json,axioms.txt,
    finite-checks.json,external-source-review.json}
README and ATTEMPT, including reproduction, are updated.

The preceding record-minimum estimate was
  E(X,H) << X*(1+log X)^2*H^(-r), r=2*zeta^2/log(2).
It can now be combined with Proposition4.1 of the existing
docs/NATURAL-DENSITY-ALMOST-BOUNDED.md to obtain WRITTEN
  E(X,H) <= K*X*H^(-rho), rho=r*c/(2+c)>0,
UNIFORMLY in X>=0,H>=1. Here c>0 is the UNSPECIFIED local
passage-stability exponent. The passage law, real powers and
analytic assembly remain written/unformalized. Finite numerical
checks of the older natural-density note are NOT proofs of its
analytic theorem. Do not describe this as a kernel Collatz result.

Mechanism:
q_H(y)=P(Syr_min(U_y)>H), U_y uniform odd in[y,2y).
The finite count gives q_H(y)<=A*(1+log y)^2*H^(-r).
Local passage stability, uniformly over target subsets, gives
  |q_H(Z)-q_H(Y)|<=B*(log Y)^(-c)
for Y>=max(Y0,H^alpha),Y<=Z<=Y^alpha,alpha=1.001.
An infinite first passage costs a separately controlled small error.
Telescope over Y,Y^alpha,... and one final partial interval:
  sup_(Z>=Y)|q_H(Z)-q_H(Y)|
      <=B/(1-alpha^(-c))*(log Y)^(-c).
Choose v=H^(r/(2+c)),Y=exp(v). For y<=Y the finite bound is
O(v^2*H^(-r)); aboveY stability adds O(v^(-c)). Both equal
O(H^(-rho)). BoundedH are covered by enlargingK. Dyadic odd blocks
and then initial powers of two give the all-integer statement.
Generic log-height degree k yields rho=r*c/(k+c); this balance is
optimal for THESE TWO error terms alone, not for Collatz generally.
For every0<eta<rho the average of Col_min(n)^eta is uniformly
bounded. This supplies no stationary law for actual orbit states.

POINTWISE GAP:
If m>1 were the least nonconvergent integer, all nonconvergent
orbits would stay >=m. External verified positive predecessor
density would give some delta>0, but the new bound gives only
  delta<=K*(m-1)^(-rho).
There is no target-independent lower bound on delta. A two-atom
probability law at1 andM>1 has a power tail and all finite moments
while p1<1; this is a model of the bounds, NOT a Collatz orbit.
Neither this uniformity improvement nor exponent optimization
alone closes the missing p1=1 argument.

PRIMARY-SOURCE DISCOVERY (Tavily worked; no installation):
Hiroyuki Nashida, A power-saving bound, uniform in the endpoint,
for Collatz orbits that stay above a fixed barrier, revisionr8,
2026-09-27, DOI10.5281/zenodo.22986670.
https://github.com/harappa/collatz-fixed-barrier-power-saving
Pinned commit976fffb160744c56f1f26912f7bd23d195fe02d2.
The source states uniform power decay with explicit exponent
c_B/(160*log2) approximately3.5e-6 and an ineffective constant.
Publisher reports full kernel replay and only standard axioms;
THIS TURN DID NOT REPLAY THE EXTERNAL BUILD or adopt its fixed-
barrier theorem as a local proof input. The README says no human
expert review. Eight read source identities are saved in the
external-source-review.json; raw files remain temporarily under
/tmp/collatz-uniform-barrier-review. Existing independent PLD
replay is separate and does NOT verify this external package.

The external Explicit.lean stepHyp_nd_explicit gives exponent1/40
for LOGARITHMICALLY WEIGHTED odd windows[y,y^alpha], and Power.lean
plus Uniform.lean supply natural-count conversion with errors
O(v^-1+v^(-1/40)). These are DIFFERENT windows from the local law.
IF these external ingredients are adopted, our finite-range count
and their window conversion yield a separate CONDITIONAL rate
rho=r/81 by v=H^(40*r/81). Atzeta1/10 this is1/(4050*log2).
Do NOT substitute1/40 silently into the LOCAL uniform-dyadic
passage statement. Its c remains unspecified. No new external
toolchain, dependencies or credentials were needed.

VERIFICATION passed2026-11-21T00:46:29.828303+00:00:
- New standalone coreLean module compiled afresh, Lean4.33.1,
  compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Eleven roots: geometric_identity,geometric_cap,sum_scaled,
  recursion_telescope,geometric_recursion,base_and_error,
  rate_balance,rate_positive,rate_optimal,combine_errors,explicit_rate.
  All use only propext/Classical.choice/Quot.sound; no native.
  These are finite rational theorems with explicit hypotheses.
- Exact Python:7695sharp recurrence checks through index512;
  80rate balances,1360optimality comparisons,1200integer-power
  balances without floating-point roots,4coefficient1/81checks,
  3024two-atom tail comparisons. No new trajectory enumeration.
- Authenticated9record-minimum input manifest entries and2older
  natural-density entries. New manifest11entries, all rechecked.
  Eight cached external source hashes rechecked separately.
- Reproduce: python3 verify_uniform_minimum_bootstrap.py --threads 16

The initial candidate of using time-independent first-entry
distortion was ALREADY proved in docs/FINITE-PATH-PACKING.md:
finite simple paths have interval count<=256*L^sigma, sigma<19/20,
and reciprocal sum aboveY<8192*Y^(-1/20). Its fibre consequence
still sums over passage times; it does not remove that loss.
Do not present it again as new. This turn instead used scale
stability and balanced the existing finite-range bound.

NEXT: pursue information that distinguishes minimum one or
controls actual visits/relative predecessor masses; uniform
minimum moments alone do not control later escape. If using the
external numerical rate as certified, a separate source replay
is still required. No heavy process is live. Git index entries
retain SHA256a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea;
no staging, commit, reset or alteration of concurrent parent files.

2026-11-21 PREVIOUS MILESTONE: FIRST-PASSAGE DISTORTION WITHOUT A TIME CAP

New artifacts:
- docs/RECORD-MINIMUM-DESCENT.md
- lean/RecordMinimumTransfer.lean
- verify_record_minimum_transfer.py
- results/record-minimum-transfer/{verification.json,axioms.txt}
README and ATTEMPT, with reproduction, are updated.
The probability, interval-counting, sorting and asymptotic assembly
are WRITTEN, without independent review. Twenty-one supporting
arithmetic roots are KERNEL checked, with no native evaluation.
Finite Python checks are separate evidence, not an infinite proof.

IMPORTANT CONCURRENT UPDATE:
During this turn the power-saving files were substantially updated
by concurrent work, from the old square-root recursion to a stronger
DIRECT FIRST-PASSAGE argument. Read their CURRENT contents, not the
preceding memory headers. Their record passed at
2026-11-21T00:08:13.640405+00:00, with14kernel roots,8manifest entries.
They now prove WRITTEN polylogarithmic minima outside small exceptional
sets, using a linear first-passage transfer when N<=h, followed by
direct comparison of each later stage with the ORIGINAL sources.
The earlier exp((log X)^gamma), gamma>~.7487 conclusion is superseded.
The independent-review field still reads REVIEW-STATUS-PLACEHOLDER.
This turn read/reviewed the proof steps and built a further refinement;
it did not alter any of those concurrent files or fill that field.

The initially explored log-log-squared threshold from multiplying
record-stage losses was weaker than the new concurrent result. It was
replaced before verification by the current direct-transfer refinement.
Do not revive the abandoned weaker result as the strongest conclusion.

NEW WRITTEN FIRST-PASSAGE RESULT:
Let x belong to D_s=[2^(s-1),2^s), h=2^mu with1<=mu<s, and
tau_h(x) be the FIRST shortcut time below h. The landing lies in
D_mu=[h/2,h). For EVERY integer N>=1 and A subset D_mu,
  # {x in D_s:tau_h(x)<=N,Pass_h(x) in A}/|D_s|
       <=2*N^2*|A|/|D_mu|.
Unlike the parent lemma, this has NO N<=h hypothesis.

Proof: a first-entry trajectory has no repeated earlier states.
Sort its k odd inputs as v0<...<v_(k-1), so vi>=h+i. Then
  product_i (3vi+1)/(3vi)
       <=product_i (3h+i+1)/(3h+i)=1+k/(3h).
This is a LINEAR distortion bound, not exp(k/(3h)). Sorting and
connecting the product to the actual orbit are written; the generic
first-entry distinctness and the ranked product inequality are kernel
proved. This restriction is ONLY for an entry that exists, and does
not assert that every source enters.

Fix a timeu>=1 and targety in D_mu. For countk put
X_k=2^u*y/3^k, D=1+u/(3h), and X=2^s.
Sources lie in [X_k/D,X_k] intersect [X/2,X).
Only X/2<=X_k<DX occur. The X_k form a geometric sequence, so their
sum is <3DX/2. At mostu+1 count classes occur. Interval lengths give
  multiplicity(u,y)<=u+1+(3/2)*(D-1)*X
                    =u+1+uX/(2h)<=3uX/(2h).
Sum overu<=N and overy inA, then normalize. This actually gives
(3/2)N^2 times target density;2N^2 is used for convenience.
No uniqueness of the odd count is assumed. First passage can land
at an even state; this argument uses ALL shortcut states.

SHARPER WRITTEN DESCENT COUNT:
Use b=log_2(3),0<zeta<1/b-1/2,a=b*(1/2+zeta)<1,c=2*zeta^2,
N_s=ceil(3s/(1-a)). The parent's chain is
  k*(sigma)=floor((1/2+zeta)*(sigma-1)),
  sigma_next=ceil(b*k*)+2.
For integers s>m>=1+3/(1-a), the new bound is
  #{1<=x<2^s:min_(i<=N_s) T^i(x)>=2^m}
      <=[2*N_s^2/(1-exp(-c))]*2^s*exp(-c*m).
There is NO requirement2^(m+1)>=N_s.
Each stage's bad set is pulled back directly to the original sources
with cost<=2N_s^2. The active sigma_j-1 are DISTINCT integers>=m:
  sum_j exp(-c*(sigma_j-1))<=exp(-c*m)/(1-exp(-c)).
This removes the old extra factor s. Do not multiply losses from
successive stages.

Consequently, with r=2*zeta^2*log_2(e),
  #{x<=X:global_min(x)>H} <<_zeta X*(log X)^2*H^(-r).
For every A>0 and C>(A+2)/r, all but O(X/(log X)^A) starts attain
below (log_2 x)^C in O_zeta(log x) shortcut steps.
At zeta1/10 it suffices to take C>34.7*(A+2).
The power-saving conclusion retains every kappa<r*theta.
The note supplies the binomial tail from cosh(u)<=exp(u^2/2),
Markov, and lambda=4*zeta, so no new external probability input is
required. The real calculus and probability are not kernel formalized.

ADDITIONAL KERNEL ODD-RECORD RESULT:
For chronological positive gaps w leading to an odd z>0 no larger
than any earlier odd state, every suffix has3^j<=2^A_j, hence
  3*G(w)<=len(w)*2^total(w).
A strict record also forces3^n<2^t.
For fixed t,n,z, correctionsG=2^t*z-3^n*x are distinct in one
residue class, yielding3^(n+1)*multiplicity<=3^(n+1)+n*2^t.
This provides a separate arithmetic explanation of why record images
can have linear target transfer while unrestricted marked images do not.

VERIFICATION:
- Fresh sequential builds of SyracuseEnergy and RecordMinimumTransfer,
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
  21roots use only standard propext/Quot.sound/Classical.choice.
  Three closed comparisons are axiom-free. No native evaluation.
- Authenticated16context hash entries:8 current power-saving and8
  current central-moment barrier. The new manifest has9entries.
- All262143positive words of total<=18;79829 satisfy the suffix
  contraction condition.44207fibres/extremal target sets;worst9/13.
- Every odd source3..2^18-1 in its own binary annulus:131071starts,
  2228224shortcut steps,327157strict odd records,284641fibre bounds.
- Selected1572sources of65..1024bits,541030steps;1394good sources.
  These are selected large integers, not a larger verified interval.
- Actual first entries:425984start/threshold pairs,15272679shortcut
  steps,7694366distinct odd inputs,133824fixed(time,count,target)
  classes,268056extremal target-set checks.2381of those have N>h.
  Source blocks throughheight15,thresholdheights1..s-1,
  horizonlimits1,2,4,8,16,32,64,128,256. Fuel2048;exhaustion fails.
- 3424finite odd-record transfer bounds,1611nonempty proper targets,
  34360clock comparisons,264summed stage bounds.
- 2047exact rational binomial-tail comparisons throughlength2048.
- 44exact scale-chain/geometric-tail checks with rational rho9/10
  and10/11. These are generic algebra checks, NOT replacements for
  exp(-2*zeta^2) in the analytic theorem.
Final record passed2026-11-21T00:26:59.303597+00:00. Reproduce:
  python3 verify_record_minimum_transfer.py --threads 16

The concurrent parent update invalidated the old parent-record hash in
the central-moment manifest. Its source theorem was unchanged; its
link now points to Section5.3 of the current note. The central verifier
was rerun successfully at2026-11-21T00:22:14.821944+00:00, preserving
all prior scopes and authenticating the current parent. No concurrent
parent file was overwritten to repair the dependency.

REMAINING GAP / NEXT WORK:
At a fixed H the upper bound X*(log X)^2*H^(-r) eventually exceeds X.
Neither density-one convergence to1 nor universal descent follows.
The first-entry proof controls multiplicity by N^2 but does not make
the passage law nearly invariant or uniformly bounded as N grows.
Further work needs control of those actual passage-time/distortion
losses, or a new pointwise argument. Keep the separate native finite
CST-through19456 theorem and all previous limitations intact.
The generic central-mark exponent obstruction remains valid, but no
longer describes the best first-passage estimate.

WORKTREE:
HEAD at the last read remains55cdd14 ("finite proof added").
The staged-entry SHA256 is
a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
No assistant staging, commits, resets, index writes, subagents,
installations, credentials, external messages or web calls this turn.
Concurrent power-saving changes were preserved. Use --no-optional-locks.

