# Ergodicity on the profinite integers and uniform distribution of invariant sets

**Status, 2026-11-21: written theorems resting on external inputs.**
The finite arithmetic is kernel checked
([`lean/ProfiniteErgodicity.lean`](../lean/ProfiniteErgodicity.lean),
22 roots). The affine-pair arithmetic in Propositions 2.6 and 2.7 has
19 additional kernel roots in
[`lean/SyracuseCollision.lean`](../lean/SyracuseCollision.lean), with a
[separate verification record](../results/syracuse-collision/verification.json).
The equal-exponent calculation in Propositions 2.8 and 2.9 has 15
further arithmetic roots in
[`lean/SyracuseDiagonal.lean`](../lean/SyracuseDiagonal.lean), with
[its own record](../results/syracuse-diagonal/verification.json).
The unrestricted energy bound in Proposition 2.10 has 12 supporting
roots in [`lean/SyracuseEnergy.lean`](../lean/SyracuseEnergy.lean), with
[a further record](../results/syracuse-energy/verification.json).
The canonical-residue transfer in Section 8 has 14 additional roots in
[`lean/HorizonTransfer.lean`](../lean/HorizonTransfer.lean) and
[a separate record](../results/horizon-transfer/verification.json).
Exact rational and integer checks and statistical
illustrations are in
[`src/bin/verify-profinite-ergodicity.rs`](../src/bin/verify-profinite-ergodicity.rs) with
[this record](../results/profinite-ergodicity/verification.json).
The measure-theoretic arguments below are written mathematics and are
not machine checked. Theorems 1 to 7 and Propositions 8.1, 8.3 and 8.4 use
Proposition 1.14 of Tao's paper as an external theorem that was not
replayed here. Corollary 6.4
and the remark after Theorem 5 also use the external positive
predecessor density theorem. Two remarks, after Corollary 6.2 and in
Section 8, use this project's written and unchecked minimum law.
Three independent adversarial readings of earlier parts were recorded
on 2026-11-20, as detailed in Section 9, and their corrections are
incorporated. The new Propositions 2.6 to 2.11, the revised Proposition
8.1 and Propositions 8.3 and 8.4 have been checked by
the authoring assistant and the finite verifier; they have not had an
independent review. A review is not a certification.
**The Collatz conjecture remains unresolved**, and
Section 8 explains why results of this type cannot settle it alone.
No priority is claimed. Propositions 2.10 and 2.11 reconstruct a method
and result from Naoufal El Jaouhari's October 2026 manuscript, cited
below; its companion Lean development was inspected but not replayed.

## 0. Results

Let \(T(n)=n/2\) for even \(n\) and \(T(n)=(3n+1)/2\) for odd \(n\).

1. **Absolute continuity.** The law of Tao's three-adic Syracuse variable
   is absolutely continuous with respect to Haar measure on
   \(\mathbb Z_3\). Its finite-level densities converge in \(L^1\) and
   are uniformly integrable. This is immediate from Tao's fine-scale
   mixing. The level densities are unbounded in \(L^2\)
   (Proposition 2.4, by an exact recursion and with no external
   input), so the density is not square integrable: the second moment
   sits exactly at the critical point. With the absolute continuity
   above, the squared norms grow at least linearly. They grow at most
   quadratically by Proposition 2.10, which covers all exponent words
   without a mixing input. Combining that upper bound with Tao's
   mixing proves convergence in every \(L^p\), \(1\le p<2\), faster
   than every inverse power of the depth (Proposition 2.11).
   By contrast, if the gap law is tilted so that odd steps have
   frequency above \(\theta_c\approx0.6091\), the corresponding
   three-adic law is singular. Divergent orbits, and cycles with
   minimum at least nine, have odd-step frequencies on that side.
2. **Liouville property.** Bounded harmonic functions of the random
   affine chain \(y\mapsto y/2\), \(y\mapsto(3y+1)/2\) on
   \(\mathbb Z_3\times\prod_{p\ge5}\mathbb Z_p\) are almost everywhere
   constant.
3. **Ergodicity.** \(T\) extends to a nonsingular map of the profinite
   integers \(\widehat{\mathbb Z}\) that is ergodic for Haar measure:
   an invariant Borel set has measure zero or one. The map does not
   preserve Haar measure and is not conservative. It has exactly one
   absolutely continuous invariant probability, and the orbit of
   Haar-almost every profinite integer is equidistributed for it. The
   same ergodicity holds for the extensions that record a
   stopping-time residue, an irrational rotation, or the logarithmic
   scale.
4. **Uniform distribution.** Every set of positive integers that is
   invariant under \(T\) in both directions has the same density in
   every residue class, for every generalized limit taken along long
   logarithmic windows. This covers the basin of one, the set of
   nonconvergent starts, every coalescence component, and every
   predecessor set. If such a set has logarithmic density \(\delta\),
   then its part in any class modulo \(M\) has logarithmic density
   \(\delta/M\). No natural density inside a residue class is
   asserted.
5. **Consequences.** Inside the basin of one the total stopping time is
   uniformly distributed modulo every \(q\), jointly with every residue
   class of the start. Invariant sets are also uniformly distributed
   against irrational rotations, and their counting ratios have no
   log-periodic component.
6. **A one-class criterion.** Positive lower natural density of an
   invariant set passes to each of its residue classes. With the
   external positive predecessor density theorem, the conjecture is
   therefore equivalent to: in at least one residue class, convergent
   starts have relative upper natural density one.

7. **The horizon.** For \(n<2^s\) the iterate \(T^s(n)\) is the least
   non-negative residue of a three-adic class modulo \(3^j\) (kernel
   checked). What an integer orbit does after that time is a question
   about the position of three-adic residues on the real line, which
   none of the results above addresses. For the least integer with
   given Syracuse valuations, weighted by the Haar measure of its
   class, the next \(L\le(1-\varepsilon)n\log_2 3\) parities are
   within \(O_{A,\varepsilon}(n^{-A})\) of fair coins in total
   variation. More precisely this distance tends to zero exactly
   when \(2^L/3^n\to0\) (Proposition 8.3, using Tao's Proposition
   1.14). This is a marginal continuation law; conditioning on the
   entire earlier valuation word makes the continuation deterministic.
   A further counting argument gives an upper bound for rare events
   in a linear block beyond the binary horizon for uniform integer
   starts, and hence concentration of its odd-step frequency
   (Proposition 8.4). It still leaves individual exceptions possible.

## 1. The map on the profinite integers

Write
\[
 \widehat{\mathbb Z}=\mathbb Z_2\times\mathbb Z_3\times Z',\qquad
 Z'=\prod_{p\ge5}\mathbb Z_p,
\]
with Haar probability measures \(\lambda_2,\lambda_3,\lambda'\) and
\(\lambda=\lambda_2\otimes\lambda_3\otimes\lambda'\). For
\(x\in\widehat{\mathbb Z}\) let \(\varepsilon(x)\in\{0,1\}\) be its
residue modulo two and put
\[
 T(x)=\begin{cases}x/2,&\varepsilon(x)=0,\\(3x+1)/2,&\varepsilon(x)=1.\end{cases}
\]
Division by two is well defined on \(2\widehat{\mathbb Z}\). On the
factors where two is invertible define the **branch maps**
\[
 A_0(y)=\frac y2,\qquad A_1(y)=\frac{3y+1}2 .
\]
Then \(T(x_2,y)=(T_2x_2,A_{\varepsilon(x_2)}y)\), where \(T_2\) is the
map on \(\mathbb Z_2\). Thus \(T\) is a skew product over \(T_2\).

**Lemma 1.1 (Bernoulli base).** The parity sequence
\(x_2\mapsto(\varepsilon(T_2^kx_2))_{k\ge0}\) is a bijection from
\(\mathbb Z_2\) to \(\{0,1\}^{\mathbb N}\) carrying \(\lambda_2\) to the
fair coin measure and \(T_2\) to the shift. This is classical
(Terras, Everett, Lagarias): the first \(t\) parities and the residue
modulo \(2^t\) determine each other.

**Lemma 1.2 (nonsingularity).** Let
\(C=\{x:x_3\equiv2\pmod 3\}\). Every \(m\) has the even preimage
\(2m\); it has an odd preimage exactly when \(m\in C\), namely
\((2m-1)/3\). Consequently, for Borel \(B\),
\[
 \lambda(T^{-1}B)=\tfrac12\lambda(B)+\tfrac32\lambda(B\cap C),
 \qquad \tfrac12\lambda(B)\le\lambda(T^{-1}B)\le2\lambda(B).
\]
Null sets are preserved in both directions. Haar measure is not
invariant. The integer statements are the kernel roots `even_preimage`,
`odd_preimage` and `preimage_classification`.

For a finite parity word \(w=(\varepsilon_0,\ldots,\varepsilon_{t-1})\)
with \(j=j(w)\) odd letters, put
\(A_w=A_{\varepsilon_{t-1}}\circ\cdots\circ A_{\varepsilon_0}\). On
\(\mathbb Z_3\),
\[
 A_w(y)=\frac{3^{j}y+c_w}{2^{t}},
\]
so \(A_w\) maps \(\mathbb Z_3\) onto one coset
\(\beta_w+3^{j}\mathbb Z_3\) and scales Haar measure by \(3^{-j}\). On
\(Z'\) it is a Haar-preserving bijection. The integer form is
`iter_class`: a class modulo \(2^tM\) is carried, with the same
parameter, onto a class modulo \(3^{j}M\); `iter_residue` is the
resulting three-adic contraction.

## 2. Absolute continuity of the Syracuse law

Let \(a_1,a_2,\ldots\) be independent with
\(\mathbf P(a_i=k)=2^{-k}\), \(k\ge1\). Following Tao, put
\[
 F_n(a_1,\ldots,a_n)=\sum_{m=1}^n3^{n-m}2^{-(a_m+\cdots+a_n)},\qquad
 \mathrm{Syr}_n=F_n(a_1,\ldots,a_n)\bmod 3^n .
\]
By Tao's (1.23), \(\mathrm{Syr}_n\bmod3^k\) has the law of
\(\mathrm{Syr}_k\) for \(k\le n\). Hence there is a Borel probability
measure \(\nu\) on \(\mathbb Z_3\), the law of his variable
\(\mathrm{Syrac}(\mathbb Z_3)\), with
\(\nu(x+3^n\mathbb Z_3)=\mathbf P(\mathrm{Syr}_n=x)\). Put
\[
 \rho_n(x)=3^n\,\nu(x+3^n\mathbb Z_3).
\]

**External input (Tao, Proposition 1.14).** For every fixed \(A>0\)
and all \(1\le m\le n\),
\[
 \|\rho_n-\rho_m\|_{L^1(\lambda_3)}
 =\sum_{Y\bmod3^n}\Bigl|\mathbf P(\mathrm{Syr}_n=Y)
        -3^{m-n}\mathbf P(\mathrm{Syr}_m=Y\bmod3^m)\Bigr|
 \ll_A m^{-A}.
\]
The left side is his quantity \(\mathrm{Osc}_{m,n}\). Theorem 1 and
the ergodic arguments need only its uniform decay as \(m\to\infty\);
Proposition 2.11 uses the all-orders rate. [Tao, *Almost all orbits of the Collatz map attain almost
bounded values*](https://arxiv.org/abs/1909.03562).

**Theorem 1.** The measure \(\nu\) is absolutely continuous with
respect to \(\lambda_3\). The functions \(\rho_n\) converge in
\(L^1(\lambda_3)\) to \(\rho=d\nu/d\lambda_3\), and \(\{\rho_n\}\) is
uniformly integrable.

*Proof.* The sequence is Cauchy in \(L^1\), so it has a limit
\(\rho\ge0\). For a coset \(B\) of \(3^k\mathbb Z_3\) and \(n\ge k\),
\(\nu(B)=\int_B\rho_n\,d\lambda_3\); let \(n\to\infty\). The two
measures agree on a generating algebra. A sequence convergent in
\(L^1\) is uniformly integrable. \(\square\)

**Remark 2.1 (the critical second moment).** Start the branch chain
from Haar measure on \(\mathbb Z_3\) and run it for \(t\) steps. Its
density is
\(\varrho_t=\sum_w2^{-t}3^{j(w)}\mathbf 1_{\beta_w+3^{j(w)}\mathbb Z_3}\)
and
\[
 \|\varrho_t\|_2^2=\sum_{w,w'}4^{-t}3^{\min(j,j')}
     \mathbf 1[\beta_w\equiv\beta_{w'}\bmod 3^{\min(j,j')}].
\]
The diagonal part \(w=w'\) equals
\(\sum_w4^{-t}3^{j(w)}=\bigl(\tfrac14+\tfrac34\bigr)^t=1\) for every
\(t\) (kernel root `weightSum_eq`). In probabilistic terms
\(\mathbf E[3^{j}2^{-t}]=\bigl(\tfrac12(\tfrac12+\tfrac32)\bigr)^t=1\):
the arithmetic mean of the multiplier of \(T\) is one. For \(qx+1\)
the same sum is \(((1+q)/4)^t\), so \(q=3\) is the only case in which
the second moment is critical. Exact rational arithmetic gives
\(\|\varrho_t\|_2^2=1.5,\,1.75,\,2.25,\ldots,7.2696\) for
\(t=1,\ldots,16\), and \(\|\rho_m\|_2^2=1.667,\ldots,7.2725\) for
\(m=1,\ldots,13\) (exact through \(m=6\), floating point beyond),
increasing by about \(0.36\) per step and \(0.47\) per level.
Proposition 2.4 proves that \(\rho\notin L^2\); nothing below depends
on it. The level-to-level \(L^1\) distances decrease
from \(0.476\) to \(0.140\) over the same range. These small levels
do not exhibit the Cauchy property on their own and are no evidence
for the external proposition; they only do not contradict it. No
asymptotic rate is asserted from these numbers.

**Proposition 2.2 (tilted laws are singular above a threshold).** For
\(0<\theta<1\) let \(\nu_\theta\) be the law of
\(\sum_{i\ge0}3^i2^{-(a_1+\cdots+a_{i+1})}\in\mathbb Z_3\) with
independent gaps \(\mathbf P(a_i=k)=\theta(1-\theta)^{k-1}\),
\(k\ge1\). Equivalently the shortcut parities are independent with odd
probability \(\theta\); the case \(\theta=\tfrac12\) is \(\nu\). Let
\(H_2\) be the binary entropy and let \(\theta_c\approx0.6091\) be the
unique solution in \((0,1)\) of \(H_2(\theta)=\theta\log_23\). If
\(\theta>\theta_c\), then \(\nu_\theta\) is singular with respect to
\(\lambda_3\), and its level densities \(\rho^\theta_n\) satisfy
\(\lim_{n\to\infty}\|\rho^\theta_n-\rho^\theta_m\|_1=2\) for every
fixed \(m\).

*Proof.* The terms with \(i\ge m\) are divisible by \(3^m\), so the
residue of the series modulo \(3^m\) depends only on
\(a_1,\ldots,a_m\). Hence the ball \(y+3^m\mathbb Z_3\) around the
point \(y\) coded by \((a_i)\) has \(\nu_\theta\)-measure at least
\(\theta^m(1-\theta)^{a_1+\cdots+a_m-m}\). One gap has entropy
\(H_2(\theta)/\theta\) bits, so by the strong law this lower bound is
\(2^{-m(H_2(\theta)/\theta+o(1))}\) almost surely. The Haar measure of
the ball is \(2^{-m\log_23}\). The function
\(H_2(\theta)-\theta\log_23\) is concave, vanishes at \(0\), is
positive at \(\tfrac12\) and negative at \(1\), so it is negative
exactly for \(\theta>\theta_c\). For such \(\theta\) the ratio
\(\rho^\theta_m(y)\) tends to infinity at \(\nu_\theta\)-almost every
\(y\). The level densities form a nonnegative martingale for
\(\lambda_3\); it converges \(\lambda_3\)-almost everywhere to a
finite limit, which is the density of the absolutely continuous part
of \(\nu_\theta\). So the set where \(\rho^\theta_m\to\infty\) is
\(\lambda_3\)-null, and it carries \(\nu_\theta\). Hence
\(\nu_\theta\) is singular,
\(\rho^\theta_n\to0\) \(\lambda_3\)-almost everywhere, and
\(\|\rho^\theta_n-\rho^\theta_m\|_1
=2-2\int\min(\rho^\theta_n,\rho^\theta_m)\,d\lambda_3\to2\) by
dominated convergence. \(\square\)

**Remark 2.3 (non-descending regimes are on the singular side).**
Let \(n_t=T^t(n_0)\) have \(j\) odd steps among the first \(t\). Then
\(n_t=n_02^{-t}\prod(3+1/n_i)\), the product over the odd steps
\(i<t\). On a divergent orbit \(n_t\ge1\) and \(n_i\to\infty\), so the
lower frequency of odd steps is at least \(\log_32\approx0.6309\). On
a cycle with minimum \(n_0\) and length \(t\),
\(2^t=\prod(3+1/n_i)\le(3+1/n_0)^j\), so the frequency is at least
\(1/\log_2(3+1/n_0)\). Both exceed \(\theta_c\) once \(n_0\ge9\). So
for the parity statistics of such orbits the three-adic law is
singular and the fine-scale mixing of the external proposition has no
analogue: the oscillation it bounds tends to its maximal value instead
of zero. In information terms, one odd step adds one ternary digit,
\(\log_23\) bits, while the gap sequence supplies
\(H_2(\theta)/\theta\) bits per odd step. Above capacity distinct
histories must merge, and merging is what produces mixing; below
capacity the residue retains the history.

Floating-point level densities for \(m\le11\) are consistent with
the proposition, with a caution. The statistic that tracks it is the
distance to a fixed level, \(\|\rho^\theta_m-\rho^\theta_1\|_1\). At
\(m=11\) it is \(0.178\) for \(\theta=0.2\), stationary from \(m=6\)
on, and \(0.82,\,1.14,\,1.34,\,1.72,\,1.96\) for
\(\theta=0.5,\,0.58,\,0.6309,\,0.75,\,0.9\), still increasing in
each case. The level-to-level distances decay geometrically at
\(\theta=0.2\) and only slowly elsewhere: from \(m=2\) to \(m=11\)
they go from \(0.476\) to \(0.164\) at \(\theta=0.5\), from
\(0.544\) to \(0.336\) at \(0.58\), from \(0.607\) to \(0.470\) at
\(0.6309\), from \(0.835\) to \(0.792\) at \(0.75\), and stay near
\(1.13\) at \(0.9\). At these levels neither statistic locates
\(\theta_c\): the control value \(0.58\), where absolute continuity
is expected, looks like its neighbours above the threshold. Growth of
the squared \(L^2\) norm is no signature of singularity either,
because the diagonal term alone gives
\(\|\rho^\theta_m\|_2^2\ge(3\theta/(2-\theta))^m\), which grows for
every \(\theta>\tfrac12\). Absolute continuity for
\(\theta<\theta_c\), \(\theta\ne\tfrac12\), is expected and not
proved here.

The remark is an interpretation: an exceptional orbit is one parity
sequence, not a sample from a tilted coin. It does identify one
concrete reason why the almost-all method does not reach the
exceptional set. Sections 3 to 6 use uniform integrability, and
uniform integrability fails for these tilts.

**Proposition 2.4 (the level densities are unbounded in \(L^2\)).**
Put \(\rho_0=1\) and let \(\vartheta(x)=4x+1\), a Haar-preserving
bijection of \(\mathbb Z_3\). For every \(n\ge0\),
\[
 \|\rho_{n+1}\|_2^2=\|\rho_n\|_2^2
   +2\sum_{d\ge1}4^{-d}\int\rho_n\,(\rho_n\circ\vartheta^d)\,d\lambda_3 .
\]
Consequently \(\sup_n\|\rho_n\|_2=\infty\): the law \(\nu\) has no
square-integrable density. This uses no external input. With Theorem
1,
\[
 \liminf_{n\to\infty}\bigl(\|\rho_{n+1}\|_2^2-\|\rho_n\|_2^2\bigr)
 \ge2\sum_{d\ge1}4^{-d}\int\rho\,(\rho\circ\vartheta^d)\,d\lambda_3>0 ,
\]
so there are \(c>0\) and \(m_0\) with
\(\|\rho_n-\rho_m\|_2^2=\|\rho_n\|_2^2-\|\rho_m\|_2^2\ge c\,(n-m)\) for
\(n\ge m\ge m_0\). The external proposition has no counterpart in
\(L^2\).

*Proof.* Tao's Lemma 1.12 gives
\(\mathbf P(\mathrm{Syr}_{n+1}=y)=\sum_a2^{-a}\,
\mathbf P(\mathrm{Syr}_n=(2^ay-1)/3)\), the sum over \(a\ge1\) with
\(2^ay\equiv1\) modulo three. So \(\rho_{n+1}=\mathcal L\rho_n\) with
\[
 (\mathcal Lf)(y)=3\sum_{a\ge1,\ 2^ay\equiv1\,(3)}2^{-a}
     f\!\left(\frac{2^ay-1}3\right).
\]
For \(y\in3\mathbb Z_3\) the sum is empty. For a unit \(y\) the
admissible exponents are \(a_0,a_0+2,a_0+4,\ldots\), with \(a_0=1\) if
\(y\equiv2\) and \(a_0=2\) if \(y\equiv1\) modulo three, and
\((2^{a+2}y-1)/3=\vartheta((2^ay-1)/3)\)
(`syracuse_preimage_shift`). Hence
\[
 \mathcal Lf=\mathcal L_0g,\qquad g=\sum_{d\ge0}4^{-d}f\circ\vartheta^d,
 \qquad(\mathcal L_0g)(y)=3\cdot2^{-a_0(y)}\,
   g\!\left(\frac{2^{a_0(y)}y-1}3\right)
\]
on units, and \(\mathcal L_0g=0\) on \(3\mathbb Z_3\). The map
\(y\mapsto(2y-1)/3\) carries \(2+3\mathbb Z_3\) onto \(\mathbb Z_3\)
and multiplies Haar measure by three, and so does
\(y\mapsto(4y-1)/3\) on \(1+3\mathbb Z_3\). Therefore
\(\|\mathcal L_0g\|_2^2=\tfrac13(\tfrac94+\tfrac9{16})\|g\|_2^2
=\tfrac{15}{16}\|g\|_2^2\). Composition with \(\vartheta\) is unitary
on \(L^2\), so for real \(f\)
\[
 \|g\|_2^2=\sum_{d,d'\ge0}4^{-d-d'}\langle f\circ\vartheta^d,
   f\circ\vartheta^{d'}\rangle
 =\tfrac{16}{15}\sum_{e\in\mathbb Z}4^{-|e|}\langle f,f\circ\vartheta^e\rangle,
\]
and
\[
 \|\mathcal Lf\|_2^2=\|f\|_2^2
   +2\sum_{d\ge1}4^{-d}\langle f,f\circ\vartheta^d\rangle .
\]
With \(f=\rho_n\) this is the identity. It also shows
\(\|\mathcal Lf\|_2^2\le\tfrac53\|f\|_2^2\), and
\(\|\mathcal Lf\|_1\le\|f\|_1\) is clear.

Let \(\rho\ge0\) with \(\int\rho=1\) satisfy \(\rho=\mathcal L\rho\)
almost everywhere, and put \(Z=\{\rho>0\}\),
\(Z^+=\bigcup_{d\ge0}\vartheta^{-d}Z\). By the factorization, for a
unit \(y\) one has \(\rho(y)>0\) exactly when
\((2^{a_0(y)}y-1)/3\in Z^+\), and \(\rho=0\) on \(3\mathbb Z_3\). The
two maps above divide Haar measure by three in the other direction,
so \(\lambda_3(Z)=\tfrac23\lambda_3(Z^+)\). If
\(\lambda_3(Z\cap\vartheta^{-1}Z)=0\), then
\(\lambda_3(Z^+)\ge\lambda_3(Z\cup\vartheta^{-1}Z)=2\lambda_3(Z)\) and
\(\lambda_3(Z)\ge\tfrac43\lambda_3(Z)\), so \(\lambda_3(Z)=0\), which
is impossible. Hence
\(I_1=\int\rho\,(\rho\circ\vartheta)\,d\lambda_3>0\).

Suppose \(\sup_n\|\rho_n\|_2<\infty\). By (1.23), \((\rho_n)\) is a
martingale for the filtration of cosets, so it converges almost
everywhere and in \(L^2\) to some \(\rho\in L^2\), and \(\nu=\rho\lambda_3\)
as in the proof of Theorem 1. Since \(\mathcal L\) is bounded on
\(L^2\), \(\rho=\lim\mathcal L\rho_n=\mathcal L\rho\). By the
previous paragraph and Fatou's lemma,
\(\liminf_n\int\rho_n(\rho_n\circ\vartheta)\ge I_1>0\), so the
identity gives
\(\|\rho_{n+1}\|_2^2-\|\rho_n\|_2^2\ge\tfrac12\int\rho_n(\rho_n\circ\vartheta)
\ge I_1/4\) for all large \(n\). This contradicts the assumption.

With Theorem 1, \(\rho_n\to\rho\) in \(L^1\), and almost everywhere
because a non-negative martingale converges almost everywhere. As
\(\mathcal L\) contracts \(L^1\), again \(\rho=\mathcal L\rho\).
Fatou's lemma, applied to each inner product and to the sum over
\(d\), gives the lower bound for the increments, which is at least
\(I_1/2\). The differences \(\rho_{k+1}-\rho_k\) are orthogonal,
which gives the last formula. \(\square\)

Exact rational arithmetic confirms the identity for \(n\le5\), where
the increments are
\(0.6667,\,0.4762,\,0.4616,\,0.4642,\,0.4655,\,0.4662\). In floating
point they stay between \(0.465\) and \(0.470\) through level \(13\),
and \(\int\rho_n(\rho_n\circ\vartheta)\) increases from \(0.667\) to
about \(0.73\). Whether the growth is exactly linear is not decided
here. The proposition explains Remark 2.1: the weights \(2^{-a}\) of
the Syracuse steps and their contraction ratio \(\tfrac13\) satisfy
\(3\sum_a4^{-a}=1\), so the second moment sits exactly at the critical
point, and a second-moment argument cannot prove Theorem 1.

**Proposition 2.5 (a second-moment condition that would replace the
external input).** Put
\(\Delta_n=\|\rho_n\|_2^2-\|\rho_{n-1}\|_2^2\) and
\(\mu_s=3^s/(2^{1+s}-1)\). Then \(\mu_s<1\) for \(0<s<1\), and for
\(0<s\le1\) and \(n\ge1\),
\[
 \|\rho_n\|_{1+s}^{1+s}\le\mu_s^{\,n}+\sum_{j=1}^n\mu_s^{\,n-j}\Delta_j^{\,s}.
\]
Consequently, if \(\sup_n\Delta_n<\infty\), then
\(\sup_n\|\rho_n\|_p<\infty\) for every \(p<2\), and Theorem 1 holds
without the external proposition, with \(\rho\in L^p\) for every
\(p<2\). The hypothesis \(\sup_n\Delta_n<\infty\) is not proved here.
With Tao's input retained, Proposition 2.11 below proves the same
\(L^p\) membership by a different argument; it does not establish
this hypothesis or remove the external dependency.

*Proof.* The function \(2^{1+s}-1-3^s\) vanishes at \(s=0\) and
\(s=1\) and is concave, because
\(2^{1+s}(\log2)^2<3^s(\log3)^2\) for \(s\ge0\); so it is positive
between, which is \(\mu_s<1\). Let \(X_n=F_n(a_1,\ldots,a_n)\bmod3^n\).
Then \(X_n=(3X_{n-1}+1)2^{-a_n}\), \(X_n\) has the law of
\(\mathrm{Syr}_n\), and \(a_n\) is independent of \(X_{n-1}\). Put
\(R_n=\rho_n(X_n)\) and \(R_0=1\), so that
\(\mathbf E\,R_n^{\,s}=\int\rho_n^{1+s}\,d\lambda_3\). In
\(\rho_n=\mathcal L\rho_{n-1}\), evaluated at \(y=X_n\), the
admissible exponents are those congruent to \(a_n\) modulo two, and
the term \(a=a_n\) is \(3\cdot2^{-a_n}\rho_{n-1}(X_{n-1})\). Hence
\[
 R_n=M_nR_{n-1}+D_n,\qquad M_n=3\cdot2^{-a_n},
\]
where \(D_n\ge0\) is the sum of the other terms. The variable \(M_n\)
is independent of \(R_{n-1},D_1,\ldots,D_{n-1}\), with
\(\mathbf E\,M_n=1\) and \(\mathbf E\,M_n^{\,s}=\mu_s\). Taking
expectations, \(\mathbf E\,D_n=\Delta_n\). Unrolling,
\[
 R_n=\prod_{i\le n}M_i+\sum_{j=1}^n\Bigl(\prod_{i=j+1}^nM_i\Bigr)D_j .
\]
Since \(t\mapsto t^s\) is subadditive and concave,
\(\mathbf E\,R_n^{\,s}\le\mu_s^{\,n}+\sum_j\mu_s^{\,n-j}\,\mathbf E\,D_j^{\,s}\)
and \(\mathbf E\,D_j^{\,s}\le\Delta_j^{\,s}\). If \(\Delta_j\le\Delta\)
for all \(j\), the right side is at most \(1+\Delta^s/(1-\mu_s)\). A
martingale bounded in \(L^p\), \(p>1\), is uniformly integrable and
converges in \(L^p\); its limit is the density of \(\nu\) as in the
proof of Theorem 1. \(\square\)

At \(s=1\) the inequality is an equality. The quantity \(\Delta_n\) is
a collision probability: \(\Delta_n=3^n\,\mathbf P(E_n)\), where
\(E_n\) is the event that two independent copies of \(\mathrm{Syr}_n\)
coincide while their last exponents \(a_n\) differ. The computed values of \(\Delta_n\) lie
between \(0.46\) and \(0.48\) for \(2\le n\le13\), and the inequality
was checked on those levels for \(s=0.25,\,0.5,\,0.75\). So the
dependence of Theorems 1 to 7 on fine-scale mixing would be removed by
a bound \(O(3^{-n})\) for collisions of two independent Syracuse
variables with different last exponents. That is a statement about
second moments only, although by Proposition 2.4 the full second
moment is unbounded. By part 1 of Proposition 8.1 two tuples of
exponents collide modulo \(3^n\) exactly when the least odd integers
with these valuations have the same \(n\)-th odd iterate, so
\(\Delta_n\) weighs first meetings of integer orbits at equal counts
of odd steps. In floating point the overlaps
\(\int\rho_n(\rho_n\circ\vartheta^e)\,d\lambda_3\) at level \(13\) are
\(0.727,\ 0.473,\ 1.237,\ 2.111,\ 2.362\) for \(e=1,2,3,9,27\); they
change by less than \(0.002\) from level \(12\), and they grow with
the power of three dividing \(e\), as a logarithmic singularity at
\(e=0\) would give. These are observations, not bounds.

**Proposition 2.6 (the affine-pair recurrence and its arithmetic
invariant).** Write \(E_n=\|\rho_n\|_2^2\), with \(E_0=1\). A normalized
state \(s=(p,q,c)\) represents
\[
 2^p v=2^q u+c,\qquad p,q\ge0,\quad \min(p,q)=0,\quad c\in\mathbb Z.
\]
Here \(u=1+3x\) and \(v=1+3y\); these are coordinates for two
independent Syracuse variables, not two successive iterates of one
integer. Let \(X_n,Y_n\) be independent copies of \(\mathrm{Syr}_n\),
and set
\[
 J_n(s)=3^n\mathbf P\bigl(2^p(1+3Y_n)
       \equiv2^q(1+3X_n)+c\pmod{3^{n+1}}\bigr).
\]
The state is **compatible** when \(3\mid2^q+c-2^p\). Otherwise
\(J_n(s)=0\) for every \(n\). For a compatible state put
\(d=(2^q+c-2^p)/3\). Given \(a,b\ge1\), define
\[
 h=\min(p+a,q+b),\qquad
 s_{a,b}=(p+a-h,\ q+b-h,\ 2^{a+b-h}d).
\]
Then for \(n\ge1\),
\[
 J_n(s)=3\sum_{a,b\ge1}2^{-a-b}J_{n-1}(s_{a,b}),
 \qquad J_0(s)=\mathbf1_{3\mid2^q+c-2^p}.                 \tag{2.6}
\]
Incompatible children contribute zero. For the identity state
\(\mathrm{id}=(0,0,0)\), \(J_n(\mathrm{id})=E_n\); for the rotation
state \(s_e=(0,2e,0)\),
\[
 J_n(s_e)=I_e(n):=\int\rho_n(x)\rho_n(\vartheta^e x)\,d\lambda_3(x).
\]
The coefficients in (2.6) form a positive transfer operator, with
total weight three before killing incompatible children. It is not
a probability transition kernel.

Call a state **separated** if it is normalized, its offset \(c\) is
even, and it is not \(\mathrm{id}\). Every child of a compatible
separated state is separated. In particular, starting at any
\(s_e\), \(e\ge1\), no finite sequence of legal transitions reaches
the identity state. This last assertion is kernel checked at all
depths by `rotation_never_identity`.

*Proof.* If the state is compatible, division by \(2^p\) gives
\(y=\Phi_s(x)\), where
\[
 \Phi_s(x)=2^{q-p}x+\frac{2^q+c-2^p}{3\cdot2^p}.
\]
This is an affine Haar-preserving bijection of \(\mathbb Z_3\).
Consequently \(J_n(s)=\int\rho_n(\rho_n\circ\Phi_s)\). For \(s_e\)
the map is \(4^e x+(4^e-1)/3=\vartheta^e x\).

In the \(u\) coordinate a Syracuse branch is
\(u=1+3\cdot2^{-a}u'\), and similarly
\(v=1+3\cdot2^{-b}v'\). Substituting these in the relation, dividing
by three, and then multiplying by \(2^{a+b-h}\) gives
\[
 2^{p+a-h}v'=2^{q+b-h}u'+2^{a+b-h}d.
\]
The modulus decreases from \(3^{n+1}\) to \(3^n\). Independence of
the two geometric exponents therefore gives (2.6), including the
factor three. The coefficient identities after clearing denominators
are kernel checked by `advance_coefficients`.

Since \(\min(p,q)=0\) and \(a,b\ge1\), \(h<a+b\), so the new
offset is even. If a child is the identity, its offset is zero,
hence \(d=0\) and \(2^q+c=2^p\). If exactly one of \(p,q\) is zero,
this equality contradicts the evenness of \(c\). Thus \(p=q=0\) and
\(c=0\), so the parent was already the identity. Induction proves
the assertion. The kernel checks normalization, evenness, this
cancellation argument and the induction. No measure theory is part
of that kernel proof. ∎

**Proposition 2.7 (unbounded overlaps are reachable from the target
rotation).** There is no constant bounding \(J_m(s)\) simultaneously
over all \(m\) and all separated states reachable from \(s_1=(0,2,0)\).
In fact this already fails on its children after one transition.

More precisely, for \(n\ge1\) put
\[
 b_n=3^n,\qquad t_n=(0,1,2^{b_n}),\qquad r=(0,1,-1).
\]
The pair of exponents \((a,b)=(b_n+1,b_n)\) sends \(s_1\) to \(t_n\).
All \(t_n\) are separated, but
\[
 \begin{split}
 J_n(t_n)=J_n(r)
 &=\int\rho_n(x)\rho_n(2x)\,d\lambda_3(x)\\
 &=\tfrac12 E_{n-1}+\tfrac54(E_n-E_{n-1})
 =\frac{5E_n-3E_{n-1}}4
 \ \ge\ \tfrac12E_{n-1}.                              \tag{2.7}
 \end{split}
\]
By Proposition 2.4 this is unbounded, without using Tao's mixing
theorem. With that external theorem the lower bound is at least
linear for all sufficiently large \(n\).

*Proof.* At \(s_1\) one has \(d=1\), and the formula in Proposition
2.6 gives \((s_1)_{b+1,b}=(0,1,2^b)\). Also
\[
 2^{3^n}\equiv-1\pmod{3^{n+1}}.                         \tag{2.8}
\]
For completeness, if \(x+1=3mz\), then
\[
 x^3+1=9m\,z(3m^2z^2-3mz+1).
\]
Starting at \(2+1=3\), this proves (2.8) by induction. These
identities, the single transition from \(s_1\), and the resulting
congruence of affine relations are kernel checked by
`power_three_minus_one`, `rotation_reaches_alias` and
`reachable_alias_congruence`.

Equation (2.8) makes \(t_n\) and \(r\) identical modulo the modulus
\(3^{n+1}\) used to define \(J_n\). For \(r\), \(\Phi_r(x)=2x\).
Its children have zero offset and slope \(2^{1+b-a}\) in the
\(u\) coordinate. Only even exponents \(1+b-a\) are compatible.
The total coefficient of the identity children \(a=b+1\) is
\(3\sum_{b\ge1}2^{-(b+1)-b}=1/2\). For \(e\ge1\), the children
with slope \(4^e\) have total coefficient \(2\cdot4^{-e}\), and
those with slope \(4^{-e}\) have coefficient \(\tfrac12\cdot4^{-e}\).
Since \(I_{-e}(n-1)=I_e(n-1)\) by a Haar-preserving substitution,
\[
 J_n(r)=\tfrac12 E_{n-1}+\tfrac52\sum_{e\ge1}4^{-e}I_e(n-1).
\]
The second-moment identity in Proposition 2.4 gives (2.7). ∎

**What this rules out, and what remains.** Exact nonidentity of a
reachable pair is insufficient for a uniform bound on its overlap.
Even a proposed majorant depending on \(p,q\) and only \(c\bmod3^K\),
for any fixed \(K\), cannot dominate every \(J_m\) on the reachable
states: for all \(n+1\ge K\), the states \(t_n\) have the same such
data, while \(J_n(t_n)\) is unbounded. This is an obstruction to this
specific kind of majorant, not a theorem excluding all finite-state
methods or all proofs of Collatz.

The coefficient for entering \(t_n\) from \(s_1\) is
\[
 w_n=3\cdot2^{-(2\cdot3^n+1)}.
\]
It is doubly exponentially small in \(n\). Thus the construction
does **not** show that \(I_1(n)\), or the weighted collision increment
\(\Delta_n\) of Proposition 2.5, is unbounded. It shows why a proof
must retain the weights when allowing large intermediate overlaps.
For example, the elementary bound \(E_n\le(5/3)^n\) from Proposition
2.4 makes the contribution \(w_nJ_n(t_n)\le w_nE_n\) tend to zero.
No estimate for the sum over all children is supplied by that fact.

A concrete sufficient target is now an unbounded, nonnegative
function \(H\) on separated states, with
\[
 H(s)\ge J_0(s),\qquad
 3\sum_{a,b\ge1}2^{-a-b}H(s_{a,b})\le H(s)
 \quad\text{for compatible }s,
 \qquad \sum_{e\ge1}4^{-e}H(s_e)<\infty.                 \tag{2.9}
\]
Then induction in (2.6) gives \(J_n(s)\le H(s)\), and Proposition
2.4 gives \(\Delta_{n+1}\le2\sum_e4^{-e}H(s_e)\). Such a function
has **not** been constructed. Even that collision bound would prove
the analytic conclusions of Proposition 2.5, not the full Collatz
conjecture.

There is also an exact averaging identity that any candidate bound
must respect. The map \(\vartheta\) is a single cycle modulo
\(3^n\). Averaging \(I_e(n)\) over shifts divisible by \(3^k\) gives
\(E_k\), because \(\rho_k\) is the conditional mean of \(\rho_n\)
on classes modulo \(3^k\). Subtract the shifts divisible by
\(3^{k+1}\) to obtain, for \(0\le k<n\),
\[
 \frac{1}{2\cdot3^{n-k-1}}
 \sum_{\substack{0\le e<3^n\\v_3(e)=k}} I_e(n)
 =\frac{3E_k-E_{k+1}}2.                                 \tag{2.10}
\]
In particular, the mean over shifts prime to three is exactly
\(2/3\) at every level. This average does not bound a prescribed
shift. The single-cycle assertion follows, for example, from
\(v_3(4^e-1)=1+v_3(e)\) for \(e>0\), proved by cubing and then
treating exponents prime to three.

The [new verifier](../src/bin/verify-syracuse-collision.rs) uses an independent
forward construction of the exact rational laws through level five.
It checks 27 instances of (2.6), 11,660 rational substitutions of both
branches, (2.7) and the reachable aliases through level five, (2.8)
modulo the indicated modulus through \(n=128\), and ten exact shell
averages in (2.10). An exhaustive tree with exponents at most four
and depths at most five checks 37,968 edges. Its mass sums are only
**lower** bounds for the full recurrence, since exponents were
omitted. The 19 Lean roots cover arithmetic at arbitrary depth;
the integral identities and the unbounded-overlap consequence are
written proofs, not kernel proofs. None of these checks supplies
(2.9).

**Proposition 2.8 (an exact resolvent for equal exponents).** Let
\(\mathcal K\) be the transfer operator in (2.6). Retain only the
terms in which the two exponents agree:
\[
 (\mathcal Df)(s)=3\sum_{a\ge1}4^{-a}f(s_{a,a})
\]
for compatible \(s\), and set it to zero otherwise. These weights
sum to one. Put \(S_j(s)=\mathcal D^jJ_0(s)\) and
\(G(s)=\sum_{j\ge0}S_j(s)\). Thus \(G\) is the cumulative weight
of all finite runs of equal exponents, with incompatible states
killed. It is not the corresponding sum for the full operator
\(\mathcal K\).

For a separated state \(s=(p,q,c)\) write
\(\delta=2^q-2^p\) and \(D=\delta+c\). Then:

1. If \(\delta=0\), necessarily \(c\ne0\), and
   \(S_j(s)=\mathbf1_{j<v_3(c)}\), so \(G(s)=v_3(c)\).
2. If \(\delta\ne0\), put \(r=v_3(\delta)\) and \(v=v_3(D)\).
   Both are finite: \(\delta\) and \(D\) are odd. If \(v\le r\),
   then \(S_j(s)=\mathbf1_{j<v}\) and \(G(s)=v\).
3. If \(v\ge r+1\), let \(z=-D/(3\delta)\in\mathbb Z_3\). Let
   \(\pi_m\) be the law modulo \(3^m\) of the Syracuse variable with
   independent gaps of law \(\mathbf P(a=k)=3\cdot4^{-k}\), and
   write \(\pi_m(z)\) for the mass of the residue of \(z\), with
   \(\pi_0(z)=1\). Then
\[
 S_j(s)=\begin{cases}1,&j<r,\\ \pi_{j-r}(z),&j\ge r,\end{cases}
 \qquad
 G(s)=r+\sum_{m\ge0}\pi_m(z)\le r+5.                    \tag{2.11}
\]
   If \(v\ge r+2\), then \(3\mid z\), giving the sharper exact
   value \(G(s)=r+1\).

In particular, for every unequal-slope state the bound \(r+5\) is
uniform in the integer offset. If \(G_N=\sum_{j=0}^{N-1}S_j\), then
for \(\delta\ne0\) and \(N\ge r\),
\[
 0\le G(s)-G_N(s)\le5(4/5)^{N-r}.                        \tag{2.12}
\]
For equal slopes the tail is exactly \(\max(v_3(c)-N,0)\). For the
initial rotations \(s_e=(0,2e,0)\) the exact total cost is
\(G(s_e)=v_3(4^e-1)\); hence a collision cannot have its first
\(v_3(4^e-1)\) branch pairs all equal.

*Proof.* In a diagonal transition normalization gives
\[
 s_{a,a}=(p,q,2^aD/3),
\]
as checked by the kernel root `diagonal_advance`. If the first \(j\)
exponent pairs agree, their combined weight, including the factors
three in (2.6), is \(\prod_{i=1}^j(3\cdot4^{-a_i})\). Their common
affine branch sends both starting \(u\) coordinates, which are one
modulo three, to the same class
\(1+3\widetilde F_j\) modulo \(3^{j+1}\). Here
\(\widetilde F_j\) has the tilted law just defined. The original
relation therefore reduces to
\[
 S_j(s)=\mathbf P\bigl(D+3\delta\widetilde F_j
                         \equiv0\pmod{3^{j+1}}\bigr).  \tag{2.13}
\]
This also follows by induction in the diagonal recurrence.

If \(\delta=0\), (2.13) gives part 1. If \(v\le r\), the first
term has valuation \(v\), while the second is divisible by
\(3^{r+1}\), giving part 2. Otherwise (2.13) is automatic for
\(j<r\), and for \(j=r+m\) it says
\(\widetilde F_{r+m}\equiv z\pmod{3^m}\). Marginal consistency of
the tilted variables gives the law \(\pi_m\): reducing their
defining series discards terms divisible by \(3^m\), leaving \(m\)
independent gaps with the same law. No external mixing theorem is
used.

Every \(\pi_m\), \(m\ge1\), is supported on units. Its one-step
probability recursion is
\[
 \pi_{m+1}(y)=\sum_{\substack{a\ge1\\2^ay\equiv1\ (3)}}
        3\cdot4^{-a}\,
        \pi_m\!\left(\frac{2^ay-1}{3}\right).
\]
Exactly one parity of \(a\) is admissible. The odd and even gap
masses are \(4/5\) and \(1/5\), respectively. Consequently
\(\max_y\pi_m(y)\le(4/5)^m\), and summing the geometric series
proves (2.11) and (2.12). Support on units gives the exact value when
\(3\mid z\). This tilted law is the singular law with parameter
\(\theta=3/4\) from Proposition 2.2; absolute continuity is neither
needed nor asserted. ∎

There is also a direct bound by a function of the valuations. Set
\[
 V(s)=\begin{cases}
 v_3(c),&\delta=0,\\
 v,&\delta\ne0,\ v\le r,\\
 r+5,&v=r+1,\\
 r+1,&v\ge r+2.
 \end{cases}
\]
Then \(J_0+\mathcal D V\le V\). For \(v\le r\), each diagonal
transition decreases \(v\) by one. For \(v\ge r+2\), the next
valuation of \(D\) is exactly \(r\). In the critical case
\(D=3^{r+1}u\), \(\delta=3^rt\) with \(u,t\) units, the next
normalized expression is \(2^au+t\). Only one parity of \(a\), of
mass at most \(4/5\), can give valuation greater than \(r\). Write
\(P_c,P_h\) for the probabilities of the next critical and higher
valuation states. Then
\(\mathcal D V=r+5P_c+P_h\le r+4\), since
\(P_c+P_h\le4/5\). The parity identities, finite geometric sums,
and the cleared-denominator inequality are kernel checked. The
resulting infinite expectation inequality is a written argument.

**Proposition 2.9 (a bounded cumulative weight for the resonance
family).** Start at \(s_1=(0,2,0)\), take two consecutive unequal
branch pairs
\((a,b)=(b+1,b)\) and \((a',b')=(t+1,t)\), and thereafter allow
only equal branch pairs. Sum their weights over all \(b,t\ge1\)
and over every finite length of the equal-exponent suffix, counting
only compatible endpoints. The resulting cumulative weight \(W\)
satisfies
\[
 W=\frac34\sum_{\substack{b\ge1\\b\text{ odd}}}4^{-b}v_3(b)
  =\frac34\sum_{k\ge1}\frac{4^{-3^k}}{1-4^{-2\cdot3^k}}
  <\frac{3}{250}=0.012.                                  \tag{2.14}
\]
This includes the arbitrarily deep resonances of Proposition 2.7
and all odd multiples of the corresponding powers of three. It is
a bound for this specified infinite subfamily, not for all paths of
\(\mathcal K\).

*Proof.* The first pair has weight \((3/2)4^{-b}\) and reaches
\(s=(0,1,2^b)\). It is compatible exactly when \(b\) is odd. The
second pair reaches
\[
 (0,0,2^t(2^b+1)/3)
\]
and its weights sum over \(t\ge1\) to \(1/2\). For odd \(b\),
\[
 v_3(2^b+1)=1+v_3(b).                                    \tag{2.15}
\]
Thus Proposition 2.8 gives diagonal cost exactly \(v_3(b)\) after
the two unequal pairs. Multiplying their entry weights gives the
first equality in (2.14).

For (2.15), write \(b=3^km\) with \(m\) odd and prime to three.
The cubic identity used for (2.8) gives the stronger assertion
\(2^{3^k}+1=3^{k+1}z\) with \(z\equiv1\pmod3\): the new quotient
is the old quotient times a factor congruent to one modulo three.
For \(x=2^{3^k}\), the factor
\((x^m+1)/(x+1)=\sum_{j=0}^{m-1}(-x)^j\) is congruent to
\(m\pmod3\), so it is a unit. These quotient statements are kernel
checked by `exact_power_three`, `odd_power_factor` and
`exact_odd_power`.

Now expand \(v_3(b)=\sum_{k\ge1}\mathbf1_{3^k\mid b}\), interchange
nonnegative sums, and sum over odd multiples of \(3^k\). This gives
the second equality in (2.14). For a rigorous numerical bound, keep
the terms \(k=1,2\). Their sum is
\[
 L=\frac{268566544}{22906492245}.
\]
For \(K\ge1\), put \(x=4^{-3^K}\). Since
\(3^j\ge2j+1\), the remaining tail satisfies
\[
 \frac34\sum_{k\ge K}\frac{4^{-3^k}}{1-4^{-2\cdot3^k}}
 \le\frac34\frac{x}{(1-x^2)^2}.                          \tag{2.16}
\]
The exponent inequality is kernel checked by `three_power_linear`.
Taking \(K=3\), exact rational arithmetic gives
\(L<W\le L+\tfrac34\,4^{-27}/(1-4^{-54})^2<3/250\).
The interval width is below \(4.17\times10^{-17}\); its location is
approximately \(0.011724472744561\). The decimal is an illustration
of the exact rational enclosure. ∎

**The remaining mixed-exponent problem.** The diagonal bound does
not furnish the full majorant (2.9). In fact \(G(s_1)=1\), but the
finite lower bound
\[
 (\mathcal K G)(s_1)\ge
 \sum_{1\le a,b\le4}3\cdot2^{-a-b}G_3((s_1)_{a,b})
 =\frac{67173}{58240}>1                                  \tag{2.17}
\]
rules out using \(G\) itself. This countercheck uses only three
terms of each diagonal Green sum and 16 branch pairs.

Writing \(\mathcal R=\mathcal K-\mathcal D\), the exact decomposition
at the first unequal pair is
\[
 J_n=\mathcal D^nJ_0+
       \sum_{j=0}^{n-1}\mathcal D^j\mathcal R J_{n-1-j}.
\]
Proposition 2.8 controls runs before an unequal pair, and (2.14)
controls one infinite family of two unequal pairs followed by such
runs. This decomposition supplies no uniform bound for arbitrarily
interleaved unequal pairs. Proposition 2.10 below gives a quadratic
bound in the depth for all such histories together.
No bound on \(\sup_n\Delta_n\), no new beyond-horizon theorem,
and no conclusion about an individual exceptional Collatz orbit
follows here.

The [diagonal verifier](../src/bin/verify-syracuse-diagonal.rs) compares an
independent exact backward survival recursion with the tilted forward
law through level five, on 560 signed states: 3,360 survival
identities, 3,360 finite Green bounds, and 186 Bellman inequalities
with all gaps summed by periodicity. It also checks 768 rotation
survivals, six identity controls, the reachable aliases through
\(n=8\), 256 odd-power valuations, the finite double count through
\(b=511\), the exact enclosure in (2.16), and (2.17). The 15 new
kernel roots cover supporting arithmetic only. Propositions 2.8 and
2.9 and their infinite sums are written proofs, with no new external
input and no independent review. The full conjecture remains open.

**Proposition 2.10 (unrestricted quadratic collision energy).** For
every \(n\ge1\), in the full-Haar normalization of this note,
\[
 E_n=\|\rho_n\|_2^2
 \le\frac{152n^2+240n+88}{81}
 \le\frac{160}{27}n^2<6n^2.                              \tag{2.18}
\]
Consequently \(J_n(s)\le E_n<6n^2\) for **every** normalized affine
pair state, independently of its coefficients and of how many unequal
exponent pairs occur. This is a bound growing with the depth, not the
depth-independent majorant sought in (2.9). The proof uses no external
mixing estimate.

**Source and normalization.** The fixed-total counting method and
quadratic bound are from Section 5, “Quadratic energy and exact
integrability,” of Naoufal El Jaouhari's
[*Uniform Syracuse atoms and exact density regularity with quantitative
Collatz predecessor counts*](https://doi.org/10.5281/zenodo.23377671),
dated 14 October 2026. That paper uses Haar probability on the units,
so its energy is \((2/3)E_n\). The argument below keeps two terms
discarded in its estimate and obtains the smaller constant in (2.18).
It reproduces the needed argument rather than assuming the paper's
other claims about a uniform atom floor or predecessor counts.
The downloaded TeX matches the manuscript hash in the versioned
[proof repository](https://github.com/neljaouh/uniform-syracuse-atoms-lean/tree/17e43a340f22ccc0cbd7063a0862a93f72373979).
The [source record](../results/syracuse-energy/external-source.json)
identifies that revision. Inspection of its integrability contracts
is not a replay of its proof closure.

*Proof.* Use an outermost-first word \(w=(a_1,\ldots,a_n)\), with
positive exponents, and define
\[
 A(w)=\sum_i a_i,\qquad
 B(w)=\sum_{j=1}^n3^{j-1}2^{a_{j+1}+\cdots+a_n},\qquad
 y(w)=B(w)/3^n.
\]
The law of \(2^{-A(w)}B(w)\bmod3^n\), with word weight
\(2^{-A(w)}\), is the Syracuse law: this order reverses the word in
the definition of \(F_n\), and independent identical gap laws are
unchanged by reversal. At fixed \(n,A\), the integer \(B(w)\)
identifies the word. Indeed, for \(n\ge2\),
\[
 B(w)-3^{n-1}=2^{a_n}B(a_1,\ldots,a_{n-1}),
\]
and the shorter numerator is odd. Its exact two-adic valuation
recovers \(a_n\); induction and the total recover the rest. The
length-one case follows from the total. The kernel theorem
`fixed_total_injective` proves this for all positive words, stored
in reverse order.

Fix an output residue \(r\) and a total \(A\ge n\). Let
\(\mathcal F_A(r)\) be the corresponding word fibre, of size
\(m_A(r)\). The distinct numerators in this fibre are congruent to
\(2^Ar\pmod{3^n}\). Their integer quotients by \(3^n\) are therefore
distinct and nonnegative. In increasing order the \(j\)-th quotient
is at least \(j\), starting at zero. Thus
\[
 m_A(r)^2\le m_A(r)+2\sum_{w\in\mathcal F_A(r)}
                       \lfloor y(w)\rfloor
 \le\sum_{w\in\mathcal F_A(r)}(1+2y(w)).                 \tag{2.19}
\]
The finite rank inequality is `ranked_square_bound`. There is no
equidistribution assumption in this counting step.

Truncate the atom mass to totals \(n\le A\le M\), calling it
\(p_{n,M}(r)\). Cauchy--Schwarz with
\(g_A=1/[A(A+1)]\), whose sum over these totals is
\(1/n-1/(M+1)\le1/n\), and (2.19) give
\[
 p_{n,M}(r)^2
 \le\frac1n\sum_{A=n}^M A(A+1)4^{-A}
          \sum_{w\in\mathcal F_A(r)}(1+2y(w)).
\]
Sum over residues and multiply by \(3^n\). The weights
\(3^n4^{-A(w)}\) are the product probability law
\(\widetilde{\mathbf P}(a=k)=3\cdot4^{-k}\). Monotone convergence
as \(M\to\infty\) yields
\[
 E_n\le\frac1n\widetilde{\mathbf E}_n
                   [A(A+1)(1+2y)].                      \tag{2.20}
\]
The following evaluation also proves that this expectation is finite.

The tilted letter has mean \(4/3\) and second moment \(20/9\);
the original letter has mean \(2\) and second moment \(6\), by
their geometric generating functions. Consequently
\[
 \widetilde{\mathbf E}A=4n/3,\qquad
 Q_n:=\widetilde{\mathbf E}A^2=(16n^2+4n)/9.
\]
Adjoining an outer letter \(a\) to a word \(v\) of length \(n\)
gives
\[
 A(av)=a+A(v),\quad B(av)=2^{A(v)}+3B(v),\quad
 y(av)=y(v)+2^{A(v)}/3^{n+1}.
\]
These identities are `append_outer`. Multiplying the tilted word
weight by \(2^{A(v)}/3^n\) changes it exactly to \(2^{-A(v)}\),
the original word weight. In particular
\(\widetilde{\mathbf E}y=n/3\). Set
\(M_n=\widetilde{\mathbf E}(Ay)\) and
\(S_n=\widetilde{\mathbf E}(A^2y)\). Independence of the new letter
and the change of weight give
\[
 M_{n+1}=M_n+(10n+4)/9,
\qquad
 S_{n+1}=S_n+\tfrac83 M_n+\tfrac43n^2+\tfrac{86}{27}n+\tfrac{20}{27}.
\]
All summands before expansion are nonnegative, so Tonelli and these
recurrences establish finiteness inductively. Starting with zero,
\[
 M_n=(5n^2-n)/9,\qquad
 S_n=(76n^3+3n^2-19n)/81.
\]
Substitution in (2.20) gives
\[
 \frac{Q_n+4n/3+2S_n+2M_n}{n}
   =\frac{152n^2+240n+88}{81}.
\]
The moment recurrences, this polynomial identity and the last
inequality in (2.18) are kernel arithmetic. Finally an incompatible
pair has \(J_n=0\); for a compatible pair, (2.7) expresses it as
\(\int\rho_n(\rho_n\circ\Phi_s)\), where \(\Phi_s\) preserves Haar
measure. Cauchy--Schwarz gives \(J_n(s)\le E_n\). ∎

**Proposition 2.11 (all subcritical powers, retaining Tao's input).**
For every \(1\le p<2\) and \(B>0\),
\[
 \rho\in L^p(\lambda_3),\qquad
 \|\rho_n-\rho\|_p\ll_{p,B} n^{-B}.                     \tag{2.21}
\]
Together with Proposition 2.4, the finite exponents of integrability
of \(\rho\) are exactly \([1,2)\). This conclusion reconstructs the
interpolation argument in the cited manuscript, with its all-orders
rate made explicit. The external input remains Tao's Proposition 1.14.

*Proof.* Put \(V_n=\rho_{n+1}-\rho_n\), \(n\ge1\). Tao gives
\(\|V_n\|_1\ll_A n^{-A}\) for every \(A>0\). The martingale
orthogonality of Proposition 2.4 and (2.18) give
\[
 \|V_n\|_2^2=E_{n+1}-E_n\le E_{n+1}<6(n+1)^2\le24n^2.
\]
For \(1<p<2\), Hölder applied to
\(|V_n|^p=|V_n|^{2-p}(|V_n|^2)^{p-1}\) gives
\[
 \|V_n\|_p\le
   \|V_n\|_1^{(2-p)/p}\|V_n\|_2^{2(p-1)/p}
 \ll_{p,A}n^{[-A(2-p)+2(p-1)]/p}.
\]
Choose \(A\) so the exponent is less than \(-B-1\). The sum of
these norms converges, and its tail from \(n\) is \(O_{p,B}(n^{-B})\).
Completeness of \(L^p\) and the already identified \(L^1\) limit
give (2.21) for the same density \(\rho\). For \(p=1\) it is the
external estimate followed by the \(L^1\) limit. No \(p\ge2\) is
possible on a probability space, by Proposition 2.4 and Hölder. ∎

**Verification and limit of this advance.** The
[energy verifier](../src/bin/verify-syracuse-energy.rs) checks 31,179 positive
words of length at most six and total at most 18, with 93 fixed-total
groups, 5,977 nonempty fibres and 93 truncated energy inequalities.
Independent rational generating-function jets verify the mixed
moments through depth 32. Exact full Syracuse laws through depth five
check (2.18) and 1,014 affine-pair comparisons. Twelve new kernel
roots cover word injectivity, the rank bound and moment algebra;
the expectations, infinite sums and interpolation above remain
written mathematics. The external manuscript's Lean closure has not
been rebuilt, and no independent review of these two propositions is
claimed. We now have \(E_n=O(n^2)\) for unrestricted histories and
\(E_n\gg n\) with the earlier external input. Neither
\(E_n=O(n)\) nor \(\sup_n\Delta_n<\infty\) follows. The results
still concern the random Syracuse law and do not exclude a divergent
positive integer orbit or another positive cycle.

## 3. The chain stopped at odd steps

Let \(W\) be a compact metrizable abelian group with Haar probability
\(\lambda_W\), and let \(B_0,B_1\) be **affine automorphisms** of
\(W\): continuous automorphisms followed by translations. They
preserve \(\lambda_W\). Put
\[
 Y=\mathbb Z_3\times W,\qquad \bar A_i=A_i\times B_i,\qquad
 \lambda_Y=\lambda_3\otimes\lambda_W .
\]
The basic case is \(W=Z'\), \(B_i=A_i\). Let
\(\omega=(\varepsilon_k)_{k\ge0}\) be fair coin tosses and let
\(\tau_n\) be the time just after the \(n\)-th odd letter. It is an
almost surely finite stopping time. Write \(\omega|t\) for the first
\(t\) letters.

**Lemma 3.1.** If \(y\) has law \(\lambda_Y\) and is independent of
\(\omega\), then \(\bar A_{\omega|\tau_n}(y)\) has law
\(\kappa_n(u_3)\,d\lambda_3(u_3)\otimes\lambda_W\), where
\[
 \kappa_n=L_1\rho_{n-1},\qquad
 (L_1f)(u)=3\cdot\mathbf 1_{2+3\mathbb Z_3}(u)\,f\!\left(\tfrac{2u-1}3\right),
 \qquad \rho_0\equiv1 .
\]
The family \(\{\kappa_n\}\) is uniformly integrable.

*Proof.* For a fixed word \(w\), the image of \(\lambda_Y\) under
\(\bar A_w\) is the product of the uniform law on
\(\beta_w+3^{j(w)}\mathbb Z_3\) and \(\lambda_W\). The law in
question is the mixture
\(\sum_w\mathbf P(\omega|\tau_n=w)\,(A_w)_*\lambda_3\otimes\lambda_W\),
a product because the second factor does not depend on \(w\). So only
the \(\mathbb Z_3\) coordinate matters. The stopped word is
\(0^{b_1}1\,0^{b_2}1\cdots0^{b_n}1\) with independent \(b_i\ge0\),
\(\mathbf P(b_i=k)=2^{-k-1}\). Regroup it as
\(0^{b_1}\,(1\,0^{b_2})\cdots(1\,0^{b_n})\,1\). The first block
preserves Haar measure, so \(x_0=A_0^{b_1}y_3\) is Haar distributed
and independent of \((b_2,\ldots,b_n)\). The next \(n-1\) blocks are
Syracuse steps \(x\mapsto(3x+1)/2^{a}\) with \(a=1+b\) geometric; by
Tao's (1.3) they send \(x_0\) to \(3^{n-1}2^{-|a|}x_0+F_{n-1}(a)\),
which is uniform on a coset of \(3^{n-1}\mathbb Z_3\) whose label has
the law of \(\mathrm{Syr}_{n-1}\). Its density is \(\rho_{n-1}\). The
final \(A_1\) maps \(\mathbb Z_3\) bijectively onto
\(2+3\mathbb Z_3\) with Jacobian \(1/3\), which turns a density \(f\)
into \(L_1f\). Finally
\(\int_{\{L_1f>K\}}L_1f=\int_{\{f>K/3\}}f\), so \(L_1\) preserves
uniform integrability, and Theorem 1 applies. \(\square\)

The identity \(\kappa_n=L_1\rho_{n-1}\) was also confirmed in exact
rational arithmetic for \(n\le5\) (Section 9).

## 4. The Liouville property

Let \(P=\tfrac12(U_0+U_1)\) with \((U_ih)(y)=h(\bar A_iy)\). Both
\(\bar A_i\) are nonsingular, so \(P\) acts on \(L^\infty(Y)\).
Consider the hypothesis

> **(E)** every \(f\in L^2(W)\) with \(f\circ B_0=f=f\circ B_1\)
> almost everywhere is constant.

**Theorem 2.** Assume (E). If \(h\in L^\infty(Y)\) and \(Ph=h\) almost
everywhere, then \(h\) is almost everywhere constant.

*Proof.* *Step 1.* Fix a Borel version of \(h\). The identity
\(h=\tfrac12(h\circ\bar A_0+h\circ\bar A_1)\) holds off a null set
\(N_0\). The countable union \(N=\bigcup_w\bar A_w^{-1}(N_0)\) is
null. For \(y\notin N\) the process \(h(\bar A_{\omega|t}y)\) is a
bounded martingale for the coin filtration, and optional stopping
gives
\[
 h(y)=\mathbf E_\omega\,h(\bar A_{\omega|\tau_n}y)\qquad(n\ge1).
\]

*Step 2.* Let \(\mathcal A_m\) be generated by \(y_3\bmod3^m\) and the
Borel sets of \(W\), and \(h_m=\mathbf E[h\mid\mathcal A_m]\). Then
\(h_m\to h\) in \(L^1(\lambda_Y)\). Fix a bounded Borel
\(\tilde h_m\) on \(\mathbb Z/3^m\times W\) with
\(h_m(y)=\tilde h_m(y_3\bmod3^m,y_W)\) almost everywhere. For
\(n\ge m\) put
\[
 g_{n,m}(y)=\mathbf E_\omega\,h_m(\bar A_{\omega|\tau_n}y)
 =\sum_w\mathbf P(\omega|\tau_n=w)\,
   \tilde h_m(\beta_w\bmod3^m,\,B_wy_W).
\]
The second form holds because the stopped word has \(n\ge m\) odd
letters, so the \(\mathbb Z_3\) coordinate of the image is \(\beta_w\)
modulo \(3^m\), independently of \(y_3\). It is an everywhere defined
Borel function of \(y_W\) alone, and another choice of \(\tilde h_m\)
changes it only on a null set, because each \(B_w\) preserves
\(\lambda_W\). The bound \(|h-h_m|\le2\|h\|_\infty\) holds
\(\lambda_Y\)-almost everywhere, hence almost everywhere for
\(\kappa_n\lambda_Y\). By Step 1 and Lemma 3.1,
\[
 \|h-g_{n,m}\|_1\le\int|h-h_m|\,\kappa_n\,d\lambda_Y
 \le K\|h-h_m\|_1+2\|h\|_\infty\sup_n\int_{\{\kappa_n>K\}}\kappa_n .
\]
Choose \(K\) by uniform integrability, then \(m\), then \(n=m\). The
right side is arbitrarily small. Hence \(h\) lies in the closed
subspace of functions of the \(W\) coordinate: \(h(y)=f(y_W)\) almost
everywhere.

*Step 3.* The set \(\{h\ne f\circ\pi_W\}\) is null and the
\(\bar A_i\) are nonsingular, so
\(h\circ\bar A_i=f\circ B_i\circ\pi_W\) almost everywhere. Harmonicity
becomes \(f=\tfrac12(f\circ B_0+f\circ B_1)\), an identity in \(y_W\)
only, valid \(\lambda_W\)-almost everywhere. Since \(B_i\) preserve
\(\lambda_W\), all three functions have the same \(L^2\) norm. Strict
convexity forces \(f\circ B_0=f\circ B_1=f\), and (E) makes \(f\)
constant. \(\square\)

**Lemma 4.1.** (E) holds for \(W=Z'\), \(B_i=A_i\).

*Proof.* On \(Z'\),
\(A_1A_0(y)=(3y+2)/4=A_0A_1(y)+\tfrac14\). The integer shadow is
`branch_translation_integer`, and `branch_translation_modular` is the
identity modulo any odd modulus. Both maps are measure-preserving
bijections of \(Z'\). If \(f\) is invariant under both, then
\(f\circ A_1A_0=f=f\circ A_0A_1\) almost everywhere, and \(A_1A_0\)
is \(A_0A_1\) followed by translation by \(1/4\). So \(f\) is
invariant under translation by \(1/4\). For a character
\(\chi(y)=e(ay/M)\), \(\gcd(M,6)=1\), invariance gives
\(\hat f(\chi)(\chi(1/4)-1)=0\), and \(\chi(1/4)=1\) only when
\(M\mid a\). So \(f\) is constant. \(\square\)

**Remark 4.2 (the hypotheses are load-bearing).** "Almost everywhere"
cannot be removed: the indicator of \(\mathbb Z[1/2]\), embedded
diagonally in \(\mathbb Z_3\times Z'\), is harmonic at every point
and not constant, but it vanishes almost everywhere. Uniform
integrability cannot be removed either. For the chain
\(y\mapsto3y\), \(y\mapsto3y+1\) on \(\mathbb Z_3\), which is
nonsingular but whose stopped laws are not uniformly integrable, any
bounded function of the ternary digits that follow the first digit
\(2\) is harmonic almost everywhere. This example is due to the
independent review.

## 5. Ergodicity

Let \(X=\mathbb Z_2\times\mathbb Z_3\times W\) with the product Haar
measure and
\(T_W(x_2,y)=(T_2x_2,\bar A_{\varepsilon(x_2)}y)\). It is nonsingular
by the computation of Lemma 1.2.

**Theorem 3.** Assume (E). Every \(\varphi\in L^\infty(X)\) with
\(\varphi\circ T_W=\varphi\) almost everywhere is almost everywhere
constant.

*Proof.* Identify \(x_2\) with its parity sequence \(\omega\) by
Lemma 1.1 and fix a bounded Borel version of \(\varphi\). Put
\(h(y)=\int\varphi(\omega,y)\,d\mathbf P(\omega)\); it is Borel by
Fubini and changes only on a null set with the version. Let
\(\mathcal F_t\) be generated by \(y\) and the first \(t\) letters.
Iterating the invariance, which is legitimate because \(T_W\) is
nonsingular,
\(\varphi(\omega,y)=\varphi(\sigma^t\omega,\bar A_{\omega|t}y)\)
almost everywhere. The shifted sequence is independent of
\(\mathcal F_t\) with the coin law, so
\[
 \mathbf E[\varphi\mid\mathcal F_t]=h(\bar A_{\omega|t}\,y),
\]
and the right side is well defined almost surely because
\((\bar A_w)_*\lambda_Y\ll\lambda_Y\). The cases \(t=0,1\) give
\(h=Ph\). By Theorem 2, \(h\) is almost everywhere a constant \(c\).
Then \(\mathbf E[\varphi\mid\mathcal F_t]=c\) for all \(t\), and
martingale convergence gives \(\varphi=c\). \(\square\)

**Corollary 5.1.** \(T\) is ergodic on
\((\widehat{\mathbb Z},\lambda)\): if \(B\) is Borel and
\(\lambda(B\,\triangle\,T^{-1}B)=0\), then \(\lambda(B)\) is zero or
one. Take \(W=Z'\).

**Remark 5.2.** \(T\) is not conservative for Haar measure. The set
\(A=\{x\text{ odd},\ 3\mid x\}\) has measure \(1/6\), and no multiple
of three has an odd preimage, so \(T^{-k}A=2^kA\). These sets are
pairwise disjoint. Ergodicity here means only that invariant sets are
trivial; it gives no recurrence.

**Proposition 5.3 (invariant probability and almost-everywhere
equidistribution).** Let \(P^*f=\tfrac12f\circ S_0+\tfrac12L_1f\) with
\(S_0(u)=2u\) be the action of the branch chain on densities on
\(\mathbb Z_3\), and put
\[
 \varrho_\infty(u)=\tfrac12\sum_{k\ge0}2^{-k}\,\kappa(2^ku),\qquad
 \kappa=L_1\rho .
\]

1. For every \(k\ge0\) and every \(M\) prime to six, the branch chain on
   \(\mathbb Z/3^kM\) has exactly one stationary distribution. Hence
   the chain on \(\mathbb Z_3\times Z'\) has exactly one stationary
   Borel probability \(m\), and \(m=m_3\otimes\lambda'\). This part is
   elementary and does not use the external proposition.
2. \(m_3=\varrho_\infty\lambda_3\). So
   \(\tilde m=\lambda_2\otimes\varrho_\infty\lambda_3\otimes\lambda'\)
   is a \(T\)-invariant probability, absolutely continuous with respect
   to \(\lambda\).
3. \(T\) is ergodic for \(\tilde m\), and \(\tilde m\) is the only
   \(T\)-invariant probability absolutely continuous with respect to
   \(\lambda\).
4. For \(\lambda\)-almost every \(x\in\widehat{\mathbb Z}\) and every
   continuous \(f\),
   \(\frac1N\sum_{k<N}f(T^kx)\to\int f\,d\tilde m\). In particular
   the orbit of almost every profinite integer visits each class
   modulo \(M\) with frequency \(1/M\) when \(3\nmid M\), and visits
   the classes \(0,1,2\) modulo three with frequencies
   \(0,\tfrac13,\tfrac23\).

*Proof.* *Part 1.* On \(\mathbb Z/3^k\) the map \(A_1^k\) is constant,
equal to the residue of \(-1\), the fixed point of \(A_1\). So from
every state of \(\mathbb Z/3^kM\) the chain reaches a state
\((-1,z)\) with positive probability, and every recurrent class
contains such a state. On \(\mathbb Z/M\) both branch maps are
bijections; the semigroup they generate is a group, and it contains
the translation by \(1/4\) (Lemma 4.1), which generates
\(\mathbb Z/M\). So for any \(z,z''\) there is a word \(w\) with
\(A_1^kA_w(z)=z''\), and the word \(w1^k\) leads from \((-1,z)\) to
\((-1,z'')\). There is one recurrent class and one stationary
distribution. Reduction modulo \(3^kM\) commutes with both branch
maps, so the image of a stationary probability is stationary for the
quotient chain. A stationary probability on the compact group is
determined by its images on these finite quotients, which gives
uniqueness; existence is compactness. The product
\(m_3\otimes\lambda'\) is stationary because the branch maps preserve
\(\lambda'\).

*Part 2.* By Lemma 3.1 the densities \(\kappa_n\) satisfy
\(\kappa_{n+1}=Q\kappa_n\), where \(Q\) is the action on densities of
\(z\mapsto A_1A_0^bz\) with \(\mathbf P(b=k)=2^{-k-1}\). The operator
\(Q\) is an \(L^1\) contraction and \(\kappa_n\to\kappa\) in \(L^1\)
by Theorem 1, so \(Q\kappa=\kappa\). Now
\(\tfrac12\varrho_\infty\circ S_0=\varrho_\infty-\tfrac12\kappa\) by
shifting the index, and
\(L_1\varrho_\infty=\sum_k2^{-k-1}L_1(\kappa\circ S_0^k)=Q\kappa=\kappa\).
Hence \(P^*\varrho_\infty=\varrho_\infty\), and
\(\int\varrho_\infty=1\). By Part 1, \(m_3=\varrho_\infty\lambda_3\).
A product of the coin measure with a stationary measure is invariant
for the skew product.

*Part 3.* Let \(\Pi=\{x:\varrho_\infty(x_3)>0\}\), so that
\(\tilde m\) and \(\lambda|_\Pi\) have the same null sets. The
identity \(\varrho_\infty=P^*\varrho_\infty\) shows that
\(\varrho_\infty(u)=0\) forces \(\varrho_\infty(2u)=0\) and, for
\(u\in2+3\mathbb Z_3\), \(\varrho_\infty((2u-1)/3)=0\). Equivalently
\(\Pi\) is forward invariant: \(x\in\Pi\) implies \(Tx\in\Pi\), up to
a null set. Let \(\Omega\) be the set of \(x\) whose orbit never
enters \(\Pi\). Then \(T^{-1}\Omega=\Omega\) up to a null set, because
a point of \(\Pi\) has its image in \(\Pi\). By Corollary 5.1,
\(\lambda(\Omega)\) is zero or one, and it is not one because
\(\lambda(\Pi)>0\). So almost every orbit enters \(\Pi\) and stays.

Let \(\tilde m(B\,\triangle\,T^{-1}B)=0\). It suffices to take
\(B\subseteq\Pi\), because \(\tilde m(\widehat{\mathbb Z}\setminus\Pi)=0\)
and \(\tilde m\) is invariant. Let \(B^*\) be the set of points whose
orbit is eventually in \(B\). Then \(T^{-1}B^*=B^*\), so
\(\lambda(B^*)\) is zero or one. The set
\(N=\Pi\cap(B\,\triangle\,T^{-1}B)\) is \(\lambda\)-null, so
\(\bigcup_kT^{-k}N\) is \(\lambda\)-null by Lemma 1.2. For
\(x\in\Pi\) outside it whose orbit stays in \(\Pi\), the indicator
\(\mathbf 1_B(T^kx)\) is constant in \(k\). So for almost every
\(x\in\Pi\), \(x\in B\) exactly when \(x\in B^*\), and
\(\tilde m(B)=\tilde m(B^*)\) is zero or one.
If \(m'\ll\lambda\) is another invariant probability, then
\(m'(\widehat{\mathbb Z}\setminus\Pi)=m'(T^{-k}(\widehat{\mathbb Z}\setminus\Pi))\)
for all \(k\), and these sets decrease, modulo \(\lambda\)-null and
hence \(m'\)-null sets, to \(\Omega\), a null set. So
\(m'\ll\lambda|_\Pi\), that is \(m'\ll\tilde m\), and an invariant
probability absolutely continuous with respect to an ergodic one is
equal to it.

*Part 4.* Apply Birkhoff's theorem to a countable dense set of
continuous functions. The exceptional set is \(\tilde m\)-null, hence
\(\lambda\)-null inside \(\Pi\). Almost every \(x\) has some
\(T^kx\in\Pi\), and by nonsingularity the set of \(x\) for which
\(T^kx\) falls in a null set is null. The frequencies follow from
\(\tilde m(c+M\widehat{\mathbb Z})\): the factors at two and at the
primes above three are uniform, and the mass of \(\varrho_\infty\) on
the classes \(0,1,2\) modulo three is \(0,\tfrac13,\tfrac23\),
because \(\kappa\) is carried by \(2+3\mathbb Z_3\) and
\(\kappa\circ S_0^k\) by \(2^{1-k}+3\mathbb Z_3\). \(\square\)

This is a statement about almost every profinite integer. The
integers are a null set, and a convergent orbit visits finitely many
values, so it says nothing about any integer orbit.

## 6. Sets of integers

**Generalized limits.** Let \(U_k\ge0\) and \(V_k\to\infty\) be any
sequences and LIM any Banach limit. For bounded measurable \(F\) on
\([1,\infty)\), extended by zero to \((0,1)\), put
\[
 \Lambda(F)=\operatorname{LIM}_k\frac1{V_k}\int_{U_k}^{U_k+V_k}F(e^u)\,du .
\]
Complex-valued \(F\) are handled by linearity. Each such \(\Lambda\)
has four properties.

1. It is linear and positive.
2. \(\Lambda(1)=1\).
3. \(\Lambda(F)=0\) when \(F(X)\to0\) as \(X\to\infty\). With the
   first two properties, \(\Lambda(F)=\lim F\) whenever the limit
   exists.
4. It is **dilation invariant**:
   \(\Lambda(F(c\,\cdot))=\Lambda(F)\) for \(c>0\), because the two
   averages differ by at most \(2|\log c|\,\|F\|_\infty/V_k\).

Theorems 4 to 6 and the first half of the proof of Theorem 7 use only
these four properties. The window form is used in Corollaries 6.2 and
6.3 and in the last step of Theorem 7. For \(A\subseteq\mathbb N\)
define
\[
 d_\Lambda(A)=\Lambda\bigl(X\mapsto\#(A\cap[1,X])/X\bigr).
\]
A natural density is a \(d_\Lambda\) for every \(\Lambda\). The
choices \(U_k=0\) are logarithmic averages:
\(\frac1{\log X}\int_1^X\frac{\#A(x)}{x}\frac{dx}x
=\frac1{\log X}\sum_{n\in A,n\le X}\frac1n+O(1/\log X)\).
Thus \(A\) has logarithmic density \(d\) exactly when
\(d_\Lambda(A)=d\) for all such \(\Lambda\), and the infimum and
supremum over them are the lower and upper logarithmic densities.

**Theorem 4.** Let \(E\subseteq\mathbb N_{\ge1}\) be such that
\(E\,\triangle\,T^{-1}(E)\) has natural density zero. Then for every
\(\Lambda\), every \(M\ge1\) and every residue \(c\),
\[
 d_\Lambda\bigl(E\cap(c+M\mathbb Z)\bigr)=\frac{d_\Lambda(E)}M .
\]

*Proof.* Fix \(\Lambda\) and put
\(\mu(c+M\widehat{\mathbb Z})=d_\Lambda(E\cap(c+M\mathbb Z))\). This is
finitely additive on the clopen algebra and at most \(\lambda\) there.
On a compact totally disconnected space such a function is
countably additive on that algebra, so it extends to a Borel measure
\(\mu\le\lambda\). Let \(\varphi=d\mu/d\lambda\in[0,1]\).

For even \(c\), the map \(n=2m\) and the invariance of \(E\) give
\[
 \#\{n\le X:n\in E,\ n\equiv c\ (2M)\}
 =\#\{m\le X/2:m\in E,\ m\equiv c/2\ (M)\}+o(X).
\]
For odd \(c\), `odd_class` and `odd_preimage` show that
\(n\mapsto(3n+1)/2\) is a bijection from the odd class onto the class
\((3c+1)/2\) modulo \(3M\), and \(n\le X\) corresponds to
\(m\le(3X+1)/2\). Apply \(\Lambda\) and its dilation invariance:
\[
 \mu(B)=\tfrac12\,\mu(TB)\ \ (B=c+2M\widehat{\mathbb Z},\ c\text{ even}),
 \qquad
 \mu(B)=\tfrac32\,\mu(TB)\ \ (c\text{ odd}).
\]
Haar measure satisfies the same two identities. These sets generate
the Borel sets of the even and odd parts, so with the inverse branches
\(S_0(y)=2y\) and \(S_1(y)=(2y-1)/3\) on \(C\),
\[
 \mu|_{\rm even}=\tfrac12(S_0)_*\mu,\qquad
 \mu|_{\rm odd}=\tfrac32(S_1)_*(\mu|_C),
\]
and likewise for \(\lambda\). Comparing densities,
\(\varphi(S_iy)=\varphi(y)\) almost everywhere, that is
\(\varphi\circ T=\varphi\). By Corollary 5.1, \(\varphi\) is the
constant \(\mu(\widehat{\mathbb Z})=d_\Lambda(E)\). \(\square\)

For a predicate that is exactly invariant at every integer, the
pointwise form of the two counting identities is the kernel root
`invariant_transport`. The counting identities themselves were
checked on actual integers (Section 9).

**Corollary 6.1.** Theorem 4 applies to the basin of one, to the set
of nonconvergent starts, to the set of starts with bounded orbits, to
every union of coalescence components, and to every predecessor set
\(P_a=\{n:n\to^*a\}\). The basin is exactly invariant
(`basin_invariant`), and so is its complement. Boundedness of the
orbit and membership in a coalescence component are unchanged by one
step of \(T\) by definition; these two one-line facts are not kernel
roots. A predecessor set is invariant except at the single point
\(a\) (`predecessor_invariant`), and one point has density zero.

**Corollary 6.2 (classical densities).** For such \(E\), the lower and
upper logarithmic densities of \(E\cap(c+M\mathbb Z)\) are exactly
\(1/M\) times those of \(E\). If \(E\) has logarithmic density
\(\delta\), in particular if it has natural density \(\delta\), then
each \(E\cap(c+M\mathbb Z)\) has logarithmic density \(\delta/M\).
Because arbitrary windows \(U_k\) are allowed, the comparison is also
uniform over long logarithmic windows:
\[
 \sup_{U\ge0}\left|\frac1V\int_U^{U+V}
 \Bigl(M\,\frac{\#(E\cap(c+M\mathbb Z)\cap[1,e^u])}{e^u}
        -\frac{\#(E\cap[1,e^u])}{e^u}\Bigr)du\right|\longrightarrow0
 \qquad(V\to\infty).
\]
Otherwise there would be \(\epsilon>0\) and windows with
\(V_k\to\infty\) on which the average has modulus at least
\(\epsilon\). Along a subsequence the averages converge to a nonzero
limit, and the \(\Lambda\) built from that subsequence contradicts
Theorem 4.

These are statements about long logarithmic averages. They do not
give \(E\cap(c+M\mathbb Z)\) a natural density, even when \(E\) has
one: a bounded oscillation of the counting ratio on a fixed
logarithmic scale is not excluded by them. Corollary 6.3 below gives
the one natural-density statement that does follow.

The written minimum law in
[DENSITY-TO-POINTWISE.md](DENSITY-TO-POINTWISE.md), which is itself
not machine checked, gives every coalescence component a natural
density \(\lambda_b\). With it, each component meets every residue
class modulo \(M\) in logarithmic density \(\lambda_b/M\).

**Corollary 6.3 (positive lower density passes to every class).** Let
\(E\) be as in Theorem 4 and suppose \(E\) has positive lower natural
density. Then every \(E\cap(c+M\mathbb Z)\) has positive lower natural
density, and lower logarithmic density at least \(1/M\) times the lower
natural density of \(E\).

*Proof.* Let \(\#(E\cap[1,X])\ge c_0X\) for large \(X\). Then
\(d_\Lambda(E)\ge c_0\) for every \(\Lambda\), so
\(d_\Lambda(E\cap(c+M\mathbb Z))\ge c_0/M\) for every \(\Lambda\) by
Theorem 4. The choices \(U_k=0\) give the logarithmic statement. Let
\(f(u)\) be the counting ratio of \(E\cap(c+M\mathbb Z)\) at
\(X=e^u\). Since all window sequences are allowed, there is \(V_0\)
with
\[
 \frac1{V_0}\int_U^{U+V_0}f(u)\,du\ge\frac{c_0}{2M}\qquad(U\ge0);
\]
otherwise windows violating it with lengths tending to infinity would
define a \(\Lambda\) with \(d_\Lambda<c_0/M\). A counting function is
nondecreasing, so \(f(u)\ge e^{-(u-u')}f(u')\) for \(u'\le u\). Every
window \([u-V_0,u]\) contains a point \(u'\) with
\(f(u')\ge c_0/(2M)\). Hence \(f(u)\ge e^{-V_0}c_0/(2M)\) for all
\(u\ge V_0\). \(\square\)

**Corollary 6.4 (a one-class criterion).** Assume the external
positive predecessor density theorem
([review](PREDECESSOR-DENSITY-REVIEW.md)). The following are
equivalent.

1. Every positive integer reaches one.
2. For some \(M\) and \(c\), the nonconvergent starts in
   \(c+M\mathbb Z\) have lower logarithmic density zero.
3. For some \(M\) and \(c\), the nonconvergent starts in
   \(c+M\mathbb Z\) have lower natural density zero; equivalently the
   convergent starts have upper natural density one relative to that
   class.

*Proof.* (1) trivially implies (2) and (3). Conversely, if some start
does not converge, the external theorem gives the nonconvergent set
\(E\) positive lower natural density, and Corollary 6.3 gives positive
lower natural and logarithmic density in every class, contradicting
both (2) and (3). \(\square\)

This localizes the density-one premise of the external theorem to one
residue class. It does not make the premise easier: a class modulo
\(2^k\) is carried by `iter_class` onto a class modulo \(3^j\), and
the same problem reappears there.

## 7. Three extensions

Each uses Theorem 3 with a larger fibre. The passage from the compact
space to the integers is the same in all three cases and is stated
once.

**Setting.** Let \(\Gamma\) be a compact metrizable abelian group with
Haar probability \(\lambda_\Gamma\), and let \(R_0,R_1\) be
affine automorphisms of \(\Gamma\). Put \(W=Z'\times\Gamma\) and
\(B_i=A_i\times R_i\). Then
\(\widehat{\mathbb Z}\times\Gamma=\mathbb Z_2\times\mathbb Z_3\times W\)
and \(T_W(x,g)=(Tx,R_{\varepsilon(x)}g)\). Let
\(D\subseteq\mathbb N\) be such that \(D\,\triangle\,T^{-1}D\) has
natural density zero, and let a label \(\ell_n\in\Gamma\) be given for
each \(n\in D\).

**Lemma 7.1 (transfer with a fibre).** Assume:

1. (E) holds for \((W,B_0,B_1)\);
2. \(\ell_{Tn}=R_{\varepsilon(n)}(\ell_n)+\eta_n\) for
   \(n\in D\cap T^{-1}D\), with \(\eta_n\to0\) in \(\Gamma\) as
   \(n\to\infty\);
3. there is a constant \(C_0\) with
   \(\Lambda\bigl(X^{-1}\sum_{n\le X,\,n\in D}\psi(n,\ell_n)\bigr)
   \le C_0\int\psi\,d(\lambda\otimes\lambda_\Gamma)\) for every
   continuous \(\psi\ge0\) on \(\widehat{\mathbb Z}\times\Gamma\).

Then for every continuous \(\psi\) on
\(\widehat{\mathbb Z}\times\Gamma\),
\[
 \Lambda\Bigl(\frac1X\sum_{n\le X,\ n\in D}\psi(n,\ell_n)\Bigr)
 =d_\Lambda(D)\int\psi\,d(\lambda\otimes\lambda_\Gamma).
\]

*Proof.* The left side is a positive linear functional of \(\psi\),
hence integration against a Borel measure \(\mu\), and
\(\mu\le C_0\,\lambda\otimes\lambda_\Gamma\) by the third assumption
and the regularity of both measures.
Let \(\varphi\) be its density. Put
\[
 \tilde S_0(x,g)=(2x,R_0^{-1}g),\qquad
 \tilde S_1(x,g)=\bigl(\tfrac{2x-1}3,R_1^{-1}g\bigr)\ \ (x\in C).
\]
These are homeomorphisms of \(\widehat{\mathbb Z}\times\Gamma\) onto
the even part and of \(C\times\Gamma\) onto the odd part. They are
the inverse branches of \(T_W\), and they scale Haar measure by
\(\tfrac12\) and \(\tfrac32\).

Let \(\psi\) be continuous and supported in the even part. For even
\(n=2m\), the conditions \(n\in D\) and \(m\in D\) differ on a set of
density zero, and
\(\ell_n=R_0^{-1}(\ell_m-\eta_n)=R_0^{-1}\ell_m-\alpha_0^{-1}\eta_n\),
where \(\alpha_0\) is the automorphism part of \(R_0\). Since
\(\psi\) is uniformly continuous and \(\alpha_0^{-1}\eta_n\to0\),
\[
 \sum_{n\le X,\ n\in D}\psi(n,\ell_n)
 =\sum_{m\le X/2,\ m\in D}(\psi\circ\tilde S_0)(m,\ell_m)+o(X).
\]
For \(\psi\) supported in the odd part, \(n\mapsto m=(3n+1)/2\) is a
bijection from the odd integers onto the integers congruent to two
modulo three, \(n\le X\) corresponds to \(m\le(3X+1)/2\), and in the
same way
\[
 \sum_{n\le X,\ n\in D}\psi(n,\ell_n)
 =\sum_{m\le(3X+1)/2,\ m\in D,\ m\equiv2\,(3)}
   (\psi\circ\tilde S_1)(m,\ell_m)+o(X).
\]
Apply \(\Lambda\), its dilation invariance, and its third property
for the error terms and for the cutoff \((3X+1)/2\) in place of
\(3X/2\):
\[
 \mu(\psi)=\tfrac12\,\mu(\psi\circ\tilde S_0),\qquad
 \mu(\psi)=\tfrac32\,\mu\bigl((\psi\circ\tilde S_1)\mathbf 1_{C\times\Gamma}\bigr)
\]
in the two cases. Haar measure satisfies the same two identities,
also for bounded Borel functions; apply them to \(\psi\varphi\).
Comparing,
\[
 \int(\psi\circ\tilde S_0)\,(\varphi-\varphi\circ\tilde S_0)\,
   d(\lambda\otimes\lambda_\Gamma)=0
\]
for all such \(\psi\), and \(\psi\circ\tilde S_0\) ranges over all
continuous functions. So \(\varphi\circ\tilde S_0=\varphi\) almost
everywhere, and likewise \(\varphi\circ\tilde S_1=\varphi\) almost
everywhere on \(C\times\Gamma\). Because the inverse branches are
nonsingular, this is \(\varphi\circ T_W=\varphi\) almost everywhere.
By the first assumption and Theorem 3, \(\varphi\) is the constant
\(\mu(1)=d_\Lambda(D)\). \(\square\)

Theorem 4 is the case of a trivial group \(\Gamma\), with \(C_0=1\).

### 7.1 Total stopping time and odd-step count

Let \(\mathcal B\) be the basin of one. For \(n\in\mathcal B\) let
\(\sigma(n)\) be the number of shortcut steps to reach one, and
\(o(n)\) the number of odd steps among them.

**Theorem 5.** For every \(\Lambda\), all moduli \(q,q',M\ge1\) and all
residues \(k,k',c\),
\[
 d_\Lambda\{n\in\mathcal B:\sigma(n)\equiv k\ (q),\ o(n)\equiv k'\ (q'),\ n\equiv c\ (M)\}
 =\frac{d_\Lambda(\mathcal B)}{q\,q'M}.
\]

*Proof.* Take \(\Gamma=\mathbb Z/q\times\mathbb Z/q'\),
\(R_i(k,k')=(k-1,\,k'-i)\), \(D=\mathcal B\), and let \(\ell_n\)
be \((\sigma(n),o(n))\) reduced modulo \((q,q')\). For
\(n\in\mathcal B\), \(n\ne1\), \(\sigma(Tn)=\sigma(n)-1\) and
\(o(Tn)=o(n)-\varepsilon(n)\). So the second assumption of Lemma 7.1
holds with \(\eta_n=0\) for \(n\ne1\). The third holds with
\(C_0=qq'\), because
\(\psi(n,\ell_n)\le\sum_{g\in\Gamma}\psi(n,g)\) and the integers are
uniformly distributed in \(\widehat{\mathbb Z}\). For (E): the
counters commute, so \(B_1B_0\) is \(B_0B_1\) followed by translation
by \((1/4,0,0)\). As in the proof of Lemma 4.1, an invariant \(f\) is
invariant under this translation. Its Fourier coefficients
\(\hat f(\chi,\cdot)\) therefore vanish for every nontrivial character
\(\chi\) of \(Z'\), so \(f\) is a function \(F\) of \((k,k')\) alone.
Invariance under \(B_0\) and under \(B_1B_0^{-1}\) says that \(F\) is
unchanged by \(k\mapsto k-1\) and by \(k'\mapsto k'-1\). So \(F\) is
constant. Apply Lemma 7.1 to the indicator of the clopen set
\((c+M\widehat{\mathbb Z})\times\{(k,k')\}\). \(\square\)

The statement is not vacuous: \(d_\Lambda(\mathcal B)>0\) by the
external predecessor density theorem. In words, among convergent
starts in any residue class, the total stopping time is equally likely
to be even or odd, and so on for every modulus.

The theorem is a statement about long logarithmic windows, and single
cutoffs can look quite different. For \((q,q')=(2,5)\) the ten joint
cells deviate from \(1/10\) by \(0.033\) at \(X=2^{16}\) and still by
\(0.026\) at \(X=2^{24}\), oscillating with a period of about two
octaves,
while the mean of the counting ratios over a two-octave window is
within \(0.0017\) of \(1/10\) throughout (Section 9). The cause is a
near resonance: \(5\log_23\approx7.925\) is close to the even integer
\(8\). Adjoin the logarithmic scale of Theorem 7 with
\(L=2\log2\), so that \(R_0(k,k',\theta)=(k-1,k',\theta-\log2)\) and
\(R_1(k,k',\theta)=(k-1,k'-1,\theta+\log\tfrac32)\). The character
\(e(k/2+4k'/5+\theta/L)\) is exactly invariant under \(R_0\) and is
multiplied by \(e(-0.0075\ldots)\) under \(R_1\). Hypothesis (E) still
holds for this fibre, by the argument of Theorem 7; assumptions 2 and
3 of Lemma 7.1 hold with \(\eta_n\le1/(3n)\) and \(C_0=10\), and the
partial summation of Theorem 7 applies to each cell. So the
oscillation is not persistent in the sense of \(\Lambda\). Its
amplitude is proportional to \(|\mathbf E\,e(0.0075\,o(n))|\) over
starts of comparable size, so it decays only as the odd-step counts
spread out. The third review measured that factor as \(0.65\) at
\(2^{16}\) and \(0.53\) at \(2^{24}\), where the standard deviation
of \(o(n)\) is about \(20\) and \(25\); this accounts for the decline
from \(0.033\) to \(0.026\). Its Gaussian extrapolation puts a factor
of one tenth near \(X=2^{78}\). These reviewer figures are not in the
record. The observation of the oscillation is due to the second
independent review.

### 7.2 Irrational rotations

**Theorem 6.** Let \(\alpha\) be irrational and \(E\) as in Theorem 4.
For every \(\Lambda\), every class and every Riemann integrable \(G\)
on \(\mathbb R/\mathbb Z\),
\[
 \Lambda\Bigl(\frac1X\sum_{n\le X,\ n\in E,\ n\equiv c\,(M)}G(n\alpha)\Bigr)
 =\frac{d_\Lambda(E)}M\int_0^1G .
\]
In particular
\(\Lambda\bigl(X^{-1}\sum_{n\le X,n\in E}e(n\alpha)\bigr)=0\).

*Proof.* Let \(\Sigma\) be the compact dual of the discrete group
\(\mathbb Z[1/6]\), written additively, and \(s_n\in\Sigma\) the
character \(r\mapsto e(n\alpha r)\). The dual of \(\Sigma\) is
\(\mathbb Z[1/6]\): its characters are \(s\mapsto s(r)\). In
particular \(s\mapsto s(1)\) is a continuous surjective homomorphism
from \(\Sigma\) to \(\mathbb R/\mathbb Z\) that takes \(s_n\) to
\(n\alpha\) and Haar measure to Lebesgue measure. For
\(u\in\mathbb Z[1/6]^\times\) let \((\Delta_us)(r)=s(ur)\), an automorphism
of \(\Sigma\). Then \(s_{n/2}=\Delta_{1/2}s_n\) and
\(s_{(3n+1)/2}=\Delta_{3/2}s_n+\kappa\) with \(\kappa(r)=e(\alpha r/2)\).
Take \(\Gamma=\Sigma\), \(R_0=\Delta_{1/2}\),
\(R_1=\Delta_{3/2}+\kappa\), \(D=E\) and \(\ell_n=s_n\). The second
assumption of Lemma 7.1 holds with \(\eta_n=0\). For the third, a
character of \(\widehat{\mathbb Z}\times\Sigma\) has the form
\((x,s)\mapsto e(ax/M)\,s(r)\), and its value at \((n,s_n)\) is
\(e(n(a/M+\alpha r))\). If the character is nontrivial, then
\(a/M+\alpha r\) is not an integer, because \(\alpha\) is irrational.
By Weyl's criterion the points \((n,s_n)\) are uniformly distributed
in \(\widehat{\mathbb Z}\times\Sigma\), and the third assumption holds
with \(C_0=1\). For (E): \(R_1R_0\) is \(R_0R_1\)
followed by translation by
\(\kappa-\Delta_{1/2}\kappa=(r\mapsto e(\alpha r/4))\). Jointly with
\(Z'\) the translation is by \((1/4,\,e(\alpha\,\cdot/4))\). A
character \((a/M,r)\) of \(Z'\times\Sigma\), \(\gcd(M,6)=1\), takes
the value \(e(a\bar4/M+\alpha r/4)\) there, where
\(4\bar4\equiv1\pmod M\). This is one only when \(r=0\) and
\(M\mid a\). So every nontrivial Fourier coefficient of an invariant
\(f\) vanishes. Apply Lemma 7.1 to
\(\psi(x,s)=\mathbf 1_{c+M\widehat{\mathbb Z}}(x)\,G(s(1))\) for
continuous \(G\). Riemann integrable \(G\) follow by sandwiching
between continuous functions and positivity of \(\Lambda\).
\(\square\)

### 7.3 Logarithmic scale

**Theorem 7.** Let \(E\) be as in Theorem 4. For every \(\Lambda\),
every class and every real \(\gamma\ne0\),
\[
 \Lambda\Bigl(X^{i\gamma}\,\frac{\#(E\cap(c+M\mathbb Z)\cap[1,X])}{X}\Bigr)=0 .
\]
Equivalently
\(\sup_U\bigl|V^{-1}\int_U^{U+V}e^{i\gamma u}f_c(u)\,du\bigr|\to0\) as
\(V\to\infty\), where \(f_c(u)\) is the counting ratio at \(X=e^u\).
The equivalence is the subsequence argument of Corollary 6.2.

*Proof.* The counting ratio is real, so by complex conjugation it
suffices to treat \(\gamma=2\pi/L\) with \(L>0\). Take
\(\Gamma=\mathbb R/L\mathbb Z\), \(R_0(\theta)=\theta-\log2\),
\(R_1(\theta)=\theta+\log\tfrac32\), \(D=E\) and
\(\ell_n=\log n\bmod L\). For even \(n\) the second assumption of
Lemma 7.1 holds exactly. For odd \(n\),
\(\log\frac{3n+1}2=\log n+\log\tfrac32+\log(1+\tfrac1{3n})\), so it
holds with \(0<\eta_n\le1/(3n)\). This is the one place where the
labels are only approximately equivariant.

For the third assumption, a character of
\(\widehat{\mathbb Z}\times\Gamma\) evaluated at \((n,\ell_n)\) is
\(e(an/M)\,n^{i\gamma_k}\) with \(\gamma_k=2\pi k/L\). If
\(M\nmid a\), its average over \(n\le X\) tends to zero by partial
summation. If \(M\mid a\) and \(k\ne0\), then
\[
 \frac1X\sum_{n\le X}n^{i\gamma_k}=\frac{X^{i\gamma_k}}{1+i\gamma_k}+o(1),
\]
and \(\Lambda(X^{i\gamma_k})=0\), because dilation invariance gives
\(\Lambda(X^{i\gamma_k})=c^{i\gamma_k}\Lambda(X^{i\gamma_k})\) for
every \(c>0\). So \(\Lambda\) of the average of a trigonometric
polynomial is its integral. By uniform approximation the same holds
for every continuous function, and the third assumption holds with
\(C_0=1\).

For (E): the two rotations commute, so \(B_1B_0\) is \(B_0B_1\)
followed by translation by \((1/4,0)\), and an invariant \(f\) is a
function \(F\) of \(\theta\) alone, as in the proof of Theorem 5. If
\(\hat F(k)\ne0\), invariance under both rotations requires
\(k\log2/L\) and \(k\log(3/2)/L\) to be integers. That is impossible
for \(k\ne0\) because \(\log3/\log2\) is irrational. So \(F\) is
constant. Lemma 7.1 with
\(\psi(x,\theta)=\mathbf 1_{c+M\widehat{\mathbb Z}}(x)\,e(\theta/L)\)
gives
\[
 \Lambda\Bigl(\frac1X\sum_{n\le X,\ n\in A}n^{i\gamma}\Bigr)=0,
 \qquad A=E\cap(c+M\mathbb Z).
\]
Partial summation gives
\[
 \frac1X\sum_{n\le X,\,n\in A}n^{i\gamma}
 =G(X)-i\gamma\int_{-\infty}^0e^vG(Xe^v)\,dv,\qquad
 G(X)=X^{i\gamma}\frac{\#(A\cap[1,X])}X ,
\]
with \(G=0\) below one. Now use the window form of \(\Lambda\). By
Fubini, the average over the window \([U_k,U_k+V_k]\) of
\(u\mapsto\int_{-\infty}^0e^vG(e^{u+v})\,dv\) equals
\(\int_{-\infty}^0e^v\,m_k(v)\,dv\), where \(m_k(v)\) is the average
of \(G(e^u)\) over the shifted window \([U_k+v,U_k+V_k+v]\). Since
\(|m_k(v)-m_k(0)|\le2|v|\,\|G\|_\infty/V_k\) and
\(\int_{-\infty}^0|v|e^v\,dv=1\), the two averages differ by at most
\(2\|G\|_\infty/V_k\). Hence \(\Lambda\) of the integral is
\(\Lambda(G)\), and \(0=(1-i\gamma)\Lambda(G)\). \(\square\)

## 8. What this does not do

**The \(3x-1\) test.** Theorems 1 to 7 also hold for
\(T^-(n)=n/2\), \((3n-1)/2\). Sections 1 to 5 transfer by the
reflection \(x\mapsto-x\), which preserves Haar measure, conjugates
\(T\) to \(T^-\) and negates the Syracuse variable; the oscillation
in the external proposition is unchanged by negation. Reflection does
not preserve the positive integers, so Sections 6 and 7 are rerun, not
conjugated. The counting identities hold with
\(C=\{x_3\equiv1\pmod3\}\) and with the odd class \(c\) modulo \(2M\)
carried onto \((3c-1)/2\) modulo \(3M\). Corollary 6.3 is conditional
and transfers as well. Corollary 6.4, the remark after Theorem 5 and
every unconditional positivity statement do not transfer: they use
the external theorem, which is about \(3x+1\).

The map \(T^-\) has three known cycles. On \(n\le2^{24}\) their
basins have proportions \(0.3276,\,0.3243,\,0.3482\), and each is
uniformly distributed over all tested residue classes, as the
\(3x-1\) form of Theorem 4 predicts. That each basin has positive
density is numerical evidence only. So uniform distribution is
compatible with several coexisting invariant sets, and on this
evidence with several components of positive density. A proof of the
conjecture must use information that separates \(3x+1\) from
\(3x-1\). The only such information known is quantitative and
explicit, such as verified ranges; it is invisible to every statement
in this note.

**No tension with a sparse exception.** By the external theorem a
hypothetical exceptional component has positive lower density, and by
the written minimum law it has a density \(\delta>0\). Theorem 4 then
makes it uniformly distributed. Uniformity is asymptotic and has no
rate, so it does not conflict with the component having no member
below \(2^{71}\).

**Integer-valued equivariant data escape.** A divergent orbit
\((a_t)\) defines a relative time on its coalescence component \(D\):
\(\tau(n)=t-s\) when \(T^s(n)=a_t\). It is well defined because the
orbit has no repeated value, and \(\tau(Tn)=\tau(n)+1\). Lemma 7.1
with \(\Gamma=\mathbb Z/q\), \(R_i(k)=k+1\) and
\(\ell_n=\tau(n)\bmod q\), where (E) is verified as in Theorem 5 and
the third assumption holds with \(C_0=q\), gives
\[
 d_\Lambda\{n\in D:\tau(n)\equiv k\ (q)\}=\frac{d_\Lambda(D)}q
\]
for every \(q\). Hence every level set \(\{\tau=k\}\) has
\(d_\Lambda\) zero for every \(\Lambda\), in particular logarithmic
density zero. The mass of the component leaves every bounded range of
\(\tau\), just as the total stopping time does in the basin of one,
and finitely additive limits do not see a contradiction.

**What the horizon hides.** Let \(n<2^s\) have parity word \(w\) with
\(j\) odd letters over its first \(s\) steps. Then \(T^s(n)<3^j\)
(`iter_horizon`), so \(T^s(n)\) is the least non-negative residue
modulo \(3^j\) of the class \(\beta_w+3^j\mathbb Z_3\) of Section 1
(`iter_least_residue`). Beyond its horizon an integer orbit is the
canonical integer lift of a three-adic address, and its next \(L\)
parities are determined by, and determine, the \(L\) low binary
digits of that lift (Lemma 1.1). For an integer
\(0\le r<q\) with \(q\) odd, let \(z\) be the least residue of
\(r2^{-L}\) modulo \(q\). Then \(2^Lz=r+qm\) with
\(m=\lfloor2^Lz/q\rfloor\), so
\[
 r\equiv-q\left\lfloor\frac{2^Lz}{q}\right\rfloor\pmod{2^L}.
\]
The low binary digits of \(r\) are read off from the leading binary
digits of the real number \(z/q\). With \(r=T^s(n)\) and \(q=3^j\),
\(z\) is the least residue attached to the word \(w0^L\). So the
continuation of an integer orbit is governed by the position on the
real line, at dyadic scale, of a three-adic residue. Finite-level
\(L^1\) mixing also controls these canonical lifts.
Replacing a fine law by its coarse projection makes each fibre a
uniform arithmetic progression, which can be counted modulo a
power of two. Propositions 8.1 and 8.3 below use this observation
with Tao's Proposition 1.14; no separate characteristic-function
estimate is needed. For the tilted parity models associated with
ascent, Proposition 2.2 says that the three-adic law is singular,
so the required uniform \(L^1\) approximation fails. No analogous
estimate for ascending words or an individual exceptional orbit
is proved here. The standard counting bound for
starts below \(X\) that never descend below themselves, with exponent
\(H_2(\log_32)\approx0.95\), counts ascending parity words and stops
at the horizon. An improvement along these lines would follow from
archimedean equidistribution on ascending words; what is needed is
only an upper bound for the residues whose digits continue the
ascent. On the \(93{,}222\) ascending starts below \(2^{22}\)
the residues of \(T^{22}(a)\) modulo \(2^L\), \(L=4,8,12\), have the
collision probability of a uniform sample of that size to within
\(0.2\%\). The largest residue class has \(417\), \(40\) and \(9\)
members for \(L=8,12,16\), against mean occupancies \(364.1\),
\(22.8\) and \(1.4\), and \(87{,}491\) of the iterates are distinct.
That is an illustration, not a theorem.

**Proposition 8.1 (canonical representatives and continuation
classes).** For odd \(N\) write \(\mathrm{Syr}(N)=(3N+1)/2^{v}\) with
\(v\) the exact power of two in \(3N+1\), and call the exponents met
along the orbit the Syracuse valuations of \(N\). Let
\(a_1,a_2,\ldots\) be independent with \(\mathbf P(a_i=k)=2^{-k}\), as
in Section 2, put \(t=a_1+\cdots+a_n\), let \(N_n\) be the least
positive odd integer whose first \(n\) Syracuse valuations are
\(a_1,\ldots,a_n\), and put \(Y_n=\mathrm{Syr}^n(N_n)\). Equivalently,
choose an odd two-adic integer by Haar measure; \(N_n\) is the least
positive integer sharing its first \(t+1\) parities. Then:

1. \(N_n<2^{t+1}\), and \(Y_n\) is the odd integer in \([0,2\cdot3^n)\)
   congruent to \(F_n(a_1,\ldots,a_n)\) modulo \(3^n\).
2. For every \(A>0\) there is \(C_A\) such that for all \(n\ge1\), all
   \(L\ge0\) and all odd \(r\),
\[
 \Bigl|\mathbf P\bigl(Y_n\equiv r\bmod 2^{L+1}\bigr)-2^{-L}\Bigr|
 \le C_An^{-A}.
\]

In particular, for positive integers \(b_1,\ldots,b_h\) with sum
\(L\), the next \(h\) Syracuse valuations of the integer \(N_n\) after
\(Y_n\) are \(b_1,\ldots,b_h\) with probability
\(2^{-L}+O_A(n^{-A})\). For \(L\le B\log_2n\) the \(L\) parities that
follow the odd step at \(Y_n\) are within total variation
\(O_{A,B}(n^{-A})\) of fair coins. Proposition 8.3 strengthens this
to a linear window. Both statements use Tao's Proposition 1.14 as
an external theorem.

*Proof.* (1) An odd integer has first valuations \(a_1,\ldots,a_n\)
exactly when its first \(t+1\) parities form the word \(w1\),
\(w=10^{a_1-1}\cdots10^{a_n-1}\). These integers form one class modulo
\(2^{t+1}\) (Lemma 1.1), so \(N_n<2^{t+1}\) and
\(Y_n=T^t(N_n)\) is odd. The word \(w\) has \(n\) odd letters, so
by `iter_bound` with \(B=2\), \(Y_n<2\cdot3^n\). Composing the maps \(x\mapsto(3x+1)/2^{a_i}\) gives
\(T^t(x)=3^n2^{-t}x+F_n(a_1,\ldots,a_n)\) on the class, so
\(Y_n\equiv F_n\) modulo \(3^n\). An odd integer below \(2\cdot3^n\) is
determined by its residue modulo \(3^n\).

(2) Fix \(1\le m\le n\), put \(u=3^m\) and \(N=3^{n-m}\), and
replace the fine law by the uniform lift of its projection modulo
\(u\). The change in total variation is
\(\epsilon_{m,n}=\tfrac12\|\rho_n-\rho_m\|_1\).
For a coarse residue \(a\), let \(y_a\) be its odd lift below \(2u\).
Its \(N\) fine odd lifts are
\[
                 y_a+2uk,\qquad 0\le k<N.
\]
Modulo \(2^{L+1}\), these are indexed by
\((y_a-1)/2+uk\pmod{2^L}\). Since \(u\) is odd, each odd class is
visited either \(\lfloor N/2^L\rfloor\) or
\(\lceil N/2^L\rceil\) times. Its probability under a uniform fibre
therefore differs from \(2^{-L}\) by at most \(1/N\). Mixing the
coarse fibres and restoring the original law gives
\[
 \left|\mathbf P(Y_n\equiv r\ (2^{L+1}))-2^{-L}\right|
 \le\tfrac12\|\rho_n-\rho_m\|_1+3^{m-n},                 \tag{8.1}
\]
uniformly in \(L\) and the odd class \(r\).
Choose \(m=\max(1,\lfloor n/2\rfloor)\) and apply Tao's Proposition
1.14; its all-orders rate absorbs the exponential term and the
finitely many small \(n\). A prescribed next valuation word of total
\(L\) is one odd class modulo \(2^{L+1}\). The correspondence between
these classes and the next \(L\) parities is a bijection by Lemma 1.1.
Summing the individual-class errors gives the logarithmic-window
conclusion stated here; Proposition 8.3 keeps the full fibre count
and gives the stronger joint bound. ∎

**Remark 8.2 (the conditioning limitation).** Proposition 8.1 uses the
pushforward of the geometric word weights \(2^{-t}\). It is not a
density on the positive integers. The strengthened window below also
does not make the continuation independent of the full earlier word.

In fact, let \(W_n=(a_1,\ldots,a_n)\), and let \(G_{n,L}\) denote
the \(L\) parities at \(T(Y_n),\ldots,T^L(Y_n)\). Since \(N_n\), hence
\(G_{n,L}\), is determined by \(W_n\), one has the exact identity
\[
 d_{\rm TV}\bigl(\mathcal L(W_n,G_{n,L}),
       \mathcal L(W_n)\otimes{\rm Unif}(\{0,1\}^L)\bigr)
                  =1-2^{-L}.                          \tag{8.2}
\]
Condition on a word: its continuation is a point mass, whose distance
from uniform is \(1-2^{-L}\), and then sum over the countable word
law. A fair marginal therefore cannot be appended as a fresh
independent block to the entire previous history.

For the tilted-coin model of ascending words,
\(\theta\ge\log_3 2>\theta_c\), the law is singular (Proposition 2.2).
Its fine densities cannot have the uniform \(L^1\) approximation used
below. An actual exceptional orbit is one parity sequence, not a
sample from that tilted model. No conditional ascent estimate is
asserted.

**Proposition 8.3 (sharp marginal window, jointly with a coarse
ternary address).** Retain \(Y_n\) and \(G_{n,L}\) from above, and let
\(\mu_m\) be the law of \(\mathrm{Syr}_m\). For \(1\le m\le n\),
\(L\ge0\), set
\[
             M=2^L,\qquad N=3^{n-m},\qquad r=N\bmod M.
\]
Then
\[
\begin{split}
 &d_{\rm TV}\bigl(\mathcal L(Y_n\bmod3^m,G_{n,L}),
             \mu_m\otimes{\rm Unif}(\{0,1\}^L)\bigr)\\
 &\hspace{1em}\le\tfrac12\|\rho_n-\rho_m\|_1
                      +\frac{r(M-r)}{MN}
 \le\tfrac12\|\rho_n-\rho_m\|_1+\frac{2^L}{4\cdot3^{n-m}}.
                                                               \tag{8.3}
\end{split}
\]
Dropping the coarse address gives the same bound for the marginal
continuation law. The finite inequality itself holds for any fine
probability law and its coarse projection. For the Syracuse laws,
Tao's Proposition 1.14 gives the following consequences:

1. For each \(0<\varepsilon<1\) and \(A>0\), uniformly for
   \(L\le(1-\varepsilon)n\log_2 3\),
   \[
   d_{\rm TV}\bigl(\mathcal L(G_{n,L}),
                    {\rm Unif}(\{0,1\}^L)\bigr)
                      \ll_{A,\varepsilon}n^{-A}.        \tag{8.4}
   \]
   Thus the number of continuation bits can grow linearly with the
   number of prescribed odd steps.
2. For any sequence of nonnegative integers \(L_n\),
   \[
   d_{\rm TV}\bigl(\mathcal L(G_{n,L_n}),
                    {\rm Unif}(\{0,1\}^{L_n})\bigr)\longrightarrow0
       \quad\Longleftrightarrow\quad
                     \frac{2^{L_n}}{3^n}\longrightarrow0.
                                                               \tag{8.5}
   \]
   Equivalently, \(n\log_2 3-L_n\to+\infty\). The necessity
   uses an elementary concentration cylinder, without Tao's theorem.

*Proof of the finite transfer.* Write
\(\epsilon=\tfrac12\|\rho_n-\rho_m\|_1\). Replacing the fine
residue law by the uniform lift of its coarse projection changes
every pushed-forward law by at most \(\epsilon\) in total variation.
For a coarse residue \(a\), its odd lifts form exactly
\(y_a+2\cdot3^m k\), \(0\le k<N\), as in the proof of Proposition
8.1. Their binary class indices are
\((y_a-1)/2+3^m k\pmod M\). Multiplication by \(3^m\) permutes
classes modulo \(M\). Writing \(N=dM+r\), exactly \(r\) classes
occur \(d+1\) times and the other \(M-r\) classes occur \(d\) times.
The distance of this uniform-fibre image from uniform is therefore
\[
 \frac12\left(
   r\left|\frac{d+1}{N}-\frac1M\right|
  +(M-r)\left|\frac dN-\frac1M\right|\right)
          =\frac{r(M-r)}{MN}\le\frac M{4N}.
\]
This value is the same for every coarse address, so the distance
between the *joint* smoothed law and the product law is exactly that
value. Triangle inequality gives (8.3). The finite progression,
residue cancellation and numerator inequalities have supporting
kernel proofs in `HorizonTransfer.lean`.

*Rates and sufficiency.* For (8.4), take
\(m=\max(1,\lfloor\varepsilon n/2\rfloor)\). For large \(n\),
the second error in (8.3) is at most
\(\tfrac14 3^{-\varepsilon n/2}\), and the first is
\(O_{A,\varepsilon}(n^{-A})\) by Tao. Small \(n\) are absorbed in
the constant. More generally, if \(R_n=3^n/2^{L_n}\to\infty\), take
\(m_n=\lfloor\tfrac12\log_3 R_n\rfloor\). Eventually
\(1\le m_n\le n\), \(m_n\to\infty\), and
\(2^{L_n}/3^{n-m_n}\le R_n^{-1/2}\). Both terms in (8.3) tend to
zero. Only uniform \(L^1\) convergence across levels is needed for
this qualitative implication; the all-orders rate gives (8.4).

*Necessity.* The word of \(m\) exponents all equal to one has
weight \(2^{-m}\) and Syracuse residue \(-1\pmod{3^m}\), since its
integer numerator is \(3^m-2^m\). Thus
\(\mu_m(-1)\ge2^{-m}\). For \(n\ge m\), the whole coarse cylinder
\(Y_n\equiv-1\pmod{3^m}\) contains \(3^{n-m}\) possible odd lifts.
Its image in \(M=2^{L_n}\) binary classes has at most that many
elements. The actual law gives this image probability at least
\(2^{-m}\); the uniform law gives it probability at most
\(3^{n-m}/M\). Hence, at every finite depth,
\[
 d_{\rm TV}\bigl(\mathcal L(G_{n,L_n}),{\rm Unif}\bigr)
              \ge 2^{-m}-\frac{3^n}{2^{L_n}3^m}.         \tag{8.6}
\]
If \(2^{L_n}/3^n\) fails to tend to zero, there is a subsequence
and an integer \(K\ge1\) on which \(3^n/2^{L_n}\le K\). Choose
one fixed \(m\) with \(3^m\ge K2^{m+1}\), possible because
\((3/2)^m\to\infty\). Along that subsequence and once \(n\ge m\),
(8.6) is at least \(2^{-m-1}>0\). This proves necessity. The
all-one numerator identity and the cleared last inequality are
kernel checked. ∎

The [transfer verifier](../src/bin/verify-horizon-transfer.rs) checks 1,760
arithmetic-progression rows, exact full Syracuse laws through depth
six, 266 joint and marginal transfer cases and exact smoothing
errors, 31,120 single-atom inequalities, and 266 cylinder lower
bounds. Binary widths include 32 and 64 as support-size controls.
It gives explicit positive lower-bound certificates for \(1\le K\le64\).
The 14 kernel roots cover finite arithmetic. The total-variation
assembly, asymptotic implications and the conditioning identity
(8.2) are written proofs, without independent review. These results
use the existing mixing input, not the new \(L^p\) estimate of
Proposition 2.11. They strengthen the canonical marginal continuation
window and do not remove the conditioning limitation of Remark 8.2.

**Proposition 8.4 (rare-event transfer for uniform integer starts).**
Put \(\alpha=\tfrac12\log_2 3\), and let
\[
 \mathcal B_{s,L}(x)=
       (\varepsilon(T^s x),\ldots,\varepsilon(T^{s+L-1}x)).
\]
For every \(0<c<\alpha\) and \(A>0\), there is \(C_{A,c}\) such
that for all integers \(s\ge1\), \(0\le L\le cs\), and every set
\(B\subseteq\{0,1\}^L\),
\[
 \mathbf P_{1\le x<2^s}\bigl(\mathcal B_{s,L}(x)\in B\bigr)
       \le s^2\frac{|B|}{2^L}+C_{A,c}s^{-A}.             \tag{8.7}
\]
The probability on the left is uniform on the indicated positive
integers. This is an upper bound for rare events, not a claim that
the whole block law is close to uniform in total variation.

In particular, for \(0<c_1<c_2<\alpha\), \(\eta>0\) and every
\(A>0\), uniformly for \(c_1s\le L\le c_2s\),
\[
 \#\left\{1\le x<2^s:
     \left|\frac1L\sum_{j=0}^{L-1}\varepsilon(T^{s+j}x)
                          -\frac12\right|>\eta\right\}
                     \ll_{A,c_1,c_2,\eta}2^s s^{-A}.    \tag{8.8}
\]
One can use each start's own binary horizon
\(s(x)=\lceil\log_2(x+1)\rceil\) and
\(L(x)=\lfloor c s(x)\rfloor\), \(0<c<\alpha\): the analogous
exceptional count for \(x\le X\) is
\(O_{A,c,\eta}(X(\log X)^{-A})\), omitting the finitely many
starts with \(L(x)=0\).

*Proof for odd starts.* The first \(s\) parities of a uniform odd
integer below \(2^s\) have first entry one and \(s-1\) independent
fair entries (Lemma 1.1). Let \(t<s\) be the position of the last
odd entry and let \(n\) be the number of earlier odd entries. Thus
the first \(n\) complete Syracuse valuations have total \(t\),
and \(n\) has law \({\rm Binom}(s-1,1/2)\).

Choose small \(\zeta,\varepsilon>0\) with
\(c<(1-\varepsilon)(1/2-\zeta)\log_2 3\). For an arbitrarily
large fixed \(D_0\), put \(D=\lceil D_0\log_2(s+1)\rceil\).
Except for probability \(O(e^{-\kappa s}+s^{-D_0})\), elementary
binomial concentration and the trailing-zero count give
\[
                n\ge(1/2-\zeta)s,\qquad s-t\le D.
\]
For large \(s\) these are positive \(n\), and
\(H=s-t+L-1\le cs+D\le(1-\varepsilon)n\log_2 3\).

Fix one such \((n,t)\). A word \(w\) of length \(n\) and total
\(t\) has one least odd representative \(N_w<2^{t+1}\). All its
representatives below \(2^s\) are exactly
\[
 N_w+2^{t+1}k,\qquad 0\le k<K:=2^{s-t-1}.
\]
After \(t\) steps they are
\(Y_w+2\cdot3^n k\), by the kernel identity `iter_class`.
For each fixed \(k\), adding \(2\cdot3^n k\) permutes the odd
binary classes modulo \(2^{H+1}\). Consequently Proposition 8.3
bounds the distance of this shifted word-law continuation from
fair \(H\)-bit strings by \(O_Q(s^{-Q})\) for every \(Q>0\),
uniformly in \(n,t,k\) in these ranges. Under fair \(H\)-bit strings,
the selected coordinates \(s-t,\ldots,s-t+L-1\) fall in \(B\)
with probability \(|B|/2^L\).

Each word of total \(t\) has geometric probability \(2^{-t}\).
Dropping the restriction on its total, as well as the restriction
that \(t\) was the last odd position before \(s\), therefore bounds
the number of bad words at fixed \((n,t,k)\) by
\[
            2^t\bigl(|B|/2^L+O_Q(s^{-Q})\bigr).
\]
Distinct words have distinct least representatives, because an
integer has only one initial valuation word. Sum over \(k<K\) and
divide by the number \(2^{s-1}\) of odd starts. The factor cancels
exactly: \(K2^t=2^{s-1}\), proved by `binary_class_partition`.
There are at most \(s^2\) possible pairs \((n,t)\). Adding the bad
prefixes and taking \(Q>A+2\), \(D_0>A\), proves (8.7) for odd
starts. The case \(L=0\) is immediate.

*All positive starts.* Write \(x=2^a u\) with \(u\) odd. The
fraction with \(a>\lceil D_1\log_2(s+1)\rceil\) is
\(O(s^{-D_1})\). In every other group, \(u\) is uniform among the
odd integers below \(2^{s-a}\), and
\(T^{s+j}x=T^{s-a+j}u\). Fix \(c'\) strictly between \(c\) and
\(\alpha\). For large \(s\), one has
\(L\le cs\le c'(s-a)\), so the odd-start result applies with
height \(s-a\), with \((s-a)^2\le s^2\) and error
\(O_A(s^{-A})\). Average the groups, and choose \(D_1>A\).

*Frequency and the individual horizon.* For independent fair bits,
the probability of the deviation in (8.8) is at most
\(2\exp(-2\eta^2L)\), by the elementary exponential-moment bound
for a binomial variable. Substitute this set \(B\) into (8.7).
For each individual horizon, sum (8.8) over the dyadic bands
\([2^{s-1},2^s)\), discarding \(x\le\sqrt X\). On the other
bands \(s\) is comparable to \(\log X\), and their lengths sum
to \(O(X)\). This gives the claimed count. ∎

The same [verifier](../src/bin/verify-horizon-transfer.rs) checks 16,382
actual odd integer starts across binary heights 2 through 14, the
representative and translation identities, and 116 exact rare-event
counting inequalities against the full finite Syracuse laws, 36 of
them with a nonzero exceptional count. These checks do not certify
the asymptotic estimates. Proposition 8.4 is a written consequence
of Tao 1.14 and the preceding finite counting, with no independent
review. Its exceptional upper bound is still compatible with a
sparse non-descending orbit or additional cycles. It supplies no
estimate conditioned on that exceptional set.

**No pointwise convergence conclusion.** The integers form a null set in
\(\widehat{\mathbb Z}\). Section 6 supplies density statements, and
Proposition 8.4 bounds exceptional counts for a finite continuation
window. Neither excludes every individual exceptional orbit.

## 9. Verification scope

Command:

```sh
cargo run --release --locked --bin verify-profinite-ergodicity -- --threads 16 --limit 16777216 \
  --exact-levels 6 --float-levels 13 --fixed-time 16 --tilted-levels 11
cargo run --release --locked --bin verify-syracuse-collision -- --threads 16
cargo run --release --locked --bin verify-syracuse-diagonal -- --threads 16
cargo run --release --locked --bin verify-syracuse-energy -- --threads 16
cargo run --release --locked --bin verify-horizon-transfer -- --threads 16
```

- **Kernel.** One fresh Lean 4.33.1 build (commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), 22 theorem roots. Two
  are axiom free; the others use only `propext`, `Quot.sound` and, in
  one case, `Classical.choice`. No native evaluation, no added axiom.
  They prove class transport for one and for \(t\) steps, the inverse
  branches, three-adic contraction, the horizon bound, the
  least-residue identity, the quotient identity for low binary
  digits and the shift between successive Syracuse preimages,
  pointwise transport of invariant
  predicates, invariance of the basin and of predecessor sets, both
  forms of the branch translation, and \(\sum_w3^{j(w)}=4^t\). The
  kernel covers this finite arithmetic only. It contains no measure
  theory and none of Theorems 1 to 7.
- **Exact rational.** Laws of \(\mathrm{Syr}_m\) for \(m\le6\) from
  Tao's Lemma 1.12: total mass, full support on residues prime to
  three, all 15 marginal consistencies, exact second moments, and the
  second-moment recursion of Proposition 2.4 for \(n\le5\). The
  stopped-chain law of Lemma 3.1 for \(n\le5\): all 81 residue masses
  modulo \(3^n\) equal those of \(L_1\rho_{n-1}\). The stationary law
  of Proposition 5.3 on \(\mathbb Z/3^k\), \(k\le4\): the formula for
  \(\varrho_\infty\) gives an exactly stationary vector with masses
  \(0,\tfrac13,\tfrac23\) modulo three, and the chain modulo
  \(3^kM\), \(M\in\{1,5,7,11,35\}\), has one recurrent class. Exact collision
  sums for the fixed-time chain through \(t=16\), with the diagonal
  identity at each \(t\). The exact law modulo \(2^{L+1}\),
  \(L\in\{1,2,4,6,8\}\), of the odd lift in Proposition 8.1 for
  \(n\le6\).
- **Exact integer.** 18,560 finite counting identities on actual
  integers: stopping-time residues modulo \(2,3,5\), joint residues of
  stopping time and odd-step count, and basin labels for \(3x-1\), over
  eight moduli \(M\), every class modulo \(2M\) and five cutoffs up to
  about \(1.68\times10^7\). Tables were spot-checked against direct
  iteration. The horizon bound, the least-residue identity and the
  binary-digit identity of Section 8, exhaustively for every start
  below \(2^s\), \(s\le16\), and \(L\le12\): 1,572,840 cases. Part 1
  of Proposition 8.1 for every tuple of valuations with total at most
  \(17\): 131,071 cases, each tuple met exactly once.
- **Floating point and statistics (illustration only).** Syracuse
  densities through \(m=13\), with the residue laws of the odd lift
  of Proposition 8.1. Tilted laws for
  \(\theta=0.2,\,0.5,\,0.58,\,0.6309,\,0.75,\,0.9\) through
  \(m=11\), with the threshold \(\theta_c=0.60909\). Joint cells of
  stopping time modulo two and odd-step count modulo five at single
  cutoffs \(2^{16},\ldots,2^{24}\) against two-octave window means. On \(n\le2^{24}\): class
  proportions of the \(3x-1\) basins deviate from the global ones by
  at most \(0.0031\) over 14 moduli up to 81; stopping-time residues
  modulo \(2,3,5\) deviate from uniform by at most \(0.0038\) over the
  same classes, and odd-step-count residues by at most \(0.0091\);
  normalized exponential sums against three irrational rotations are
  below \(10^{-4}\). Collision probabilities and class sizes of
  \(T^{22}(a)\) modulo \(2^L\) on the ascending starts below
  \(2^{22}\). These finite
  samples carry no asymptotic claim.
- **Affine-pair follow-up, separate record.** Nineteen kernel roots in
  `SyracuseCollision.lean` cover normalized coefficients, even offsets,
  the all-depth exclusion of the identity relation, the power congruence
  (2.8) and the reachable congruent relations. Only `propext`, `Quot.sound`
  and, in three roots, `Classical.choice` occur; no native evaluation.
  The independent forward rational law and the exact finite checks are
  described after (2.10). This record authenticates the new source,
  verifier and note, plus the preceding verifier and its refreshed
  record. It does not prove a uniform collision bound.
- **Diagonal follow-up, separate record.** Two fresh sequential Lean
  builds (the pair module followed by `SyracuseDiagonal.lean`) and 15
  new audited roots: diagonal normalization, geometric weights and
  parity, a cleared-denominator drift inequality, exact power
  valuations and the tail exponent inequality. Only standard logical
  axioms occur; no native evaluation. Exact finite checks compare the
  backward diagonal recurrence with the independent forward tilted
  law, as detailed after (2.17). The infinite bounds in Propositions
  2.8 and 2.9 are written proofs, with no new external analytic input.
- **Unrestricted energy follow-up, separate record.** Twelve kernel
  roots in `SyracuseEnergy.lean` prove fixed-total word injectivity,
  the finite rank bound and the moment polynomial identities. Exact
  rational checks use 31,179 words, independent generating-function
  jets through depth 32 and full laws through depth five. The source
  record identifies the external manuscript supplying the counting
  method; its companion Lean development was not rebuilt. Proposition
  2.10 needs no mixing theorem. Proposition 2.11 retains Tao 1.14.
- **Canonical-residue and integer transfer, separate record.** Fourteen kernel
  roots in `HorizonTransfer.lean` check odd lifts, arithmetic
  progressions, permutation modulo powers of two, the cleared
  total-variation formula and the concentration-cylinder arithmetic.
  Exact checks cover 1,760 progression rows and 266 transfer cases,
  as detailed after Proposition 8.3, plus 16,382 actual integer starts
  and 116 exact rare-event comparisons for Proposition 8.4.
  The revised horizon proof uses
  only the existing external Proposition 1.14; no Fourier theorem or
  additional analytic estimate is required.
- **Written, not machine checked.** Theorems 1 to 7, Propositions 2.2,
  2.4 to 2.11, 5.3, 8.1, 8.3 and 8.4, Lemma 7.1 and the corollaries.
  Propositions 2.6 to 2.11, the revised Proposition 8.1 and Proposition
  8.3 and 8.4 have no independent review; their finite arithmetic is
  checked separately as above. The first independent
  adversarial reading found no error in Theorems 1 to 4 and
  Corollaries 6.1 to 6.4, asked for fuller proofs of Theorems 5 to 7,
  which Lemma 7.1 now supplies, and corrected one wrong inference in
  Section 8. The second reading covered Proposition 2.2, Lemma 7.1,
  the rewritten proofs of Theorems 5 to 7 and Section 8; it found no
  failing step and corrected a numerical description in Remark 2.3.
  The third covered Proposition 5.3, the rewritten Remark 2.3, the
  resonance remark after Theorem 5 and the horizon paragraph; it found
  no theorem-level error, corrected one heuristic sentence and one
  wording, and asked for the short sentences now added. The
  corrections made after the third reading were not re-read.
- **External, not replayed.** Tao's Proposition 1.14 and identities
  (1.3), (1.23), used by Theorems 1 to 7 and Propositions 8.1 and
  8.3 and 8.4. The positive predecessor
  density theorem, used in Corollary 6.4, in the remark after
  Theorem 5 and in Section 8. This project's written minimum law,
  used in the remark after Corollary 6.2 and in Section 8; it is not
  machine checked either.
