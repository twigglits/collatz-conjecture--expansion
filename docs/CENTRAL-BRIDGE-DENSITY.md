# Fixed-total energy and central Syracuse densities

**Status, 2026-11-21: an unconditional written fixed-total energy
bound, and a written central-density theorem under the existing
joint-mixing premise. Supporting kernel arithmetic and exact finite
checks are separate evidence. Collatz remains unresolved.** Neither
result conditions on survival or controls an individual integer orbit.

The [central-moment barrier](CENTRAL-MOMENT-BARRIER.md) excludes a
target-density exponent above \(1/2\) with polynomial cost. Keeping
the exact valuation total improves the elementary square-root
transfer coefficient from \(\sqrt{1+2n/3}\) to \(\sqrt3\).
For the central total, there is a further conditional improvement:
under the same written joint-mixing input used in the
[integer-horizon theorem](INTEGER-HORIZON-TRANSITION.md), every exponent
strictly below \(1/2\) has a constant cost after normalizing the mark.
There is also a finite-conditioning bias of order \(1/n\); one must
not transfer the unconditioned all-orders convergence rate unchanged.

## 1. Notation and conditional density theorem

Let \(a_1,\ldots,a_n\) be independent with
\(\mathbf P(a_i=j)=2^{-j}\), \(j\ge1\), and put
\[
 A_n=\sum_i a_i,\qquad
 F_n=\sum_{i=1}^n3^{i-1}2^{-(a_1+\cdots+a_i)}
                                     \pmod{3^n}.
\]
Write \(\lambda_3\) for Haar probability on all of \(\mathbb Z_3\),
and let
\[
 g_n=3^n\mathbf P(F_n=\cdot\pmod{3^n}\mid A_n=2n)
\]
be the conditional density, lifted to \(\mathbb Z_3\).
The normalizing probability is
\[
 p_n=\mathbf P(A_n=2n)=4^{-n}\binom{2n-1}{n-1}.           \tag{1}
\]
Let \(\rho_m\) and \(\rho\) be the unconditioned finite and limiting
Syracuse densities from the [profinite note](PROFINITE-ERGODICITY.md).

Two **written analytic inputs** are used:

1. Premise (J) of the integer-horizon note: for the unnormalized
   fixed-total subprobability law, its total-variation distance to
   its uniform lift from depth \(m\) is \(O_B(m^{-B})\) for every
   \(B>0\), uniformly in depth and total.
2. Proposition 2.11 of the profinite note:
   \(\|\rho_m-\rho\|_q=O_{q,B}(m^{-B})\) for every \(1\le q<2\)
   and \(B>0\). In particular \(\sup_m\|\rho_m\|_q<\infty\).
   The same note establishes \(\rho\notin L^2\).

The first input is the project's unformalized extension retaining
the valuation sum. The second combines its written energy argument
with Tao's external fine-scale mixing estimate. The present finite
checks do not establish either input.

**Theorem.** Under these inputs, for \(1\le p<2\) and
\(0<\beta<(2-p)/p\),
\[
 \boxed{\|g_n-\rho\|_{L^p(\lambda_3)}\ll_{p,\beta}n^{-\beta},
       \qquad \sup_n\|g_n\|_p<\infty.}                    \tag{2}
\]
Furthermore,
\[
 \mathbf P(F_n\equiv1\pmod3\mid A_n=2n)
       =\frac13+\frac{4}{27n}+O(n^{-2}).                 \tag{3}
\]
Thus the total-variation distance from \(\rho\lambda_3\) is at
least a positive constant times \(1/n\) for all sufficiently
large \(n\). The upper rate in (2) is not claimed optimal for
\(p>1\). At \(p=2\), the norms are unbounded, since an \(L^1\)
limit of densities with uniformly bounded \(L^2\) norms would
belong to \(L^2\). Consequently the range of uniform strong
\(L^p\) bounds, among \(p\ge1\), is exactly \(1\le p<2\).

## 2. A constant energy bound at every fixed total

This section uses no mixing premise or external analytic theorem.
For a positive word \(w=(a_1,\ldots,a_n)\), write
\[
 B(w)=\sum_{i=1}^n3^{i-1}2^{a_{i+1}+\cdots+a_n},\qquad
 y(w)=B(w)/3^n .
\]
Then \(F_n(w)=2^{-A(w)}B(w)\bmod3^n\). At fixed length and
total, \(B(w)\) identifies the word. The finite rank argument
in Proposition 2.10 of the profinite note consequently gives,
for each residue fibre of size \(m_{n,t}(r)\),
\[
 m_{n,t}(r)^2
   \le\sum_{\substack{A(w)=t\\F_n(w)=r}}(1+2y(w)).
                                                               \tag{A1}
\]
Define the nonnegative coefficient
\[
 H_n(t)=3^n4^{-t}\sum_{A(w)=t}(1+2y(w)).
\]
Summing (A1) over residues shows
\[
 3^n4^{-t}\sum_r m_{n,t}(r)^2\le H_n(t).                 \tag{A2}
\]
The earlier estimate bounded each coefficient by their sum
\(1+2n/3\). The exact generating function gives a bound
independent of \(n\) and \(t\).

Work with formal power series
\[
 u(z)=\sum_{a\ge1}3\,4^{-a}z^a=\frac{3z}{4-z},\qquad
 v(z)=\sum_{a\ge1}2^{-a}z^a=\frac{z}{2-z},
\]
and
\[
 Y_n(z)=\sum_{|w|=n}3^n4^{-A(w)}y(w)z^{A(w)}.
\]
Every coefficient is a finite sum. Prepending an outer letter
to a length-\(n\) word gives
\(y(av)=y(v)+2^{A(v)}/3^{n+1}\), so
\[
 Y_0=0,\qquad Y_{n+1}=uY_n+\frac{u}{3}v^n,\qquad
 \sum_tH_n(t)z^t=u^n+2Y_n.                              \tag{A3}
\]
The elementary relation
\(2(1-z)u=3(2-z)(u-v)\) and induction give
\[
 (1-z)(u^n+2Y_n)=(3-2z)u^n-(2-z)v^n.                  \tag{A4}
\]
Equivalently,
\[
 \sum_tH_n(t)z^t
        =u^n+\frac{2-z}{1-z}(u^n-v^n).
\]
Let
\[
 G_n(t)=3^n4^{-t}\binom{t-1}{n-1},\qquad
 V_n(t)=2^{-t}\binom{t-1}{n-1},\qquad
 D_n(t)=\sum_{s\le t}(G_n(s)-V_n(s)),                   \tag{A5}
\]
where both point masses are zero below \(n\) and \(D_n(-1)=0\).
The first two are probability distributions: they are the sums
of \(n\) independent letters with respective probabilities
\(3\,4^{-a}\) and \(2^{-a}\). Extracting a coefficient gives
\[
 H_n(t)=G_n(t)+2D_n(t)-D_n(t-1)
       =D_n(t)+2G_n(t)-V_n(t).                         \tag{A6}
\]
Since \(D_n(t)\le1\), \(G_n(t)\le1\), and \(V_n(t)\ge0\),
\[
 \boxed{3^n4^{-t}\sum_r m_{n,t}(r)^2
                   \le H_n(t)\le3\quad(n\ge1,\ t\ge n).} \tag{A7}
\]
Only upper bounds on the two cumulative probabilities are needed;
no estimate of their difference or asymptotic limit is used.

In particular, the unnormalized density of the event \(A_n=t\)
has squared \(L^2(\lambda_3)\) norm at most three. Its mass on
any set of ternary residues of Haar measure \(\delta\) is at
most \(\sqrt{3\delta}\), by Cauchy--Schwarz.
This is a bound for each fixed total separately. Summing the
densities over all totals introduces cross terms; it does not
give a uniform bound on the unconditioned second moment.

The kernel module proves the rational recurrence identity and
coefficient arithmetic. Identifying that recurrence with these
formal power series and applying the fibre inequality are written
finite-counting steps. The verifier separately enumerates all
positive compositions of totals through eighteen and checks (A6)
against their integer numerators.

## 3. A uniform comparison for every short prefix

For \(r\ge1\), let
\[
 b_r(t)=\mathbf P(A_r=t)
       =2^{-t}\binom{t-1}{r-1}\quad(t\ge r),
\]
and zero for \(t<r\). Its consecutive ratio is
\[
 2(t+1-r)b_r(t+1)=t\,b_r(t).                             \tag{4}
\]
This makes \(2r-1\) a mode, including \(r=1\). Comparing that
mode with \(p_r=b_r(2r)\) gives
\[
             \sup_t b_r(t)\le2p_r.                     \tag{5}
\]
Also
\[
 2(r+1)p_{r+1}=(2r+1)p_r,\qquad
                   rp_r\le(r+1)p_{r+1}.                \tag{6}
\]
Hence \(lp_l\le np_n\) for \(1\le l\le n\). In particular,
\[
 l\ge n/2\Longrightarrow p_l\le2p_n,
                 \qquad p_n\ge\frac1{4n}.              \tag{7}
\]

For a specific prefix \(w=(a_1,\ldots,a_m)\) of sum \(s\),
independence gives the exact likelihood ratio
\[
 \frac{\mathbf P((a_1,\ldots,a_m)=w\mid A_n=2n)}
      {\mathbf P((a_1,\ldots,a_m)=w)}
                   =\frac{b_{n-m}(2n-s)}{p_n}.          \tag{8}
\]
If \(1\le m\le n/2\), (5) and (7) therefore prove the **pointwise**
bound
\[
                          0\le\frac{b_{n-m}(2n-s)}{p_n}\le4.
                                                               \tag{9}
\]
It is uniform over all prefixes, including unusually large sums.
Reduction of \(F_n\) modulo \(3^m\) depends only on its first \(m\)
outer gaps. Thus, if \(g_n^{[m]}\) is its conditional density
projected to depth \(m\) and lifted uniformly,
\[
                           0\le g_n^{[m]}\le4\rho_m.    \tag{10}
\]
The chronological order is reversed when interpreting actual
trajectories; reversal preserves the total and the word law.

The kernel file checks the consequences of the consecutive
probability ratios, the mode comparison, and (7)–(9).
Identifying its rational sequences with the binomial probabilities
and pushing the prefix law through \(F_m\) are written steps.

## 4. The prefix comparison tends to equality

Conditioning \(A_n=2n\) is equivalent to placing \(n-1\) successes
uniformly among the first \(2n-1\) binary positions, with the last
success at position \(2n\). The first \(m\) gaps end at the \(m\)-th
success.

For \(L\le2n-1\), couple sampling \(L\) positions without replacement
to sampling with replacement. The collision probability is at most
\(L(L-1)/(2(2n-1))\). Each replacement draw is Bernoulli with
parameter \((n-1)/(2n-1)\); coupling those draws to fair bits costs
at most \(L/(2(2n-1))\). The total-variation error for the first
\(L\) bits is consequently at most \(L^2/(2(2n-1))\).

Under the original independent gap law,
\[
 \mathbf P(A_m>4m)
       \le 2^m(3/4)^{4m}=(81/128)^m,                    \tag{11}
\]
by Markov's inequality and
\(\mathbf E(4/3)^{A_m}=2^m\). Under the conditioned law the
same event costs at most four times this, by (9).
Take \(L=4m\), which is admissible for \(n\ge2m+1\).
On the complement of these two events the first \(m\) gaps are
determined by those bits. Therefore their laws have distance at most
\[
 \boxed{\frac{8m^2}{2n-1}+5(81/128)^m.}                 \tag{12}
\]
This is deliberately a simple coupling estimate; no independence
is assumed under the fixed-total law.
Pushing through \(F_m\) gives
\[
 \|g_n^{[m]}-\rho_m\|_1
                  \ll m^2/n+(81/128)^m.                \tag{13}
\]

## 5. Mixing and interpolation

The unconditional fixed-total estimate (A7) gives
\[
 \|p_ng_n\|_2^2\le3.
\]
With (7), this supplies the polynomial bound
\[
                  \|g_n\|_2^2\le48n^2.                 \tag{14}
\]
The sharper estimate from the central-binomial asymptotic is not
needed. Conditional expectation contracts \(L^2\), so the same
polynomial control holds for the coarse projection and their
difference.

After division by \(p_n\), premise (J) and (7) give
\[
             \|g_n-g_n^{[m]}\|_1\ll_B n\,m^{-B}.        \tag{15}
\]
Choose \(m=\lfloor n^\varepsilon\rfloor\), with
\(0<\varepsilon<1/2\), increasing \(n\) if necessary so
\(n\ge2m+1\). Interpolating (15) with (14) shows that
\[
              \|g_n-g_n^{[m]}\|_p\ll_{p,D}n^{-D}
                 \quad(1\le p<2)                       \tag{16}
\]
for every \(D>0\), by choosing the exponent in (J) sufficiently
large. All constants may depend on the chosen \(\varepsilon\).

Fix \(p<q<2\). By (10) and the second analytic input,
\[
 \|g_n^{[m]}-\rho_m\|_q
                   \le5\|\rho_m\|_q\ll_q1.
\]
Interpolation with (13), using
\(\theta=(q-p)/(p(q-1))\), gives
\[
 \|g_n^{[m]}-\rho_m\|_p
                  \ll n^{-(1-2\varepsilon)\theta}.      \tag{17}
\]
For \(p=1\), (13) directly gives the same conclusion with
\(\theta=1\). The difference \(\rho_m-\rho\) is smaller than
any prescribed inverse power of \(n\), by the second analytic
input. Finally, choose \(q\) sufficiently close to \(2\), then
\(\varepsilon\) sufficiently small, so that
\[
             (1-2\varepsilon)\theta>\beta.
\]
Since \(\theta\) tends to \((2-p)/p\), (16)–(17) prove (2).
Finitely many small \(n\) are included by enlarging the constant.

## 6. A nonzero bias already in the first ternary digit

For \(n\ge2\), the first-gap probability is
\[
 \mathbf P(a_1=k\mid A_n=2n)
 =\frac{\binom{2n-k-1}{n-2}}{\binom{2n-1}{n-1}}
 =\frac{(n-1)\prod_{j=0}^{k-2}(n-j)}
        {\prod_{j=1}^{k}(2n-j)},\quad 1\le k\le n+1,     \tag{18}
\]
where the numerator product is empty at \(k=1\).
Expanding the logarithm of its ratio to \(2^{-k}\) gives
\[
 2^{-k}\left[1+\frac{-k^2+7k-8}{4n}
                    +O\!\left(\frac{1+k^4}{n^2}\right)\right]
                                                               \tag{19}
\]
uniformly for \(k\le n^{1/4}\). To justify summing the expansion,
use (9) with \(m=1\) on the remaining tail, together with the
geometric tail of \(2^{-k}(1+k^4)\). Its contribution is
exponentially small in \(n^{1/4}\), and the summed remainder in
(19) is \(O(n^{-2})\).

Modulo three, \(F_n=2^{-a_1}\). It is one exactly for even \(a_1\).
The elementary geometric sums over positive even \(k\) are
\[
 \sum2^{-k}=\frac13,\quad
 \sum k2^{-k}=\frac89,\quad
 \sum k^22^{-k}=\frac{80}{27}.
\]
The first-order coefficient is therefore
\[
 \frac14\left[-\frac{80}{27}+7\frac89-8\frac13\right]
                           =\frac4{27}.
\]
This proves (3). The unconditioned limiting law gives mass \(1/3\)
to this cylinder, so it detects a nonvanishing \(1/n\) error.
Only the finite coefficient identities are kernel checked here;
the Taylor remainder and asymptotic conclusion are written.

## 7. Transfer to the central integer mark

Use exactly the mark of the central-moment note: odd starts below
\(2^{2n+1}\), last odd position \(2n\), and \(n\) earlier odd
positions. Its mass is \(p_n\), and its odd endpoint is the
canonical odd lift in \([1,2\cdot3^n)\). This lift bijects residues
modulo \(3^n\) with those \(3^n\) odd integers.

For a target subset \(A\), let \(\delta=|A|/3^n\) and let \(P_n(A)\)
be the unnormalized source probability. Hölder and (2) give,
for every \(0<\eta<1/2\),
\[
 \boxed{P_n(A)\le C_\eta p_n\delta^\eta
                 \ll_\eta n^{-1/2}\delta^\eta.}          \tag{20}
\]
Here \(p=1/(1-\eta)<2\). The last comparison is the usual
central-binomial estimate; the exact-mass form does not need it.
The cost after division by the mark mass \(p_n\) does not grow
with \(n\). The unconditional elementary estimate (A7) instead
gives \(P_n(A)\le\sqrt3\,\delta^{1/2}\), without the \(p_n\) factor.

The two bounds have different exponents and different dependencies:
(20) uses (J); the square-root bound does not. The earlier
exponential obstruction for \(\eta>1/2\) is consistent with (20).
The critical **weak** estimate at \(\eta=1/2\) with cost \(C p_n\)
is not decided by failure of strong \(L^2\) integrability.

Neither (20) nor (2) applies after conditioning on ascent or on
never descending below a starting value. Those histories have a
different count/total ratio and can have exponentially small
probability under the law used here. This result supplies no
uniform linear weighted tail of actual Collatz minima and does
not prove \(p_1=1\).

## 8. Verification

[CentralBridgeDensity.lean](../lean/CentralBridgeDensity.lean)
checks seventeen supporting arithmetic roots, with standard axioms
only and no native evaluation. The generating-function and binomial
identifications, coupling argument, analytic inputs, interpolation,
and asymptotic conclusions remain written.

[The verifier](../src/bin/verify-central-bridge-density.rs) authenticates
the existing central-moment, horizon and energy records; rebuilds
the new module; checks the coefficient identity and fibre bounds
against integer word numerators; checks exact probability ratios
and prefix likelihoods; enumerates central word laws; encloses their
\(3/2\)-moments by rational square-root bounds; and checks finite
first-digit biases. These data test the finite formulae, not the
infinite joint-mixing premise.

    cargo run --release --locked --bin verify-central-bridge-density -- --threads 16

[Verification record](../results/central-bridge-density/verification.json).
