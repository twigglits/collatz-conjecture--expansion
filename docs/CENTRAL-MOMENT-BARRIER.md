# The square-root transfer exponent is sharp at central totals

**Status, 2026-11-21: written proof of a limitation of an estimate,
not a proof or disproof of Collatz.** Even for the central mark
\((n,t)=(n,2n)\), the power \(1/2\) in the
[arbitrary-target transfer bound](POWER-SAVING-DESCENT.md#53-the-transfer-inequality-and-the-stage-inequality)
cannot be increased while retaining a factor polynomial in the depth.
In fact, an exponential factor is necessary. A weaker obstruction
already uses unions of ternary residue classes at depth of order
\(\sqrt n\); the exponential bound uses depth proportional to \(n\).
It does not rule out a stronger estimate
for the particular target sets arising in a descent argument.

Ten arithmetic results in
[CentralMomentBarrier.lean](../lean/CentralMomentBarrier.lean) are
kernel checked, including the large integer comparison in Section 6.
Real moments, finite probability assembly and the existence of the
target set below remain written mathematics, without independent
review. [Exact finite checks](../results/central-moment-barrier/verification.json)
are separate evidence. No new external analytic theorem is used.

## 1. The central mark and the precise estimate being ruled out

Let \(s=2n+1\). Among odd starts \(1\le x<2^s\), consider those whose
last odd position before time \(s\) is \(t=2n\), with exactly \(n\)
earlier odd positions. Their \(n\) positive valuation gaps have total
\(2n\), and their odd image \(z=T^{2n}(x)\) satisfies

\[
                         1\le z<2\cdot3^n.
\]

Every positive gap word of this length and total has exactly one
such start. There are \(\binom{2n-1}{n-1}\) words. Each start has
probability \(2^{-2n}\) under the uniform law on all odd starts
below \(2^{2n+1}\).

For an arbitrary subset \(A\) of the \(3^n\) odd integers in
\([1,2\cdot3^n)\), write

\[
 \begin{split}
 P_n(A)&=2^{-2n}\#\{x:\text{mark}(x)=(n,2n),\ T^{2n}(x)\in A\},\\
 \delta_n(A)&=|A|/3^n.
 \end{split}                                                 \tag{1}
\]

This is an **unnormalized** probability: the whole mark has mass
\(p_n=2^{-2n}\binom{2n-1}{n-1}\), of order \(n^{-1/2}\).
The same-total collision calculation gives

\[
                 P_n(A)\le\sqrt{1+2n/3}\ \delta_n(A)^{1/2}. \tag{2}
\]

**Theorem.** For each \(1/2<\eta<1\), there are positive constants
\(c_\eta,C_\eta,N_\eta\) such that, for every \(n\ge N_\eta\), any
constant \(K_n\) satisfying

\[
                    P_n(A)\le K_n\delta_n(A)^\eta
                       \quad\text{for every }A             \tag{3}
\]

must satisfy

\[
                    K_n\ge C_\eta n^{-1}\exp(c_\eta n).
                                                               \tag{4}
\]

Thus no bound (3) with \(K_n\) bounded by a fixed polynomial in \(n\)
can hold uniformly. The conclusion also holds after normalizing by
the mark mass \(p_n\), since that would imply the unnormalized bound.
These marks are central contracting totals; no ascending-history
conditioning is imposed or inferred.

There is an explicit written consequence. At

\[
 n=150999040,\qquad s=301998081,
\]

some union \(A\) of classes modulo \(3^{4096}\), restricted to the
odd integers in \([1,2\cdot3^n)\), satisfies

\[
                        P_n(A)>n\,\delta_n(A)^{3/5}.       \tag{5}
\]

The set's existence follows from the moment proof; its elements are
not enumerated. Equation (5) is a counterexample to this proposed
transfer inequality, not a nonconvergent Collatz trajectory.

## 2. Bounded gaps already have growing higher moments

For this section order gaps from the outermost affine map inward.
Put

\[
 \Phi_a(y)=2^{-a}(1+3y),\qquad
 F_m(a_1,\ldots,a_m)=
       \sum_{i=1}^m3^{i-1}2^{-(a_1+\cdots+a_i)}
                  \pmod{3^m}.
\]

Reversing the gap order recovers chronological trajectory gaps and
preserves both the total and the uniform fixed-total word law.

Fix an integer \(B\ge2\). Give words with every gap in \(\{1,\ldots,B\}\)
their original weights \(2^{-\sum a_i}\), without renormalizing.
Let \(\mu_m^{(B)}\) be their residue measure, and let
\(\rho_m^{(B)}\) be its density relative to uniform measure on
\(\mathbb Z/3^m\mathbb Z\).

On ternary Haar measure, \(\Phi_a\) contracts volume by \(1/3\).
Its weighted pushforward of a density \(f\) has density

\[
 (L_af)(y)=3\,2^{-a}
       {\bf1}_{\,2^ay\equiv1\pmod3}
       f((2^ay-1)/3).
\]

Consequently, for \(p>1\),

\[
       \int (L_af)^p=3^{p-1}2^{-pa}\int f^p.              \tag{6}
\]

All branch densities are nonnegative, so
\((\sum_a L_af)^p\ge\sum_a(L_af)^p\). Starting with \(f=1\),
iteration gives

\[
 \int(\rho_m^{(B)})^p\ge R_{p,B}^{\,m},\qquad
 R_{p,B}=3^{p-1}\sum_{a=1}^B2^{-pa}.                       \tag{7}
\]

The statement is equivalently a finite calculation on ternary
residue groups; the Haar notation only shortens the change of variables.

For every \(p>2\), one can choose finite \(B\) with \(R_{p,B}>1\).
Indeed, strict convexity of \(u^{p-1}\) at the two points \(1,3\)
gives \(2^p<1+3^{p-1}\), hence

\[
             \lim_{B\to\infty}R_{p,B}
                  =\frac{3^{p-1}}{2^p-1}>1.              \tag{8}
\]

At \(p=2\), this limit is exactly one. The argument is about higher
moments and supplies no decay or mixing theorem.

## 3. The cost of retaining the central total

Let \(m\ge1\), \(B\ge2\), \(r=n-m\), and \(D=Bm\), with
\(2(D+1)\le r\).
For a sum of \(r\) independent positive geometric gaps with weights
\(2^{-a}\), write

\[
 Q_r(v)=2^{-v}\binom{v-1}{r-1}\quad(v\ge r).
\]

**Central-total bound.** Uniformly for \(m\le u\le Bm\),

\[
 Q_r(2n-u)\ge b_{n,m}:=
 \frac1{4n+2}\exp\left(-\frac{B^2m^2+3Bm}{n-m}\right).     \tag{9}
\]

Here is an elementary proof with constants.
The central binomial coefficient is at least the average coefficient,
so

\[
 Q_r(2r)=\frac{\binom{2r}{r}}{2\,4^r}\ge\frac1{4r+2}.
\]

For \(0\le h<D\), the exact forward and backward ratios are

\[
 \frac{Q_r(2r+h+1)}{Q_r(2r+h)}
     =\frac{2r+h}{2r+2h+2},\qquad
 \frac{Q_r(2r-h-1)}{Q_r(2r-h)}
     =\frac{2(r-h)}{2r-h-1}.
\]

Each is at least \(1-(h+2)/r\); the cleared identities are checked
in Lean. The ratio-range hypothesis gives \(0\le(h+2)/r\le1/2\). Apply
\(\log(1-z)\ge-2z\) and sum at most \(D\) ratios:

\[
 Q_r(v)\ge\frac1{4r+2}
       \exp\left(-\frac{D^2+3D}{r}\right)
       \ge b_{n,m}
                 \quad(|v-2r|\le D).
\]

Finally \(2n-u-2r=2m-u\) has absolute value
at most \(Bm=D\), proving (9). No local central limit theorem or
irrationality estimate is required.

There are two useful regimes, with arithmetic margins checked in Lean.
If \(m\ge2\) and \(n\ge B^2m^2\), then
\[
 2(D+1)\le r,\qquad D^2+3D\le2r,\qquad
                    b_{n,m}>\frac1{9(4n+2)}.              \tag{10}
\]
Here the strict inequality uses \(e<3\), obtainable from its series.
Alternatively, \((4B+4)m\le n\) implies the ratio-range hypothesis
without making the exponential cost in (9) constant.

Let \(\nu_{n,2n}\) be the unnormalized Syracuse residue law with
length \(n\) and total \(2n\). Project it modulo \(3^m\) and call its
density \(g_{n,m}\). The residue modulo \(3^m\) only reads the first
\(m\) outermost gaps. A particular prefix of total \(u\) contributes
its weight \(2^{-u}\) times \(Q_r(2n-u)\) for the remaining total.
Restrict to bounded prefixes and apply (9):

\[
                    g_{n,m}\ge b_{n,m}\rho_m^{(B)}.
\]

Therefore

\[
                   \int g_{n,m}^{p}
                       \ge b_{n,m}^pR_{p,B}^{\,m}.         \tag{11}
\]

Taking \(m=\lfloor\sqrt n/B\rfloor\) already proves that every moment
above two grows at least as a positive exponential in \(\sqrt n\),
apart from a polynomial factor. A small fixed multiple of \(n\)
gives exponential growth in \(n\), as shown next.
The full residue density has
at least this moment, by convexity under coarse projection.
In contrast, its second moment is at most \(1+2n/3\), by the
same-total collision bound. This contrast holds for the central
unnormalized law itself.

## 4. A stronger target-set exponent would contradict those moments

A subset \(E\) of \(\mathbb Z/3^m\mathbb Z\) lifts to exactly
\(|E|3^{n-m}\) odd integers in \([1,2\cdot3^n)\). For this lift \(A_E\),

\[
 \delta_n(A_E)=|E|/3^m,\qquad
 P_n(A_E)=\int_E g_{n,m}.                                  \tag{12}
\]

This is the actual central-mark image law from (1), using the word
reversal already described. There is no approximation between
ordinary integers and a random surrogate in (12).

Suppose (3) holds, and put \(q=1/(1-\eta)>2\). Applying it to level
sets of \(g=g_{n,m}\) gives

\[
                 \lambda(g>v)\le\min(1,(K_n/v)^q).
\]

For any \(2<p<q\), the layer-cake formula then gives

\[
 \int g^p=p\int_0^\infty v^{p-1}\lambda(g>v)\,dv
                   \le\frac{q}{q-p}K_n^p.                 \tag{13}
\]

Choose \(B\) with \(R=R_{p,B}>1\), and combine (11) and (13):

\[
 K_n\ge
 \left(\frac{q-p}{q}\right)^{1/p}
 \frac1{4n+2}\exp\left(
      \frac{m\log R}{p}-\frac{B^2m^2+3Bm}{n-m}\right).     \tag{14}
\]

To see the exponential lower bound explicitly, set
\[
 \varepsilon=\min\left\{\frac1{4B+4},
                   \frac{\log R}{8pB^2}\right\}>0,\qquad
 m=\lfloor\varepsilon n\rfloor.
\]
For \(n\ge2/\varepsilon\), one has
\(\varepsilon n/2\le m\le\varepsilon n\) and \(m\ge2\).
The ratio-range hypothesis holds, and \(\varepsilon\le1/2\) gives
\[
 \frac{B^2m^2}{n-m}\le2B^2\varepsilon^2n
       \le\frac{\varepsilon\log R}{4p}n,\qquad
 \frac{3Bm}{n-m}\le6B\varepsilon.
\]
Thus the exponent in (14) is at least
\[
                  \frac{\varepsilon\log R}{4p}n-6B\varepsilon.
\]
This proves (4), for example with
\(c_\eta=\varepsilon\log R/(4p)\), absorbing the positive fixed
factors and \(4n+2\le6n\) into \(C_\eta\). In particular,
the fixed-total concentration cannot be removed by upgrading to a
higher-moment bound with a polynomial dependence on depth.

## 5. Why the exponent \(1/2\) is achievable

For completeness, the upper bound (2) requires only a finite rank
calculation. At a fixed total, the integer affine numerator identifies
the word. In one residue modulo \(3^n\), the numerators are distinct;
their ordered quotients are at least \(0,1,\ldots,M-1\). Thus a fibre
with \(M\) words has

\[
       M^2\le\sum_{\text{words in the fibre}}(1+2G(w)/3^n).
\]

Weighting by \(3^n4^{-t}\) and summing over totals and residues gives
\(1+2n/3\), since
\(\sum_w4^{-|w|}=3^{-n}\) and
\(\sum_w4^{-|w|}G(w)=n/3\).
The single term \(t=2n\) is bounded by this sum. Cauchy--Schwarz
over the target set yields (2). These finite ingredients and their
kernel roots are authenticated from the earlier energy and
power-saving records. The new lower argument does not use the
asymptotic corollaries of the power-saving note.

## 6. An explicit polynomial-factor failure

For \(\eta=3/5\), take \(p=9/4\), so \(q=5/2\) and \(q/(q-p)=10\).
Take \(B=3\). The exact integer comparisons

\[
 2\cdot100^4<119^4,\qquad131^4<3\cdot100^4
\]

give \(2^{1/4}<119/100\) and \(3^{1/4}>131/100\). Consequently

\[
 R_{9/4,3}>
 \frac{393}{100}
 \left(\frac{25}{119}+\frac{25^2}{119^2}+\frac{25^3}{119^3}\right)
 =\frac{6980073}{6740636}>\frac{33}{32}.                    \tag{15}
\]

The final rational comparison is also kernel checked. In the
square-root regime \(n\ge9m^2\), (10), (11), (13) and
\(10^4<3^9\) imply

\[
                    K_n>
       \frac{(33/32)^{4m/9}}{27(4n+2)}.                  \tag{16}
\]

Set \(m=4096\) and \(n=9m^2+m=150999040\). The kernel evaluates
the following integer comparison, with no native evaluation:

\[
 32^{16384}\,[27(4\cdot150999040+2)\cdot150999040]^9
                         <33^{16384}.                    \tag{17}
\]

It makes the right side of (16) greater than \(n\). Thus (3) with
\(K_n=n,\eta=3/5\) is impossible, establishing (5). Real root
extraction, the moment proof and the target-set existence argument
are written; checking (17) alone would not establish (5).

## 7. Verification and implications for the full goal

Run:

    cargo run --release --locked --bin verify-central-moment-barrier -- --threads 16

The checker audits all ten arithmetic roots without added or native
axioms, authenticates the earlier records, and checks bounded-gap
residue laws, higher moments with rational root intervals,
central-total marginals and actual canonical integer trajectories.
It independently checks (17) using Python integers. Finite data are
not used to extrapolate the asymptotic conclusion.

This establishes the sharp exponent for an estimate uniform over
arbitrary target sets. The particular sets of integers that avoid a
floor are still available to a stronger argument. The obstruction
sets here are ternary residue unions; no claim is made that they are
actual survivor sets or that they defeat a binary-specific estimate.
The result also does not refute the existing power-saving descent
theorem, whose transfer exponent is precisely \(1/2\).

The full Collatz goal remains open: no argument here forces a drop
on every individual positive orbit, and neither all nontrivial
positive cycles nor escape has been excluded.
