# Joint height transport through odd records

**Status, 2026-11-21: written coupling and probability bounds, with
separate kernel arithmetic and independent finite checks. Collatz
remains unresolved.** The finite transport inequality below applies
to any probability law on the indicated odd representatives. Its
asymptotic application uses the preceding fine-scale mixing and
density results: Tao for the independent-gap population; Tao and
written premise (J) for the central population.

The [stationary-record result](RECORD-STATIONARITY.md) forgets an
initial coarse ternary address but cannot restart the full canonical
endpoint law at the extended depth. This note retains real height
and the complete finite sequence of subsequent record blocks.
The resulting comparison has a random real scale. It does not
identify the continued law with a fresh canonical population.

## 1. Retain height in the progression coupling

Let \(\mu_n\) be a law on the positive odd integers below
\(S=2\cdot3^n\), and fix \(0\le m\le n\), \(H\ge1\). Put
\[
 Z_0=Y\bmod3^m,\quad N=3^{n-m},\quad M=2^H,\quad
 \kappa_n(m)=d_{\rm TV}(\mu_n,\text{uniform lift of its }m
 \text{-digit marginal}).
\]
In a coarse class \(a\), its uniform lift is
\[
 \widetilde Y=y_a+2\cdot3^m k,\qquad 0\le k<N,
 \qquad \frac{\widetilde Y}{S}=\frac{k+\theta_a}{N},
 \quad 0<\theta_a=\frac{y_a}{2\cdot3^m}<1.
\]
Here \(y_a\) is the least positive odd representative of that class.
The parities at shortcut times \(1,\ldots,H\) are a bijective
relabeling of \(k\bmod M\). The initial time-zero parity is already
odd. This uses the preceding finite parity bijection.

Write \(N=Mq+u\), \(0\le u<M\). The class \(r\bmod M\) contains
\(K_r=q+1\) values if \(r<u\), and \(K_r=q\) otherwise.
Given a nonempty class, write \(k=r+Mh\) and take
\[
                  U=\frac{h+V}{K_r},
 \qquad V\ \hbox{uniform on }[0,1).
\]
Since \(h\) is uniform on its \(K_r\) choices, \(U\) is uniform
on \([0,1)\), independently of \(r\) and \(a\).
At the endpoints of each quantile interval,
\[
             \left|\frac{k}{N}-U\right|\le\frac{M}{N}.
                                                               \tag{1}
\]
For example, when \(r<u\), clearing the positive denominators
reduces the two endpoint inequalities to
\[
\begin{split}
 (q+1)(r+Mh)&\le (Mq+u)h+M(q+1),\\
 (Mq+u)(h+1)&\le (q+1)(r+Mh)+M(q+1).
\end{split}
\]
For \(r\ge u\), replace \(q+1\) by \(q\) in those two places.
Only nonempty classes are used; \(N<M\) causes no exception.
These four natural-number inequalities are kernel proved.
Adding the fractional offset gives
\[
        |\widetilde Y/S-U|\le\varepsilon_0,
              \qquad \varepsilon_0=\frac{M+1}{N}.        \tag{2}
\]

Couple \(Y\) to \(\widetilde Y\) within each coarse class; the
mismatch probability is \(\kappa_n(m)\), and \(Z_0\) is preserved.
Next couple the actual class \(r\) to a uniform class modulo \(M\),
using randomness independent of \(U\) conditional on \(r\).
Its mismatch probability is exactly
\[
                   \Delta(N,M)=\frac{u(M-u)}{MN}.       \tag{3}
\]
The uniform class, relabeled by its parity word, is independent of
both \(U\) and \(Z_0\). Extend it by independent fair bits after
time \(H\). Thus \(U\), the current coarse marginal, and the entire
comparison future are mutually independent. Outside an event of
probability at most \(\kappa_n(m)+\Delta(N,M)\), the actual first
\(H\) future bits agree and \(|Y/S-U|\le\varepsilon_0\).

This construction does not retain the full original valuation word.
It also does not assert total-variation proximity of a discrete
real height to a continuous uniform variable; that distance is one.

## 2. Follow actual odd records and their affine scales

Let \(w_1,\ldots,w_r\) be independent first odd coefficient-descent
blocks with the law in the preceding note. Set
\[
 A=\sum_i a(w_i),\qquad K=\sum_i k(w_i),\qquad
 \Lambda=3^K2^{-A}<1,\qquad W=(w_1,\ldots,w_r).
\]
Let \(Y_r\) be the \(r\)th subsequent actual strict odd record of
the starting integer \(Y\). A request after arrival at one, or a
record that never occurs, receives a cemetery mark. Use the same
mark for its actual block tuple and derived quantities.
No statement about eventual entry is assumed.

On the coupling event, if \(Y>3^H\) and \(A\le H\), the earlier
all-pairs comparison makes the actual and model record blocks agree.
In particular their entire words, total clocks and odd counts agree.
The actual affine identity is
\[
               2^A Y_r=3^K Y+B,\qquad B\ge0.            \tag{4}
\]
Since \(Y_r\) is below every earlier odd state, every reversed
suffix multiplier is less than one. The affine correction is
the sum of these multipliers divided by three, so
\[
                 C=B/2^A\le K/3\le H/3.               \tag{5}
\]
This follows from the earlier record-correction argument and does
not discard the additive term.

Define the actual height after dividing out its accumulated
multiplier,
\[
               V_r=\frac{Y_r}{S\Lambda}.
\]
Equations (4)--(5) imply
\[
 0\le V_r-Y/S=\frac{B}{3^K S}
              \le \frac{H\,2^H}{6\cdot3^n}.
\]
Therefore the same coupling gives
\[
 |V_r-U|\le\varepsilon_n(m,H)
 :=\frac{2^H+1}{3^{n-m}}+\frac{H\,2^H}{6\cdot3^n},     \tag{6}
\]
except on an event of probability at most
\[
 D_n(m,H,r)=\kappa_n(m)+\Delta(3^{n-m},2^H)
       +\mu_n(Y\le3^H)+\mathbf P(A_1+\cdots+A_r>H).     \tag{7}
\]
This retains \(Z_0\) and \(W\), with the comparison \(U\) independent
of both. The actual full, potentially infinite wait is allowed;
only the model clock tail is charged.

There is also a direct statement about physical height. On the
same event, (2), (4) and (5) give the stronger bound
\[
 \left|\frac{Y_r}{S}-\Lambda(W)U\right|
       \le \frac{2^H+1}{3^{n-m}}+\frac{H}{6\cdot3^n}.   \tag{8}
\]
The comparison therefore retains the actual changing real scale:
its physical height is \(\Lambda(W)U\), not \(U\).
This can be used for bounded Lipschitz tests of height jointly with
arbitrary bounded tests of the discrete block and residue marks.

## 3. A finite, binned total-variation statement

For an integer \(J\ge1\), let \(B_J(v)=\lfloor Jv\rfloor\) on
\([0,1)\), with a separate overflow mark outside that interval
and a separate cemetery mark. If \(|v-U|\le\varepsilon\), the
bins agree unless \(U\) is within \(\varepsilon\) of one of
the \(J+1\) bin boundaries. The probability of that boundary
event is at most \(2(J+1)\varepsilon\).
Consequently
\[
\begin{split}
 &d_{\rm TV}\left(\mathcal L(Z_0,B_J(V_r),W_{\rm actual}),
       \mathcal L_{\mu_n}(Z_0)\otimes{\rm Unif}_J
                          \otimes\mathcal L(W)\right)\\
 &\hspace{35mm}\le D_n(m,H,r)+2(J+1)\varepsilon_n(m,H).  \tag{9}
\end{split}
\]
Here the actual tuple is marked on nonentry; a finite-clock
censored version satisfies the same inequality by the same coupling.

Append the endpoint residue, which is a deterministic function
\(\psi_m(Z_0,W)\) using inverses of powers of two modulo \(3^m\).
For \(r\ge m\), exact ternary forgetting makes this function
independent of \(Z_0\), and its law is \(\rho_R\bmod3^m\).
Taking a marginal of (9) proves
\[
\boxed{\begin{split}
 &d_{\rm TV}\left(\mathcal L(Z_0,B_J(V_r),Y_r\bmod3^m),
       \mathcal L_{\mu_n}(Z_0)\otimes{\rm Unif}_J
                               \otimes(\rho_R\bmod3^m)\right)\\
 &\hspace{35mm}\le D_n(m,H,r)+2(J+1)\varepsilon_n(m,H).
\end{split}}                                                   \tag{10}
\]
Overflow and cemetery marks have zero comparison mass. The initial
coarse marginal remains its current one; no limiting replacement
of that marginal is needed.

## 4. Exponentially many bins with all inverse-power errors

For either previous actual record population, take, for \(n\ge16\),
\[
 b=\lfloor n/16\rfloor,\qquad r=m=2b,\qquad H=15b,
                         \qquad J=2^{2b}.              \tag{11}
\]
The stationary-record note bounds the model clock error by
\((999/1000)^b\). The uniform normalized \(L^2\) bound gives
\(\mu_n(Y\le3^H)=O(3^{-n/32})\). Also
\[
\begin{split}
 J\,\frac{2^H+1}{3^{n-m}}
     &\le 2\left(\frac{2^{17/16}}{3^{7/8}}\right)^n,\\
 J\,\frac{H\,2^H}{6\cdot3^n}
     &\le \frac n6\left(\frac{2^{17/16}}3\right)^n.
\end{split}
\]
Both bases are less than one, as is the earlier progression-error
base. Together with the fine-scale bound for \(\kappa_n(m)\),
(9)--(10) are \(O_B(n^{-B})\) for every fixed \(B>0\).
This is a WRITTEN deduction using Tao and written premise (J)
for the central population, and Tao for the independent-gap
population. All probability limits and mixing inputs remain
outside the new Lean module.

The result is global total variation on an increasing discrete
partition. Conditioning on events of inverse-power probability
preserves all inverse-power rates by the preceding conditioning
inequality. Conditioning on an individual exponentially rare bin
or complete history is not covered by that assertion.

## 5. Why this does not give the missing restart

The product height in (10) is \(V_r=Y_r/(S\Lambda)\). At physical
height the joint comparison is instead
\[
       \bigl(\Lambda(W)U,\ \psi_m(W),\ W\bigr).
\]
The scale and the final ternary address are functions of the same
block tuple. In fact, exact independence of these two marks is
false for every finite \(r\ge1\). The event
\[
                         \Lambda=(3/4)^r
\]
forces \(K=r\), \(A=2r\), by unique factorization into powers
of two and three. Each block has at least one odd step and,
when it has exactly one, at least two shortcut steps.
Thus every block on that event is \((2)\). Its probability is
\(4^{-r}\), and the final residue modulo three is one.
In contrast, a last block \((3)\), of probability \(1/8\), gives
residue two, so \(\rho_R(2\bmod3)\ge1/8\).
Writing \(Z_r\) for the model final residue, it follows that
\[
 d_{\rm TV}\bigl(\mathcal L(\Lambda,Z_r\bmod3),
         \mathcal L(\Lambda)\otimes(\rho_R\bmod3)\bigr)
                          \ge \frac{4^{-r}}8.           \tag{12}
\]
Use the event \(\{\Lambda=(3/4)^r,\ Z_r=2\bmod3\}\) to see
this lower bound directly. Its exponentially small size does not
rule out useful approximate independence.

Restricting the new physical height must therefore retain the joint
scale/residue model, unless an additional approximation is proved.
Moreover, the controlled coarse depth and
one shared future parity window are finite fractions of the
original depth. This result does not produce another arbitrary
fresh window or a fresh full canonical endpoint distribution.
The previous small-support obstruction to that replacement remains.

An apparently tempting geometric shortcut also needs care. The
real Jacobian of a block map is \(3^K/2^A\), its ternary Haar
Jacobian is \(3^{-K}\), and their product is its probability:
\[
                    \frac{3^K}{2^A}3^{-K}=2^{-A}.      \tag{13}
\]
This equality alone proves neither a joint density nor disjoint
images. On the natural rectangle \(D=[0,1)\times\mathbb Z_3\),
the two valid first-descent blocks \(w=(2)\) and \(w=(1,4)\) give
\[
 \Phi_{(2)}(x)=\frac{3x+1}{4},\qquad
 \Phi_{(1,4)}(x)=\frac{9x+5}{32}.
\]
Their images of \(D\) intersect in
\[
             [1/4,7/16)\times(1+9\mathbb Z_3),
\]
of product Lebesgue--Haar volume \(1/48\).
This refutes disjointness for these images of this rectangle.
It does not decide disjointness on an unknown stationary support
or decide absolute continuity of the stationary joint law.

For context, Steiner and Thuswaldner's
[Rational self-affine tiles](https://www.math.tugraz.at/~tichy/publications/padic.pdf)
studies rational expanding maps and finite digit systems in products
of real and non-Archimedean spaces. The present first-record family
has countably many varying affine maps; the hypotheses of a tile
theorem have not been verified here. That paper supplies context,
not a new theorem used in (1)--(13).

## 6. Verification and its limits

[RecordHeightTransport.lean](../lean/RecordHeightTransport.lean)
checks the two quantile cases, fractional offset arithmetic, the
normalized affine identity, numerator and height error bounds,
the product Jacobian identity, and the explicit overlap arithmetic.
It uses kernel proofs, no native finite certificate. The coupling,
probability measures, stationarity, bin-boundary estimate and
infinite asymptotics remain written.

The independent Python verifier exhausts finite quantile cases,
checks exact progression/bin joint laws, replays large integer
record paths, and checks finite central-population versions of
(10). For the latter it reuses the authenticated stationary
kernel modulo 27 with block clock cutoff 48, adding its explicit
\(m\)-block truncation error. It records finite nonentry as censored.
Upper bounds above one are reported as uninformative.
It also enumerates first-record block sequences through total
clock 16, checking the unique scale witness for \(1\le r\le8\)
in (12). The probability lower bound is a written deduction.
The separate actual and model calculations use exact integers
and rational arithmetic.

Run cargo run --release --locked --bin verify-record-height-transport -- --threads 16.
The [verification record](../results/record-height-transport/verification.json)
separates kernel roots, finite checks, dependencies and written
claims. Neither these checks nor the transport inequality rules
out an individual exceptional infinite wait, all nontrivial cycles,
or divergence of every remaining positive integer.
