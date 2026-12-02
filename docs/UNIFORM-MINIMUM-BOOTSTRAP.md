# A uniform power tail from finite-range descent and passage stability

**Status, 2026-11-21: written analytic deduction, with supporting
kernel arithmetic. Collatz remains unresolved.** The main conclusion
uses the project's **written, unformalized** natural-density passage
estimate. Neither that estimate nor the real-variable assembly is
proved by the new Lean file or the exact finite checks.

The [record-minimum argument](RECORD-MINIMUM-DESCENT.md) gives

\[
 E(X,H):=\#\{1\le n\le X:\operatorname{Col}_{\min}(n)>H\}
       \ll_r X(1+\log X)^2H^{-r},                         \tag{1}
\]

where \(r=2\zeta^2/\log 2\) and
\(0<\zeta<\log_3 2-1/2\). Its time bound is useful for growing
thresholds, but (1) alone becomes trivial as \(X\) grows with \(H\)
fixed.

Combining (1) with Proposition 4.1 of the
[written natural-density note](NATURAL-DENSITY-ALMOST-BOUNDED.md)
gives, for some \(c>0\),

\[
 \boxed{E(X,H)\le K_r XH^{-\rho},\qquad
        \rho=\frac{rc}{2+c}>0,\quad H\ge1,\quad X\ge0.}    \tag{2}
\]

The constant is independent of both \(X\) and \(H\). The exponent
uses the unspecified stability rate \(c\) of that note. We do not
assign it a numerical value. This is a strengthened **written**
minimum-tail conclusion, not density one of convergence to one.
No novelty claim is made: a related external uniform power bound
was found during this investigation, as detailed in Section 5.

## 1. The exact analytic inputs

Let \(S\) be the Syracuse map on odd positive integers and let
\(U_y\) be uniform on the odd integers in \([y,2y)\), for real
\(y\ge2\). Define

\[
 q_H(y)=\mathbf P\{\min_{j\ge0}S^j(U_y)>H\}.
\]

All ordinary, shortcut and Syracuse minima agree after stripping
the initial power of two. Counting the odd starts by (1), and
using \(\#([y,2y)\cap(2\mathbb N+1))\gg y\), gives

\[
 q_H(y)\le A_r(1+\log y)^2H^{-r}.                        \tag{3}
\]

Here and below the event concerns the **entire** orbit; a finite
descent estimate bounds it from above because never reaching a
threshold implies not reaching it within the finite time allowance.

Put \(\alpha=1.001\). Proposition 4.1 supplies constants \(B,c>0\)
and \(Y_0\), independent of \(H\), such that

\[
 |q_H(Z)-q_H(Y)|\le B(\log Y)^{-c}
 \quad
 (Y\ge\max(Y_0,H^\alpha),\quad Y\le Z\le Y^\alpha).        \tag{4}
\]

To obtain (4), use first passage below \(x=Y^{1/\alpha}\).
Both \(Y\) and \(Z\) are in \([x^\alpha,x^{\alpha^2}]\).
For a finite passage, the failure event is determined by its
landing point: every earlier state exceeds \(x\ge H\).
The comparison of the two landing laws applies to the subset
whose subsequent Syracuse minimum exceeds \(H\). Infinite
passages have the separately bounded probability \(O(x^{-c})\),
which can be absorbed into the logarithmic error, decreasing
\(c\) if necessary. This also explains uniformity in \(H\):
the total-variation estimate is uniform over all target subsets.

The full proof of (4) is **not** reproduced or kernel checked
here. It retains that note's written mixing and renewal arguments
and their external inputs: Tao's published estimates, a lattice
local-limit theorem, discrepancy estimates and a finite
irrationality exponent for \(\log_2 3\).

## 2. Sum the errors from an arbitrary base scale

Fix \(Y\ge\max(Y_0,H^\alpha)\) and any \(Z\ge Y\).
Choose \(J\ge0\) so that
\(Y^{\alpha^J}\le Z<Y^{\alpha^{J+1}}\).
Apply (4) along the full steps and then the final partial step:

\[
 |q_H(Z)-q_H(Y)|
 \le B\sum_{j=0}^{J}(\alpha^j\log Y)^{-c}
 \le \frac{B}{1-\alpha^{-c}}(\log Y)^{-c}.               \tag{5}
\]

The number of steps can be arbitrarily large. The total error
is controlled by the base scale, because \(\alpha^{-c}<1\).
There is no multiplication of an error factor at successive steps.

For a general finite-range bound
\(A(1+\log y)^kH^{-r}\), \(k>0\), choose

\[
 v=H^{r/(k+c)},\qquad Y=e^v,\qquad
 \rho=\frac{rc}{k+c}.
\]

For sufficiently large \(H\), \(Y\ge\max(Y_0,H^\alpha)\).
If \(2\le y\le Y\), the finite-range estimate is at most
\(2^k A v^kH^{-r}\). If \(y>Y\), (5) adds at most
\(B(1-\alpha^{-c})^{-1}v^{-c}\) to the same bound. The two
powers are exactly balanced:

\[
 v^kH^{-r}=H^{-\rho},\qquad v^{-c}=H^{-\rho}.             \tag{6}
\]

Hence \(q_H(y)\ll H^{-\rho}\) uniformly in every \(y\ge2\).
The remaining bounded values of \(H\) are covered by enlarging
the constant, since probabilities are at most one. Taking \(k=2\)
gives the exponent in (2).

This balance is optimal for these two error terms alone. If one
chooses \(v=H^b\), an exponent \(d\) must satisfy
\(d\le r-kb\) and \(d\le cb\). Multiplying the first by \(c\),
the second by \(k\), and adding gives
\((k+c)d\le rc\). This is a limitation of the interpolation,
not an obstruction to a stronger Collatz estimate.

## 3. Return to ordinary counts and moments

Cover the odd starts through \(X\) by dyadic intervals, including
the final interval containing \(X\). For \(X\ge2\), the number
of odd integers in those intervals is at most \(X\); the omitted
odd start \(1\) never contributes when \(H\ge1\).
The uniform bound for \(q_H\) therefore gives
\[
 E_{\rm odd}(X,H)\le K H^{-\rho}X.
\]
Decompose every positive integer as \(2^a u\), with \(u\) odd.
Its minimum equals the Syracuse minimum of \(u\), so
\[
 E(X,H)=\sum_{a\ge0}E_{\rm odd}(\lfloor X/2^a\rfloor,H)
       \le 2K H^{-\rho}X.
\]
The cases \(X=0,1\) are immediate. Renaming \(2K\) proves (2).

The limiting minimum law from the natural-density note obeys
\[
 \sum_{m>H}p_m\le K H^{-\rho}.
\]
There is also a uniform moment bound for every \(0<\eta<\rho\):
\[
 \frac1X\sum_{1\le n\le X}\operatorname{Col}_{\min}(n)^\eta
 \le 1+\frac{K2^\eta}{1-2^{\eta-\rho}}\quad(X\ge1).
\]
Indeed, for any positive integer \(M\),
\(M^\eta\le1+\sum_{j\ge0}2^{\eta(j+1)}1_{M>2^j}\).
Apply (2) term by term and sum the geometric series. Every
individual minimum exists because the orbit is a nonempty subset
of the positive integers, whether or not it ever reaches one.

## 4. The remaining pointwise gap

Let \(m>1\) be a hypothetical least nonconvergent positive integer.
Every nonconvergent orbit stays at least \(m\). The independently
verified external [positive predecessor-density theorem](PREDECESSOR-DENSITY-REVIEW.md)
would give the nonconvergent set some lower density \(\delta>0\).
Equation (2) would then impose only
\[
                    \delta\le K(m-1)^{-\rho}.            \tag{7}
\]
The predecessor theorem does not give a target-independent lower
bound for \(\delta\), and this argument does not determine \(K\).
There is no contradiction in (7).

Even a distribution supported on \(1\) and one unknown integer
\(M>1\), with positive mass at each, has a power tail with a
suitable constant and has every finite moment. Thus neither (2)
nor the moment bound selects \(p_1=1\). This example concerns the
logical strength of the bounds, not an actual Collatz orbit.

## 5. Primary-source comparison and a conditional numerical rate

The search found Hiroyuki Nashida's September 27, 2026 revision
of [A power-saving bound, uniform in the endpoint, for Collatz
orbits that stay above a fixed barrier](https://doi.org/10.5281/zenodo.22986670).
Its [source repository](https://github.com/harappa/collatz-fixed-barrier-power-saving)
was read at commit
976fffb160744c56f1f26912f7bd23d195fe02d2.
It states an unconditional uniform count with exponent
\(c_B/(160\log 2)\), approximately \(3.5\cdot10^{-6}\), and an
ineffective constant. The author reports a Lean kernel check of
the complete closure; **that external build was not replayed here**.
The README says the work has not been reviewed by human experts.
The pinned source identities read in this review are recorded
separately from the local proof checks.

Two relevant displayed ingredients are:

- A one-step recursion for logarithmically weighted odd windows
  \([y,y^\alpha]\), with error \(C(\log y)^{-1/40}\), in
  [Explicit.lean](https://github.com/harappa/collatz-fixed-barrier-power-saving/blob/976fffb160744c56f1f26912f7bd23d195fe02d2/CollatzND/Core/Explicit.lean).
- Conversion from that window probability to the natural-density
  odd count, with errors bounded by
  \(C[v^{-1}+v^{-1/40}]\) above a starting scale \(e^v\), in
  [Power.lean](https://github.com/harappa/collatz-fixed-barrier-power-saving/blob/976fffb160744c56f1f26912f7bd23d195fe02d2/CollatzND/Core/Power.lean)
  and [Uniform.lean](https://github.com/harappa/collatz-fixed-barrier-power-saving/blob/976fffb160744c56f1f26912f7bd23d195fe02d2/CollatzND/Core/Uniform.lean).

Those windows differ from the uniform dyadic windows in Sections
1–2; the numerical rate must not be substituted silently into (4).
**If these external ingredients are adopted**, (1) bounds every
base window by \(O(v^2H^{-r})\), using the source's dyadic window
conversion. Iterating the window recursion adds \(O(v^{-1/40})\).
The natural-density conversion adds the same order of error,
since \(v^{-1}\le v^{-1/40}\) for \(v\ge1\).
Small endpoints are already covered by (1).
Balancing with \(v=H^{40r/81}\) therefore gives the conditional rate
\[
                   \rho=\frac r{81}.                   \tag{8}
\]
For \(\zeta=1/10\), this is \(1/(4050\log 2)\).
This conditional calculation uses the external recursion and
conversion, not the external fixed-barrier theorem or its constant.
It is not a locally replayed theorem or an independent audit of
the external formalization.

## 6. Verification boundary

[UniformMinimumBootstrap.lean](../lean/UniformMinimumBootstrap.lean)
checks eleven finite rational statements: the geometric identity
and bound, scaling a sum, telescoping a recurrence, its geometric
error bound, combining that with a base estimate, the exponent
balance and positivity, its optimality for these two error terms,
combining error bounds, and the coefficient \(1/81\).
It uses core Lean and no native evaluation. These statements
retain their explicit hypotheses; they do not assert (4).

The [verification script](../src/bin/verify-uniform-minimum-bootstrap.rs)
rebuilds the new module, reports every root's axioms, authenticates
the input records, and checks rational recurrence and rate examples
including equality cases. It does not test an infinite passage law.
The real-power identities in (6), the analytic assembly and the
Collatz applications remain written. No new Collatz trajectory
enumeration is used as evidence for this asymptotic claim.

Reproduce with:

    cargo run --release --locked --bin verify-uniform-minimum-bootstrap -- --threads 16

[Verification record](../results/uniform-minimum-bootstrap/verification.json).
