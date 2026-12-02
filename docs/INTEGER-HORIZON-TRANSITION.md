# The sharp continuation window for uniform integer starts

**Status, 2026-11-21: written analysis, with an explicit analytic premise.**
Collatz remains unresolved. The upper bounds here use Proposition 2.3 of
the project's [joint fine-scale mixing argument](NATURAL-DENSITY-ALMOST-BOUNDED.md#2-joint-fine-scale-mixing).
That proposition retains the valuation sum. It is a written extension
of Tao's Fourier and collision estimates, not a kernel theorem or a
statement quoted directly from Tao's Proposition 1.14. The finite
transfer below is unconditional. The lower bounds need only the
existing horizon inequality and the parity-residue bijection.

This strengthens [Proposition 8.4](PROFINITE-ERGODICITY.md): after
retaining the sum, the polynomial loss in its rare-event bound can be
removed. There is also an obstruction to a longer window, with a
Gaussian transition on a square-root scale. Neither result supplies
independent continuation after conditioning on an ascending history.

## 1. Statements and the precise analytic premise

Use the shortcut map
\[
 T(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd},\end{cases}
 \qquad \varepsilon(x)=x\bmod2.
\]
Let \(U_s\) be uniform on \(1\le x<2^s\), and put
\[
 J_s(x)=\sum_{i=0}^{s-1}\varepsilon(T^i x),\quad
 B_{s,L}(x)=(\varepsilon(T^s x),\ldots,\varepsilon(T^{s+L-1}x)),
 \quad D_s(L)=d_{\rm TV}(\mathcal L(B_{s,L}(U_s)),{\rm Unif}_L).
\]
Write \(b=\log_2 3\), \(\alpha=b/2\), and let \(\Phi\) be the
standard normal distribution function.

**Theorem 1 (linear window, including the earlier odd-step count).**
Under premise (J) below, for every \(0<c<\alpha\) and \(A>0\),
uniformly for integers \(0\le L\le cs\),
\[
 d_{\rm TV}\bigl(\mathcal L(J_s(U_s),B_{s,L}(U_s)),
        {\rm Binom}(s,1/2)\otimes{\rm Unif}_L\bigr)
                      \ll_{A,c}s^{-A}.                     \tag{1}
\]
Consequently \(J_{s+L}(U_s)\) is within the same error of
\({\rm Binom}(s+L,1/2)\). The assertion concerns the count in the
first block and the full second block. The entire first parity word
cannot be retained as independent information.

**Theorem 2 (transition and sharp criterion).** Under (J), if
\[
                 \frac{L_s-\alpha s}{\sqrt s}\longrightarrow z
                    \quad(-\infty\le z\le+\infty),
\]
then
\[
             D_s(L_s)\longrightarrow\Phi(z/\alpha),          \tag{2}
\]
with the usual endpoint values zero and one. In particular the
distance tends to one half when \(L_s=\lfloor\alpha s\rfloor\).
For any sequence of nonnegative integers \(L_s\),
\[
 D_s(L_s)\longrightarrow0
 \quad\Longleftrightarrow\quad
              \frac{\alpha s-L_s}{\sqrt s}\longrightarrow+\infty.
                                                               \tag{3}
\]
The necessity in (3), and the limit one for
\((L_s-\alpha s)/\sqrt s\to+\infty\), do not need (J).

The square-root margin in (3) differs from the diverging margin in
the canonical fixed-\(n\) criterion of Proposition 8.3. For uniform
integers, the number of odd steps in the first \(s\) positions has
binomial fluctuations. That random count controls the size of the
state at the horizon.

Here is the analytic premise in exactly the form used. For independent
gaps of probabilities \(2^{-a}\), let \(A_n=\sum_{i=1}^n a_i\),
and let \(\nu_{n,t}\) be the subprobability law
\[
 \nu_{n,t}(r)=\mathbf P(F_n(\boldsymbol a)=r\bmod3^n,\ A_n=t).
\]
For \(1\le m\le n\), denote its projection modulo \(3^m\) by
\(\nu_{n,t}^{[m]}\), and its uniform lift by
\[
 \bar\nu_{n,t}^{,m}(r)=3^{m-n}\nu_{n,t}^{[m]}(r\bmod3^m),
 \qquad e_{n,t}(m)=\tfrac12\sum_{r\bmod3^n}
                  |\nu_{n,t}(r)-\bar\nu_{n,t}^{,m}(r)|.
\]
The required statement is
\[
 \boxed{\text{For every }A>0,\quad
       \sup_{n\ge m,\ t\in\mathbb Z} e_{n,t}(m)\ll_A m^{-A}.}
                                                               \tag{J}
\]
Reversal preserves the total, so the cited proposition for \(X_n\)
has precisely this form for \(F_n\). The estimate is unnormalized:
there is no division by \(\mathbf P(A_n=t)\). The coarse measure is
\(\nu_{n,t}^{[m]}\), **not** the length-\(m\) law with total \(t\).
The distinction is essential.

## 2. An exact finite transfer retaining the last odd position

First sample uniformly among odd integers below \(2^s\). Let \(t<s\)
be the last odd position in their first \(s\) parities, and let \(n\)
count the earlier odd positions. For \(1\le n\le t<s\), put
\[
 d=s-t,\quad K=2^{d-1},\quad
 p_{n,t}=\mathbf P(A_n=t)=2^{-t}\binom{t-1}{n-1},\quad
 q_{s;n,t}=p_{n,t}/K.
\]
These \(q\)'s are the **exact** probabilities of the marks \((n,t)\).
The remaining mark is \((0,0)\), of probability \(2^{1-s}\).
Indeed there are \(\binom{t-1}{n-1}\) parity words with an initial
one, \(n-1\) ones in positions \(1,\ldots,t-1\), a one at \(t\),
and zeros afterward. In particular \(n\sim{\rm Binom}(s-1,1/2)\).

For a nonempty valuation word \(w\) of length \(n\) and total \(t\),
let \(N_w\) be its least positive odd representative and
\(Y_w=T^t(N_w)\). The existing arithmetic gives
\[
 N_w<2^{t+1},\quad
 Y_w=\operatorname{oddLift}_{3^n}(F_n(w)\bmod3^n),\quad
 T^t(N_w+2^{t+1}k)=Y_w+2\cdot3^n k.                         \tag{4}
\]
The representatives below \(2^s\) have exactly \(0\le k<K\).
To make \(t\) the last odd position, the next \(d-1\) parities of
the right side of (4) must all be zero. The requested block occupies
the following \(L\) positions. Thus use
\(H=d-1+L\) continuation bits after that known odd state.

For \(N=3^{n-m}\), \(M=2^H\), and \(r=N\bmod M\), set
\[
                        R(N,M)=\frac{r(M-r)}{MN}.
\]
The progression argument of Proposition 8.3 applies to any
subprobability measure. At each fixed \(k\), its full \(H\)-bit law
under \(\nu_{n,t}\) is within
\[
                     e_{n,t}(m)+p_{n,t}R(N,M)                \tag{5}
\]
of \(p_{n,t}{\rm Unif}_H\), in half the \(\ell^1\) distance.
Translation by \(2\cdot3^n k\) merely permutes odd binary classes.
The input and its smoothed measure have the same total mass; each
coarse fibre contributes its mass times the same rounding error.

Restrict both measures to the first \(d-1\) zeros, then forget those
zeros. Restriction contracts the \(\ell^1\) norm, even when the two
restricted masses differ. Multiply by \(1/K\) and sum over the
\(K\) translates. This factor is exact, because each word's original
probability is \(2^{-t}\), whereas an odd integer has probability
\(2^{1-s}=2^{-t}/K\). The resulting comparison measure is
\[
 \frac1K\sum_{k<K}\frac{p_{n,t}}K{\rm Unif}_L
                         =q_{s;n,t}{\rm Unif}_L.            \tag{6}
\]
Its mass equals the true mass of that mark. The contribution of this
mark to total variation is consequently at most (5), and is also at
most \(q_{s;n,t}\).

Let \(\mathcal G\) be any subset of the marks with \(n\ge1\), and
choose \(1\le m(n,t)\le n\) for each. We have the unconditional,
finite inequality
\[
\begin{split}
 &d_{\rm TV}\bigl(\mathcal L(n,t,B_{s,L}),
                  \mathcal L(n,t)\otimes{\rm Unif}_L\bigr)\\
 &\quad\le\mathbf P((n,t)\notin\mathcal G)
       +\sum_{(n,t)\in\mathcal G}
           \{e_{n,t}(m(n,t))+p_{n,t}R(3^{n-m(n,t)},2^{s-t-1+L})\}.
                                                               \tag{7}
\end{split}
The excluded mark \((0,0)\) can instead be charged its exact
contribution \(2^{1-s}(1-2^{-L})\). Each other summand can be
replaced by the minimum of (5) and \(q_{s;n,t}\).

Nothing in (4)--(7) assumes mixing or treats the remaining parities
as independent. Independence is the comparison law; its error is
the displayed finite quantity. In particular the argument does not
replace the fixed-total measure by the unconditioned Syracuse law.

## 3. The linear joint limit

Fix \(c<\alpha\). Choose \(\zeta,\epsilon>0\) so that
\(c<(1-\epsilon)(1/2-\zeta)b\). Keep marks with
\(n\ge(1/2-\zeta)s\) and \(s-t\le D\), where
\(D=\lceil D_0\log_2(s+1)\rceil\). The excluded probability is
\(O(e^{-\kappa s}+s^{-D_0})\), by the exact binomial law and the
trailing-zero count. Choose \(m=\max(1,\lfloor\epsilon n/2\rfloor)\).
For large \(s\), throughout \(L\le cs\),
\[
       H\le cs+D\le(1-\epsilon)nb,\qquad
       R\le\frac{2^H}{4\cdot3^{n-m}}\ll e^{-\kappa' s}.
\]
There are at most \(s^2\) marks and \(p_{n,t}\le1\). Premise
(J), with arbitrarily large exponent, absorbs their number in (7).
Choosing \(D_0\) large proves the analogue of (1) for odd starts,
jointly with \((n,t)\), hence with \(J_s=n+1\).

For all positive starts write \(x=2^a u\), \(u\) odd. Conditional
on \(a\), the odd part is uniform below \(2^{S}\), \(S=s-a\), and
\[
        J_s(x)=J_S(u),\qquad B_{s,L}(x)=B_{S,L}(u).
\]
Discard \(a>D_1\log_2(s+1)\), at cost \(O(s^{-D_1})\), and use
\(c<c'<\alpha\) on the other groups. Their joint laws are close to
their own exact count marginal times \({\rm Unif}_L\); averaging
preserves that conclusion. Including the source zero would give
exactly \({\rm Binom}(s,1/2)\) for \(J_s\), by the parity-residue
bijection. Removing it changes total variation by at most \(2^{-s}\).
This proves (1). Adding the count of the independent comparison
block proves its assertion about \(J_{s+L}\).

## 4. A uniform binomial sandwich

Let \(Z_s\sim{\rm Binom}(s,1/2)\). There is an explicit
\(r_s=o(\sqrt s)\), for example
\[
 r_s=s^{1/4}+b\bigl(\lceil\log_2(s+1)\rceil^2+2\bigr)+2,
\]
such that, under (J), for every \(A>0\), uniformly in integer \(L\ge0\),
\[
 \mathbf P(bZ_s\le L-r_s)-O_A(s^{-A})
       \le D_s(L)\le
 \mathbf P(bZ_s\le L+r_s)+O_A(s^{-A}).                     \tag{8}
\]
The lower bound is unconditional and in fact has exponentially small
error in \(r_s\).

*Upper bound for odd starts.* In (7), take
\[
 m=\lfloor s^{1/8}\rfloor,\quad
 D=\lceil\log_2(s+1)\rceil^2,\quad u=s^{1/4},\qquad
 \mathcal G=\{(n,t):s-t\le D,\ nb\ge L+u\}.
\]
For large \(s\), good marks automatically have \(n\ge m\).
Their rounding errors satisfy
\[
 R\le\tfrac14 2^{-u+D+bm}.
\]
The sum of the mixing errors is \(O_B(s^2m^{-B})\) for every
\(B>0\), and the sum of the rounding errors is at most
\(s^2 2^{-u+D+bm}/4\). Each is smaller than every fixed inverse
power of \(s\), as is the trailing-zero probability \(O(2^{-D})\).
Thus the marginal distance for odd starts is bounded by
\[
             \mathbf P(nb<L+s^{1/4})+O_A(s^{-A}),
                     \qquad n\sim{\rm Binom}(s-1,1/2).      \tag{9}
\]
This is uniform in \(L\); no linear-window restriction was imposed
on bad marks.

For positive starts discard initial valuations
\(a>\lceil\log_2(s+1)\rceil^2\), again with a superpolynomially
small loss. In the remaining groups apply (9) at \(S=s-a\).
Couple \(n\sim{\rm Binom}(S-1,1/2)\) to
\(Z_s=n+V\), \(V\sim{\rm Binom}(a+1,1/2)\), independently.
Then \(0\le V\le a+1\). It follows that the right side of (9)
is at most \(\mathbf P(bZ_s\le L+r_s)+O_A(s^{-A})\), uniformly
over these groups. Convexity gives the upper half of (8).

*Lower bound.* The already kernel-checked `iter_horizon` says
\[
                  T^s x<3^{J_s(x)}\qquad(0\le x<2^s).
                                                               \tag{10}
\]
For any integer \(0\le h\le s\), the event \(J_s\le h\) is
therefore sent into fewer than \(3^h\) states. Those states produce
at most \(3^h\) different \(L\)-bit words. Testing that image set
in total variation gives
\[
                  D_s(L)\ge\mathbf P(Z_s\le h)
                                  -2^{-s}-3^h2^{-L}.         \tag{11}
\]
Take \(h=\lfloor(L-r_s)/b\rfloor\) when it lies in \([0,s]\).
For a negative threshold the claimed lower bound is trivial, and for
a threshold above \(s\) use \(h=s\). In each nontrivial case the
last term is at most \(2^{-r_s}\). This proves the lower half of
(8), without (J).

The binomial central limit theorem, with mean \(s/2\) and standard
deviation \(\sqrt s/2\), now proves (2) from (8). For infinite
limits use binomial concentration. If the right-hand condition in
(3) fails, there is a subsequence with
\((L_s-\alpha s)/\sqrt s\ge-K\) for one finite \(K\). The lower
bound and the same central limit theorem give a positive lower
limit at least \(\Phi(-K/\alpha)\) on that subsequence. This proves
necessity as well as the asserted dependency separation.

## 5. Why the smoothing estimate cannot be normalized on ascent

There is a finite obstruction stronger than the warning about dividing
an error bound. Normalize the fixed-total law by its mass \(p_{n,t}\),
and compare it to its uniformly lifted coarse marginal. There are only
\(C=\binom{t-1}{n-1}\) words with this total, so its fine support has
at most \(C\) residues. The normalized smoothed law gives each fine
residue mass at most \(3^{m-n}\). Testing the true support gives
\[
       \frac{e_{n,t}(m)}{p_{n,t}}
                    \ge 1-\frac{\binom{t-1}{n-1}}{3^{n-m}}.
                                                               \tag{12}
\]
This lower bound is unconditional.

For a concrete uniform form, suppose \(3^n\ge2^t\), the regime in
which the affine multiplier of the word is at least one, and suppose
\(1\le m\le t/128\). Then
\[
                  \frac{e_{n,t}(m)}{p_{n,t}}
                                  \ge1-2^{-t/64}.            \tag{13}
\]
Indeed \(3^5<2^8\) implies \(n/t>5/8\). The binomial theorem,
using its single \(n\)-th term in \((5+3)^t\), gives
\[
 \binom{t-1}{n-1}\le\binom tn
       \le\frac{8^t}{5^n3^{t-n}}
       \le\left(\frac8{5^{5/8}3^{3/8}}\right)^t
       <2^{31t/32}.
\]
The last inequality is the exact integer comparison
\((5^5 3^3)^4>2^{65}\). Also
\(3^{n-m}\ge2^t/3^m\ge2^{t-2m}\ge2^{63t/64}\).
Their ratio is at most \(2^{-t/64}\), proving (13).

Thus conditional fine-scale smoothing in these cohorts tends to its
maximal possible error, even though the unnormalized estimate (J)
can be small. This does **not** prove that their binary continuation
law is biased: pushing forward can reduce total variation. It does
show that the present coarse-fibre smoothing proof cannot establish
conditional fairness there. Actual non-descending trajectories are
also more constrained than their endpoint multiplier; no identification
of a survivor set with a fixed-total model is being made.

## 6. Verification and the remaining Collatz gap

The [verifier](../src/bin/verify-integer-horizon-transition.rs) authenticates
the preceding records and reuses their kernel arithmetic. It does not
claim a new kernel proof of probability or of (J). Its independent
integer computations compare direct trajectories with fixed-total
word laws, check the exact marked masses and finite transfer (7), and
check the support lower bound (11). A separate dynamic recurrence
checks the word laws, and exact binomial/power comparisons certify
instances of (12)--(13) at large totals without enumerating their words.
All verification decisions use integers or
exact rational numbers. Decimal Gaussian comparisons are illustrations.

Run:

```sh
cargo run --release --locked --bin verify-integer-horizon-transition
```

Scope and counts are recorded in
[the verification manifest](../results/integer-horizon-transition/verification.json).
It covers 511 valuation words, 2,469 finite marked transfer bounds,
and 1,118,460 start/height cases, including every positive integer
below \(2^{20}\). These finite checks do not certify a limit.
The new written arguments have no independent review. The standard
binomial limit is a written analytic step; (J) remains the project's
unformalized extension of Tao's published arguments. No renewal
theorem, irrationality exponent, predecessor-density theorem, or
new external paper is needed for this deduction.

The new count law extends to a clock below \((1+\alpha)s\), about
\(1.79248s\). It does not reach the existing endpoint credit
certificate at a clock of about \(5s\), and does not exclude any
individual survivor. Nor may (J) be divided by the exponentially
small probability of a prescribed ascending total without paying
that loss. The theorem identifies exactly where the unconditioned
continuation law ceases to be close to fair; it supplies no law for
the rare surviving histories after that transition. Positive cycles
other than \(1,2\), and divergent positive orbits, remain unresolved.
