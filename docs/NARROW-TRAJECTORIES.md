# How long can a trajectory stay in a narrow range?

**Written result, 12 December 2026.** There are absolute constants
\(\epsilon>0,\delta>0,m_0\) with the following property. Let
\(x_0,\ldots,x_{n-1}\) be **distinct consecutive odd iterates** of the
positive \(3x+1\) map, all at least \(m\ge m_0\). Then
\[
 n\ge m^{1/4-\epsilon}
 \quad\Longrightarrow\quad
 \#\{i:x_i>(667/250)m\}\ge\delta n.                         \tag{1}
\]
Here \(m\) can be any common lower bound. In particular a segment
confined to \([m,2.668m]\) has length \(o(m^{1/4})\). Section 7
also gives an absolute positive lower bound on the fraction of
**any nontrivial positive integer cycle** above \(2.668\) times
its least odd state, with the fraction taken over its odd states.
The constants are not evaluated. The results permit rapid growth,
repeated excursions above the band and cycles of larger span.

The construction starts from the signed differences in
[Baton Relay, paper 259, §2](https://rstation.ai/problems/collatz/papers/259)
and [the cycle argument](FULL-MASK-EXCLUSION.md). A segment has no
rational rotation supplied by a period. Instead we track two ranges of
scales in the actual irrational rotation. When a long gap separates
them, a smaller power of three can still distinguish almost all the
points. Section 6 proves that fact by counting near-integer values of a
curved function. The segment result (1) uses no finite convergence input.

## 1. A sequence of putative counterexamples

If (1) fails for every choice of constants, take
\(\epsilon=\delta=1/j\), \(m_0=j\) with \(j\to\infty\).
Partition the path into blocks of length
\(\lfloor m^{1/4-1/j}\rfloor\), dropping the final incomplete block.
At least half the indices remain, so some block has a fraction at most
\(2/j\) above the band. Remove any initial string above the band.
Relabel the block, writing \(N\) for its new length. Thus
\[
 m=N^{4+o(1)},\quad x_i\ge m,\quad
 x_0\le(667/250)m,\quad
 \#\{i:x_i>(667/250)m\}=o(N).                              \tag{2}
\]
Call the indices above the band exceptional. All logarithmic entropy
estimates are in bits. Use
\(\gamma=\log_2 3,\ \beta=52/125,\ \eta=21/80\). The inequalities
\[
 \log_2(667/500)<\beta,\qquad \beta/\gamma<\eta
\]
follow by raising to integer powers.

Write \(2^{h_i}x_{i+1}=3x_i+1\). Fold each state by setting
\[
 a_i=\lfloor\log_2(x_i/m)\rfloor,\quad
 Y_i=2^{1-a_i}x_i,\quad v_i=\log_2(Y_i/(2m))\in[0,1).
\]
Let \(e_i=\log_2(1+1/(3x_i))\). Then
\[
 \begin{split}
 v_{i+1}&=v_i+\gamma+e_i-b_i,\qquad b_i=h_i+a_{i+1}-a_i\in\{1,2\},\\
 2^{b_i}Y_{i+1}&=3Y_i+2^{1-a_i},\qquad a_{i+1}\le a_i+1 .
 \end{split}                                              \tag{3}
\]
The clock \(b_i\) is the integer part of \(v_i+\gamma+e_i\).
At ordinary indices \(Y_i\) is an integer, and \(a_i\) is either 0
or 1. A one requires \(v_i\le\beta\). These integer \(Y_i\) are distinct
because their odd parts are distinct. At exceptional indices both the
folded value and the forcing can be dyadic rationals. Such numbers have
well-defined residues modulo every power of 3.

Set \(u_i=\{v_0+i\gamma\}\), \(f(u)=2^u\). The circular distance from
\(v_i\) to \(u_i\) is at most \(\sum_{j<i} e_j=O(N/m)\). Off the
corresponding neighbourhood of the cut at 0,
\[
 Y_i=2m f(u_i)+O(N).                                      \tag{4}
\]

## 2. How many scales does the rotation occupy?

Choose consecutive convergent denominators \(q,Q\) of \(\gamma\)
so that \(q\le N/(\log N)^4<Q\), and let \(p/q\) be the convergent.
We use \(1/(Q+q)<|q\gamma-p|<1/Q\), and the analogous inequalities
for the preceding denominator \(q_-\). They follow by writing the
continued-fraction tail after \(p/q\) as the next partial quotient
plus a number in \((0,1)\) and using the determinant of consecutive
convergents.

The [explicit logarithm estimate](EXPLICIT-LOG-GAP.md) gives
\(Q\le q^{4.2+o(1)}\). Here both signs are needed. For positive
\(\lambda=p\ln 2-q\ln 3\) use that note directly with its \(N=p,k=q\).
The cone hypotheses hold for sufficiently large convergents. For
negative \(\lambda\), the same choice of even index in §§5–7 gives
\(A_j\lambda=T_j+E_j\), with \(Q_jT_j\) integral,
\(A_j>0\) and \(0<Q_jE_j<1/2\). Thus \(Q_j T_j\le-1\) and
\(|\lambda|>1/(2Q_jA_j)\). This extra factor of two has no effect on
the stated exponent.

Pass to a subsequence with
\[
 q=N^{A+o(1)},\qquad Q=N^{B+o(1)},\qquad
 A\le1\le B\le4.2A .
\]
Set \(C=A+B-1\) and
\[
 \mathcal D=[0,A]\ \cup\ [C,B].
\]
This union has length one, including when one interval degenerates.
For a bounded real random variable \(Z\), define
\(H_l(Z)=H(\lfloor 2^l Z\rfloor)\). For a uniform time \(I\) and
\(l=(s+o(1))\log_2 N\), \(s\ge0\), we have
\[
 H_l(f(u_I))=\big|[0,s]\cap\mathcal D\big|\log_2 N+o(\log N). \tag{5}
\]
This also holds for a uniform time after deleting \(o(N)\) indices.

To see (5), group the times by their residue modulo \(q\). Each group
is within \(N/(qQ)=N^{-C+o(1)}\) of its grid point
\(\{v_0+i p/q\}\). The grid has spacing \(1/q\). Each group has
\(N^{1-A+o(1)}\) points in an arithmetic progression on the circle
of spacing \(N^{-B+o(1)}\), split at zero if needed. At resolution
\(N^{-s+o(1)}\) the maximum number of times per interval is at most
\[
 N^{o(1)}(1+N^{A-s})
 \min\{N^{1-A},\,1+N^{B-s}\}.
\]
Indeed the extra allowance for the cluster width in counting grid
points is \(O(1+N/Q)=N^{o(1)}\). The number of occupied intervals is
at most \(N^{o(1)}\min\{N^s,N^A(1+N^{s-C}),N\}\).
Taking logarithms of the latter bound and of the reciprocal of the
largest atom gives (5). The map \(f\) and its inverse on this interval
are Lipschitz, which changes the entropy by at most a constant.

## 3. Encoding a sum of endpoints

Let \(T_0\) translate the **time index** by one. We use either a
single endpoint or a sum of the form
\[
 V=Y_{J_0}+\sum_{r\ge1} (P_r(T_0)Y)(J_r).                   \tag{6}
\]
There are at most two additional terms. Each is a first difference
\(T_0^{aU}-T_0^{bU}\) or a product of two first differences. For each
factor sample an ordered distinct pair \(a,b\) uniformly without
replacement from \(0,\ldots,D-1\), \(D=1024\), independently between
factors and terms. The integer steps \(U\) below are positive and
at most \(N/(\log N)^3\). Their circular displacements are
\(\|U\gamma\|=N^{-d+o(1)}\) with \(d\ge1/4.2\). The tuple of sampled
shifts is \(R\). In the single-endpoint case it is empty.

Use a history of \(L=O(\log N)\) previous steps. Partition the phase
circle by the cuts at \(0\) and the translates by \(s\gamma\) of
\(0,2-\gamma,\beta\) for \(1\le s\le L\). There are \(O(L)\) intervals.
Discard starting times in the first \(L\) positions, those too close
to the end for the translations, and those with \(u_i\) within
\(N^{-1/8}\) of any cut. By the grid estimate in §2 this costs
\(o(N)\) times. All translated endpoints then lie inside the same
phase interval. By (3) the past clocks are common throughout one
interval, even for the translated times. Also, an ordinary past bit
\(a_{i-s}=1\) is possible only at the eligible times
\(\{u_i-s\gamma\}\le\beta\) specified by the interval. The discarded
margin dominates both the translation errors and the errors in (4).
Each interval has \((\beta+o(1))L\) eligible times, uniformly when
\(L\to\infty\). For example, approximate \(\gamma\) by a fixed
convergent of denominator \(r\), obtaining discrepancy \(O(1/r)\)
in any block of \(r\) steps, then let \(L\) and then \(r\) grow.

Discard also any possible starting index whose endpoint or any of its
finitely many possible translates is exceptional. This costs \(o(N)\)
by (2), since \(D\) is fixed. We now have sets \(I_c\) of retained
times in each interval \(c\). Let \(I_c^+\) consist of all original
times in that phase interval. We may further discard entire intervals
of total size \(o(N)\) to ensure
\[
 |I_c^+|/|I_c|=1+o(1)
\]
uniformly on the remaining ones. This follows by excluding intervals
whose lost fraction exceeds the square root of the overall lost
fraction. Draw the interval label \(Z\) proportionally to \(|I_c|\),
then the \(J_r\) independently and uniformly in \(I_c\). The draws
of \(R\) are independent of these choices.

### 3.1 Exceptional indices cost \(o(\log N)\) bits

Replace \(a_i\) by zero at exceptional positions to obtain a bit
\(d_i\). The forcing in (3) equals \(2-d_i\) plus a correction on the
exceptional positions. For each translated summand supply the locations
and actual heights \(a_i\) of those positions among its \(L\) past steps.
Every individual past time has exceptional probability \(o(1)\), since
each \(J_r\) is marginally uniform over \(N-o(N)\) indices and the
shifts are independent. By subadditivity the flags cost \(o(L)\)
bits, and the expected number of exceptions is \(o(L)\).

For a run of length \(r\) following an ordinary index, start with
the known upper level 1 in place of that preceding level. Encode each
exceptional height \(c\) after \(a\) by the nonnegative integer \(a+1-c\).
The sum telescopes to at most \(r+1\), so unary coding uses at most
\(2r+1\) bits. An initial run may start high and have many large drops.
We use the following backwards code, which covers all runs. For a
uniformly sampled time in the block, the mean halving count \(h_i\)
is \(O(1)\), since
\(\sum h_i=\sum b_i+a_0-a_{N-1}\le 2N+1\).
The same bound holds at every translated history position by the
marginal sampling law. At each exceptional position transmit \(h_i\)
and a bit giving \(a_{i+1}\) if that next position is ordinary.
The endpoint itself is ordinary. The clocks are known, so backwards
use of \(a_i=h_i+a_{i+1}-b_i\) reconstructs all missing heights.
If the flag has probability \(p=o(1)\), the conditional mean of \(h_i\)
is \(O(1/p)\). A positive integer of mean \(M\) has entropy at most
\(\log_2(e M)\), by comparison with the geometric law of that mean.
The extra cost \(O(p\log(2/p))\) per position is \(o(1)\).
This backwards code works for all runs, including the initial one.

### 3.2 Combined bits

For each eligible time \(s\) use the same signed sum (6) on the past
bits \(d_{i-s}\), giving one integer \(W_s\). At an ineligible time the
combined bit is zero. With the exceptional information these integers
determine \(V\bmod 3^L\) from (3). Each step contributes the common
forcing combination, and the unknown initial value acquires the
factor \(3^L\). The denominators are powers of two.

With \(Z\) fixed, drop conditioning on \(R\) for the following upper
bounds on a single \(H(W_s\mid Z)\). A single bit costs at most 1.
One first difference is symmetric on \(\{-1,0,1\}\) with probabilities
\(p,1-2p,p\), \(p\le D/(4(D-1))<0.251\). This follows by counting
the unlike ordered pairs of bits at each starting time. Terms at
separate \(J_r\) are independent. For the initial bit plus one such
difference, the outer two values have combined probability \(p\).
Comparison with the binomial law on three fair bits, shifted down
one, gives entropy at most \(3-(1-p)\log_2 3<1.82\).
For two independent first differences, with probabilities \(p,q\)
for each sign, the outermost pair has mass \(pq\), and the next pair
has mass \(p+q-3pq\). Comparing with the shifted five-bit binomial
law gives the bound
\[
 4-\log_2 5+p+q+(\log_2 5-2)pq<2.21 .
\]
These comparisons use nonnegativity of relative entropy.

For a first difference and a second difference the variance is at most
\[
 \frac14\left(1+\frac{|I_c^+|}{|I_c|}(v+v^2)\right),\qquad
 v=\frac{2D}{D-1}.
\]
Indeed, on \(I_c^+\) center the bits by subtracting \(1/2\), extend
by zero and apply Parseval as in
[the cycle proof, §4.3](FULL-MASK-EXCLUSION.md#43-pricing-the-same-integer-by-the-combined-bits).
The expected squared modulus of a difference on the unit circle is
at most \(v\), also with argument raised to \(U\). The two factors
of a second difference are independent. Thus for large \(N\) the
variance is below \(1.76\), giving entropy below \(2.5\) by the same
unit-jitter Gaussian bound.

In all four cases, if \(h\) is the indicated column bound,
\[
 H(V\bmod 3^L\mid Z,R)\le h(\beta+o(1))L+o(\log N).          \tag{7}
\]

## 4. Information on different scales adds

For now take \(L=\lceil\log_3(64m)\rceil\).
The sum of absolute coefficients in (6) is at most seven, and all
endpoints are integers below \(4m\). Thus \(V\bmod 3^L\) determines
\(V\). In units of \(\log_2 N\), (7) gives the upper bound
\[
 H(V\mid Z,R)/\log_2 N\le4\eta h+o(1).                       \tag{8}
\]

For each term in (6), let \(d_r\) be the sum of the displacement
exponents of its factors, with \(d_0=0\). Off the discarded cuts
each translation acts on the model \(f(u_i)\) by multiplication by
\(2^{a\theta}\) where \(\theta\) is the signed distance of \(U\gamma\)
from the nearest integer. The corresponding difference multiplies
by a factor with absolute value \(N^{-d+o(1)}\), since \(a\ne b\).
By (4) the normalized sum \(V/(2m)\) is within \(N^{-3+o(1)}\) of
\[
 W=\sum_r A_r(R) f(u_{J_r}),\qquad |A_r(R)|=N^{-d_r+o(1)}.
\]
As usual the constant term has \(A_0=1\). The information lower bound is
\[
 \frac{H(V\mid Z,R)}{\log_2 N}
 \ \ge\
 \left|[0,3]\cap\bigcup_r(d_r+\mathcal D)\right|-o(1).       \tag{9}
\]

Here are details of the scale argument. At any fixed scale
\(l=(s+o(1))\log_2N\), (5) holds with the additional conditioning on
\(Z,R\), since the interval label costs \(O(\log L)\) and the shifts
are independent. For each fixed draw of the shifts, multiplying by
\(A_r(R)\) moves this profile right by \(d_r\). Rounding the adjusted
resolution to an integer changes entropy by \(O(1)\), since one bin
then meets only a bounded number of bins of the other grid, in both
directions. At scales below \(d_r\) the normalized entropy is zero.

For \(l'\ge l\ge0\) and independent real \(X,Y\),
\[
 H_{l'}(X+Y)-H_l(X+Y)\ge H_{l'}(X)-H_l(X)-2 .
\]
Indeed the left side is the fine entropy given the coarse value.
Condition further on \(Y\), and use that a translation changes each
of the two grid entropies by at most one bit. This also works with
conditional independence given \(Z,R\). Subdivide \([0,3]\) at all
the endpoints of the translated intervals. On each covered subinterval
use the increment from one summand covering it. All other increments
are nonnegative. Summing proves the claimed lower bound for the model
at scale \(\lfloor3\log_2 N\rfloor\). Given \(V\), the error permits
only \(N^{o(1)}\) bins there, so (9) follows.

## 5. Choosing the differences

We can realize \(d=A\) by \(U=q_-\) and \(d=B\) by \(U=q\). We also
need \(d=\max(C,1)\). Take a positive integer multiple of \(q\),
with multiplier
\[
 \max\!\left(1,\left\lfloor
 \min(Q/N,\ N/(q(\log N)^3))\right\rfloor\right).
\]
The multiplier has exponent \(\min(B-1,1-A)\) in base \(N\).
Its product with \(\|q\gamma\|\) tends to zero, so the resulting
displacement exponent is \(B-\min(B-1,1-A)=\max(C,1)\).
All steps satisfy the time bound in §3.

The following cases use (8)–(9).

* **\(B\le1.5\).** One first difference with exponent \(B\) gives
  \(\mathcal D\) and \(B+\mathcal D\), disjoint up to endpoints
  and contained in \([0,3]\). Their total length 2 exceeds
  \(4\eta\cdot1.82=1.911\).
* **\(B>1.5,\ 0.5\le A\le0.58\).** Use one first difference at \(A\).
  The coarse intervals join to \([0,2A]\), while the two fine ones
  have disjoint interiors as their lengths are \(1-A\le A\).
  The only losses are overlap of size \((2A-C)_+\) and truncation
  of size \((B+A-3)_+\). These cannot both be positive. They are
  bounded by \(0.08\) and \(0.016\) respectively, since \(B\le4.2A\).
  At least \(1.92\) remains.
* **\(1.5<B\le1.8,\ A<0.5\).** Use two first differences at
  \(A\) and \(D'=\max(C,1)\). The first two copies cover
  \([0,2A]\) and \([C,B+A]\), of total length \(1+2A\), since
  \(2A\le C\) and \(1-A\ge A\). The third adds the fine interval
  \([D'+C,D'+B]\) truncated at 3. It starts at or after \(B+A\).
  The total is at least \(\min(2+A,6-2B)\ge2.35\), using
  \(A\ge B/4.2\). This exceeds \(4\eta\cdot2.21=2.3205\).
* **\(B>1.8,\ A<0.5\).** Use one first difference at \(A\)
  and a second difference with both factors at \(A\). This covers
  \([0,3A]\) and \([C,B+2A]\) before truncation. The covered length
  in \([0,3]\) is at least
  \(\min(3,B+2A,1+4A,4+2A-B)\ge2.65\), again using \(B\le4.2A\).
  This exceeds \(4\eta\cdot2.5=2.625\).

## 6. When \(A>0.58\) and \(B>1.5\)

In this last case use a single endpoint \(V=Y_J\), with
\[
 d=0.192,\quad d'=0.194,\qquad
 L=\lfloor\log_3(2m/N^d)\rfloor,\qquad
 \Lambda=2m/3^L\asymp N^d.
\]
The upper bound (7) is now
\[
 H(Y_J\bmod 3^L\mid Z)/\log_2 N\le \eta(4-d)+o(1)
 =0.9996+o(1).                                             \tag{10}
\]
We show that after deleting \(o(N)\) times, the residues are distinct.

Write the \(q\) grid points from §2 in increasing order as
\(z_i=(i+\rho)/q\), \(0\le i<q,\ 0\le\rho<1\). At a retained time
in group \(i\), (4) gives
\[
 Y_J/(2m)=2^{z_i}+O(N^{-C+o(1)}+N^{-3+o(1)}).
\]
The cut at 0 causes no wrap here, by the discarded margin. Within a
group the variation is \(o(3^L)\) in the original units, and the
endpoints are distinct. For different groups a collision, in increasing
order, therefore gives an integer \(1\le h\le 2\Lambda\) such that
\[
 \left\|q G_h(z_i)-\rho\right\|
 \le N^{-1/2+o(1)},\qquad
 G_h(z)=\log_2(2^z+h/\Lambda).                             \tag{11}
\]
Indeed the two grid points have separation at least \(1/q\), and
\(q(N^{-C+o(1)}+N^{-3+o(1)})\le N^{-1/2+o(1)}\).
For each smaller group and fixed \(h\), at most one larger group fits.

For completeness, let \(e(t)=\exp(2\pi i t)\).
For \(1\le r\le R_0=\lfloor N^{d'}\rfloor\) one has
\[
 \left|\sum_{i=0}^{q-1} e(rqG_h((i+\rho)/q))\right|
 \ll\sqrt{r q h/\Lambda}+\sqrt{q\Lambda/(rh)}.             \tag{12}
\]
The second derivative of the phase as a function of \(i\) is between
two fixed positive multiples of \(\lambda=rh/(q\Lambda)=o(1)\).
Here \(G_h''(z)=(\ln2)2^z(h/\Lambda)/(2^z+h/\Lambda)^2\).
For the elementary second derivative estimate, the first derivative
is increasing and crosses \(O(1+q\lambda)\) integer neighbourhoods
of radius \(\sqrt\lambda\). Each has preimage length \(O(1/\sqrt\lambda)\).
Bound the terms there and the boundary terms by counting. On each
remaining interval the successive phase differences are monotone
and lie between consecutive integers at distance at least
\(\sqrt\lambda\) from either. Summation by parts using
\(1/(e(t)-1)=-1/2-(i/2)\cot(\pi t)\) costs \(O(1/\sqrt\lambda)\)
since both its supremum and its variation on that interval have this bound.
This gives \(O(q\sqrt\lambda+1/\sqrt\lambda)\), proving (12).

The nonnegative polynomial
\(\left|R_0^{-1}\sum_{r=0}^{R_0-1} e(rt)\right|^2\)
is bounded below by an absolute positive constant on the range in (11).
Expand the square and use (12). The number of possible \(i\) for
one \(h\) is at most a constant times
\[
 q/R_0+\sqrt{R_0 q h/\Lambda}+\sqrt{q\Lambda/(R_0 h)}.
\]
Summing over \(h\le2\Lambda\) gives
\[
 O\big(q\Lambda/R_0+\Lambda\sqrt{qR_0}+
            \Lambda\sqrt{q/R_0}\big)=o(q)
\]
because \(d<d'\) and \(2d+d'=0.578<A\).
Delete the groups in these pairs. Each has at most \(\lceil N/q\rceil\)
members, so only \(o(N)\) times are lost.
On the remaining times the residue determines the time. The unconditional
entropy is consequently \((1-o(1))\log_2 N\). Conditioning on \(Z\)
costs \(O(\log L)\), contradicting (10). This exhausts the cases
and proves (1).

## 7. A positive fraction of every cycle

There exists an absolute \(\delta_*>0\) such that every nontrivial
positive integer cycle with \(k\) odd states and minimum \(m\) has
at least \(\delta_* k\) odd states above \((667/250)m\).

Otherwise take a sequence of primitive cycles with exceptional fraction
tending to zero. [The all-period maximum bound](FULL-MASK-EXCLUSION.md)
ensures at least one exception per cycle. Thus \(k\to\infty\), and
\(m\to\infty\) since each minimum determines its cycle. By (1), eventually
\(k<m^{1/4-\epsilon}\).

Write the average halving count in lowest terms as \(P/q\), so \(q\mid k\).
Multiplication around the cycle gives
\[
 0<P/q-\gamma=\frac1k\sum_i e_i<\frac{1}{3m\ln 2}.
\]
In particular \(q\to\infty\). Applying the positive logarithm estimate
in §2 with \(P,q\) gives \(m\ll q^{5.2}\). Pass to a subsequence with
\(m=q^{p+o(1)}\), \(4\le p\le5.2\).

Average over all cyclic windows of length \(q\) starting at an ordinary
index. Some such window has \(o(q)\) exceptions, since the ordinary
starting indices are a fraction \(1-o(1)\) of all indices.
On this window take \(N=q\) and replace \(u_i\) by
\(\{v_0+iP/q\}\). These phases form a uniform grid with spacing \(1/q\).
The error per step is \(O(1/m)\), so (4) still holds. The entropy
profile (5) now has \(\mathcal D=[0,1]\).

Use §3 with \(T_0\) translating by one **in increasing grid order**
modulo \(q\). This permutes the indices of the window. All differences
use step one. For every possible translate discard the starting times
whose translated time is in the first \(L\) positions of the window,
exceptional, or too close to a cut. This removes \(o(q)\) times in total.
As before the label specifies the clocks and eligibility, since the
additional phase error over \(L\) steps is \(O(L/m)\). The bound on
the sum of the halving counts holds since we started at an ordinary
index. Parseval in §3.2 applies on the cyclic group of grid ranks.

For \(4\le p\le4.4\) use \(r=3\) terms, the initial endpoint, a first
difference and a second difference. For \(4.4\le p\le5.2\) use \(r=4\)
terms, adding the third difference
\[
 (T_0^a-T_0^b)(T_0^b-T_0^c)(T_0^c-T_0^a)
\]
at a fourth independently sampled index in the interval. Choose the
ordered triple independently and uniformly without replacement from the
same \(D\) shifts. There are only six nonzero signed terms before
collecting coincident powers. Its mean square multiplier is at most
\(6D^2/((D-1)(D-2))\) by the Gram determinant argument in
[§4.3 of the cycle proof](FULL-MASK-EXCLUSION.md#43-pricing-the-same-integer-by-the-combined-bits).
Thus the variance bound for four terms is at most
\[
 \tfrac14(1+(1+o(1))(v+v^2+6D^2/((D-1)(D-2))))<3.26.
\]
The resulting column bounds are \(h_3=2.5\) and \(h_4=2.92\).

Use \(L=\lceil\log_3(128m)\rceil\) since the absolute coefficient
sum is at most 13. All shifts have displacement exponent one, so the
model terms in §4 have exponents \(0,\ldots,r-1\). The normalized
error is \(O(q/m)=q^{1-p+o(1)}\). Applying the increment argument
up to scale \(p-1\) and comparing with (7) gives
\[
 \min(r,p-1)\le \eta h_r p .
\]
The left side exceeds the right by at least \(0.1125\) on the first
range and \(0.0142\) on the second, by checking the endpoints.
This contradiction proves the assertion without any assumption that
the period and total halving count are coprime.

## Status

The proof is written. The [Lean file](../lean/TrajectoryScaleBounds.lean)
checks the folded edge after clearing denominators, a run-cost inequality,
the numerical inputs and the homogeneous scale comparisons over integers.
Those comparisons pass to rational scales by clearing denominators and
to real scales by continuity on the indicated rational polyhedra.
Run it with Lean 4.33.1 from the project root. The entropy, approximation
and exponential sum arguments have not been formalized. The logarithm
estimate retains the written and external inputs of
[Explicit Log Gap](EXPLICIT-LOG-GAP.md). Section 7 additionally uses
the finite cover and small-period inputs of the all-period maximum bound
to dispose of the case of zero exceptions.
