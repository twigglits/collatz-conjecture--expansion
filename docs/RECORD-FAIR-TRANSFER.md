# Exponential record transfer and the central probability correction

**Status, 2026-11-21: written probability and asymptotic arguments,
with separate supporting kernel arithmetic and independent exact
finite checks. Collatz remains unresolved.** None of the new
results here uses Tao's mixing theorem or premise (J).

The [biased-record atom bound](RECORD-TILT-SINGULARITY.md) has a
fair analogue after truncating the total valuation. It gives
exponential agreement between coefficient records and actual
canonical integer records, including at the central total.
A first-exit enumeration then gives an explicit nonzero correction
to the central record probability. These are laws of finite word
populations, not convergence assertions about individual integers.

## 1. Laws and the record events

Use independent positive gaps with probabilities
\(\mathbf P(a_i=a)=2^{-a}\). In outermost-first order write
\[
 A_j=\sum_{i\le j}a_i,\quad L_j=3^j2^{-A_j},\quad
 C_j=\frac13\sum_{i\le j}L_i,\quad
 R_n=\{L_j<1:1\le j\le n\}.
\]
The reversed chronological word has its canonical odd source
\(N_w<2^{A_n+1}\), terminal odd value
\(Y_w=\operatorname{oddLift}_{3^n}(F_n(w))<2\cdot3^n\), and
actual record event \(E_n\): this terminal value is strictly below
every preceding odd value. The established affine identities give
\(E_n\subseteq R_n\).

Put
\[
 r=35/36,\quad q_n=\mathbf P(R_n),\quad
 q_\infty=\mathbf P(R_\infty),\quad
 \sigma=\mathcal L(F_\infty\mid R_\infty).
\]
The [previous rational envelope](RECORD-CORRECTION-TAIL.md) gives
\[
 \mathbf P(R_n\setminus R_\infty)\le36r^n,\qquad
 \mathbf P(\exists j>s:L_j>1/2)\le72r^s.                 \tag{1}
\]
Its proof uses \(\sqrt{L_j}\le(7/4)^j(5/7)^{A_j}\), whose
expectation is \(r^j\). The sharper normalization
\(q_\infty>1/4\) follows either from the preceding
[renewal calculation](RECORD-STATIONARITY.md) or the independent
first-exit enclosure below. Stationarity of \(\sigma\) is a
written maximum-split theorem and does not require a density.

The source cutoff here depends on the word. This fair word law
is not uniform sampling from one fixed interval of integers.
At the central total \(A_n=2n\), the words have equal weights.

## 2. A fair atom estimate after a clock cutoff

Let \(h_n=\min\{t:3^n<2^t\}\). At fixed length \(n\) and
total \(t\), the numerator \(B_n=2^tC_n\) identifies the word.
In one residue fibre its distinct values are spaced by \(3^n\).
On \(R_n\), \(C_n\le n/3\). Thus
\[
 \mathbf P(Y_w=y,R_n,A_n=t)
                \le2^{-t}+\frac{n}{3\,3^n}.           \tag{2}
\]
The numerator injection and rank bound are kernel inputs; their
interpretation as this counting inequality is written.

Summing (2) from \(h_n\) through \(4n\) gives
\[
 \mathbf P(Y_w=y,R_n,A_n\le4n)
           \le\frac{2+4n^2/3}{3^n}.                    \tag{3}
\]
Indeed \(\sum_{t\ge h_n}2^{-t}=2^{1-h_n}<2/3^n\),
and there are at most \(4n\) terms. The omitted clock tail is
also exponentially small. Since \(\mathbf E(4/3)^a=2\),
\[
                   \mathbf P(A_n>4n)\le(81/128)^n.    \tag{4}
\]
For a set of endpoints, multiply (3) by its cardinality and add
(4) only once.

## 3. Exponential transfer to actual records

The established sufficient margin for an actual record is
\[
 R_n,\qquad Y_w>2n3^s,\qquad L_j\le1/2\quad(s<j\le n).
\]
There are at most \(n3^s+1\) small odd endpoints. Combining
(1), (3) and (4) proves, for \(0\le s\le n\),
\[
 \mathbf P(R_n\setminus E_n)\le\epsilon_{n,s}
 :=(n3^s+1)\frac{2+4n^2/3}{3^n}
                 +(81/128)^n+72r^s.                   \tag{5}
\]

For the central law put
\[
 p_n=\mathbf P(A_n=2n)=4^{-n}\binom{2n-1}{n-1}
                              \ge\frac1{4n}.
\]
Use (2) at the single total \(2n\), and divide the unconditioned
late-multiplier bound by \(p_n\). This yields
\[
\begin{split}
 \mathbf P(R_n\setminus E_n\mid A_n=2n)
 &\le\chi_{n,s}\\
 &:=4n\left[(n3^s+1)
          \left(4^{-n}+\frac{n}{3\,3^n}\right)+72r^s\right].
                                                               \tag{6}
\end{split}
\]
In particular this comparison needs neither the earlier central
density limit nor its joint-mixing assumption.

There are simple explicit exponential bounds. For \(n\ge36\),
take \(b=\lfloor n/36\rfloor\) and \(s=35b\). The kernel
checks
\[
 r^{35}<3/8,\quad (81/128)^{36}<3/8,\quad
 3^{35}/4^{36}<3/8,\quad 1/3<3/8.
\]
The polynomial comparisons in (5)--(6) then give
\[
 \boxed{\epsilon_{n,35b}\le2(n+1)^3(3/8)^b,\qquad
        \chi_{n,35b}\le4(n+1)^3(3/8)^b.}               \tag{7}
\]
These bounds concern the difference between the two record
events, not a fine-scale uniformity assertion.

The fair actual event has positive mass for every \(n\ge1\):
the canonical word with every gap equal to three descends at
every odd step. Define \(\mu_n=\mathcal L(Y_w\mid E_n)\).
Nested conditioning inside \(R_n\), followed by projection of
\(F_\infty\), gives the full-depth comparison
\[
\begin{split}
 d_{\rm TV}(\mu_n,\sigma\bmod3^n)
  &\le4(\epsilon_{n,s}+36r^n),\\
 d_{\rm TV}(\mu_n,\sigma\bmod3^n)
  &\le12(n+1)^3(3/8)^{\lfloor n/36\rfloor}
                       \qquad(n\ge36).                \tag{8}
\end{split}
\]
At \(n=4608\), the second bound is less than \(2^{-128}\).
The same constant comparison bounds the central discrepancy
in (7) by \(2^{-128}\). This is a written finite-parameter
probability conclusion with kernel arithmetic; the depth-4608
population is not enumerated.

Equation (8) compares the actual law with the stationary law's
own projection. It does not make that projection uniform inside
coarse residue classes. The latter remains a separate mixing
question; the biased singular example shows why the distinction
matters.

## 4. Exact first-exit counts

Let
\[
 T=\inf\{j\ge1:L_j>1\},\qquad
 H_j=\lfloor j\log_2 3\rfloor.
\]
Equality \(L_j=1\) cannot occur at positive \(j\).
At a finite first exit, necessarily
\[
                         a_T=1,\qquad A_T=H_T.        \tag{9}
\]
To prove this, write \(p=3^{j-1}\), \(q=2^{A_{j-1}}\),
so \(p\le q\), with equality only at \(j=1\). An exiting
letter satisfies \(2^a q<3p\). If \(a\ge2\), its left side
is at least \(4q>3p\), impossible. For \(a=1\),
\(2^{A_j}<3^j<2^{A_j+1}\), proving (9).
The finite comparison is kernel checked.

Let \(b_j\) count the first-exit words of length \(j\), and put
\(u_j=b_j2^{-H_j}=\mathbf P(T=j)\). In particular
\(b_1=b_2=1\), \(b_3=0\), \(b_4=2\). Then
\[
 q_\infty=1-\sum_{j\ge1}u_j,\qquad
                         0\le u_j\le r^j.             \tag{10}
\]
The last inequality follows from the rational envelope and
Markov's inequality.

One exact enumeration keeps surviving composition counts:
\[
 c_0(0)=1,\qquad
 c_j(t)=1_{t>H_j}\sum_{v<t}c_{j-1}(v),\qquad
 b_j=\sum_{t\le H_j}\sum_{v<t}c_{j-1}(v).              \tag{11}
\]
All discarded mass in the last sum occurs at \(t=H_j\), by (9).
For a finite calculation through length \(N\), totals through
\(H_N\) suffice, since positive gaps cannot decrease their total.
An independent recurrence follows fair binary words: a zero
extends the clock, and a one increments the odd count; stop the
first time \(3^j>2^t\). Its exit counts at \((t,j)=(H_j,j)\)
must agree with (11).

## 5. The central likelihood and its first correction

For a specified prefix of length \(j<n\) and total \(s\),
its conditional/unconditional probability ratio is
\[
 \mathcal R_{n;j,s}
 =2^s\frac{\binom{2n-s-1}{n-j-1}}{\binom{2n-1}{n-1}}.
                                                               \tag{12}
\]
For \(j\le s\le2j\) and \(n\ge2j\), it also equals
\[
 \frac{\prod_{i=1}^j(1-i/n)
       \prod_{i=0}^{s-j-1}(1-i/n)}
      {\prod_{i=1}^{s}(1-i/(2n))}.
\]
Put \(D=s-2j\) and
\[
                  h(j,s)=\frac{2j+3D-D^2}{4}.          \tag{13}
\]
Expanding the finite logarithmic product to first order gives
the useful explicit remainder
\[
 \left|\mathcal R_{n;j,s}-1-\frac{h(j,s)}n\right|
                 \le\frac{8j^4}{n^2}
             \qquad(n\ge16j^2,\ j\le s\le2j).         \tag{14}
\]
Here is a bound proving the expansion uniformly in that range.
For \(0\le x\le1/2\),
\(|\log(1-x)+x|\le x^2\). Summing the squares in the
three products costs at most \(4j^3/n^2\). The linear term
is (13), and \(|h(j,s)|\le j^2\). Thus the full logarithm
has magnitude at most \(2j^2/n\le1/8\). Finally
\(|e^v-1-v|\le v^2e^{|v|}/2\), and
\(e^{1/8}\le8/7<3/2\), give a bound of
\((4j^3+3j^4)/n^2\le8j^4/n^2\).
The logarithm and exponential arguments are written; polynomial
and rational budgets are supporting kernel arithmetic.

There is also a useful structural check on the coefficient.
Under one new fair gap, the increment \(a-2\) has mean zero
and second moment two. Hence \(h(j,A_j)\) is a martingale.
The finite weighted polynomial identity behind this fact is
kernel proved. The infinite geometric moments are evaluated by
ordinary convergent series, not by unbounded optional stopping.

At a first exit write \(d_j=2j-H_j\). Define
\[
 c=-\sum_{j\ge1}u_jh(j,H_j)
    =\frac14\sum_{j\ge1}u_j(d_j^2+3d_j-2j).           \tag{15}
\]
This converges absolutely by (10). Every summand is nonnegative.
Indeed \(3^5<2^8\) implies \(2j<5d_j\). For \(j\ge3\)
this gives \(d_j\ge2\), hence
\(d_j^2+3d_j\ge5d_j>2j\). The first two cases have
\(h(1,1)=-1/2\) and \(h(2,3)=0\).
In particular \(c\ge1/4\); the exact enclosure below is sharper.

Let \(q_n^{\rm cen}=\mathbf P(R_n\mid A_n=2n)\).
First-exit decomposition gives the exact finite formula
\[
 q_n^{\rm cen}
   =1-\sum_{j=1}^{n-1}u_j\mathcal R_{n;j,H_j}
   =1-\frac{\sum_{j=1}^{n-1}
           b_j\binom{2n-H_j-1}{n-j-1}}
                 {\binom{2n-1}{n-1}}.                 \tag{16}
\]
A first exit at \(j=n\) is impossible at total \(2n\).

Write \(M_4=\sum_{j\ge1}j^4u_j<\infty\). For any
\(1\le M<n\) with \(16M^2\le n\), (14), (10), and
\(p_n\ge1/(4n)\) give
\[
 \left|q_n^{\rm cen}-q_\infty-\frac cn\right|
 \le\frac{8M_4}{n^2}
  +36(4n+1)r^{M+1}
  +\frac{r^{M+1}}n
       [36(M+1)^2+2520(M+1)+89460].                    \tag{17}
\]
The middle term bounds both the conditional and unconditional
exit tails; the last bounds the omitted coefficient series using
\(|h(j,H_j)|\le j^2\). Taking
\(M=\lfloor\sqrt n/4\rfloor\) proves
\[
                         q_n^{\rm cen}
                 =q_\infty+c/n+O(n^{-2}).              \tag{18}
\]
No local limit theorem is imported: the finite-product expansion
and exponentially bounded exit series prove the assertion.

## 6. Certified enclosures and actual central probability

The two independent recurrences agree through \(N=2048\).
Their exact rational partial sums, together with the geometric
remainders from (10), give the written enclosures
\[
\begin{split}
 0.2863153965300013&<q_\infty<0.2863153965300015,\\
 0.6789045671350545&<c<0.6789045671350547,\\
                              M_4&<15080.             \tag{19}
\end{split}
\]
For example the remaining \(q_\infty\) mass is at most
\(36r^{N+1}\), and the remaining coefficient is at most
\[
 r^{N+1}[36(N+1)^2+2520(N+1)+89460].
\]
The fourth-moment remainder uses the same binomial expansion
and the exact geometric sums
\[
 \sum_{k\ge0}k^\ell r^k
 =36,1260,89460,9526860,1352724660
                       \quad(\ell=0,1,2,3,4).
\]
The finite moment recurrences and constants are kernel arithmetic;
the exit counts are independent Python checks, and the infinite
remainder assembly is written. They are not native Lean certificates.

Combining (7) with (18) proves the actual-population conclusion
\[
 \boxed{\mathbf P(E_n\mid A_n=2n)
           =q_\infty+c/n+O(n^{-2}),\qquad c>0.}        \tag{20}
\]
Meanwhile (1) and (7) give
\(\mathbf P(E_n)=q_\infty+O(n^3(3/8)^{\lfloor n/36\rfloor})\).
Thus their record probabilities differ at order \(1/n\).
This statement concerns the masses before conditioning on the
record event. It is not a lower bound for the distance between
the two endpoint laws after both have been normalized by that event.

The positive limiting frequency refers to these canonical word
populations. It neither supplies a next record on every orbit nor
excludes a least counterexample, a cycle, or divergence.

## 7. Verification scope

[RecordFairTransfer.lean](../lean/RecordFairTransfer.lean)
checks first-exit arithmetic, the likelihood coefficient and its
finite martingale identity, geometric moment recurrences, and the
exponential budgets. The verifier rebuilds the needed modules
and audits their axioms separately from the independent Python
word, first-exit, central-count and likelihood checks.

Run `cargo run --release --locked --bin verify-record-fair-transfer -- --threads 16`.
The [verification record](../results/record-fair-transfer/verification.json)
lists the finite ranges and the written steps. No finite experiment
is used to infer the asymptotic remainder or Collatz convergence.
