# Square-root dependence between record height and ternary residue

**Status, 2026-11-21: written probability theorems with separate
kernel identities and exact finite checks. Collatz remains
unresolved.** The stochastic bounds below need no mixing premise.
Their actual-integer application uses the preceding height coupling:
Tao and the written density arguments for the independent-gap law,
and additionally written premise (J) for the central law.

The [height-transport note](RECORD-HEIGHT-TRANSPORT.md) found a rare
event preventing exact independence of record scale and residue.
The obstruction is substantially larger: at any fixed positive
ternary depth, their total-variation dependence is of order
\(r^{-1/2}\) after \(r\) model records. This remains true after
multiplying the scale by an independent uniform real height.
We prove an upper bound at increasing ternary depth and a matching
lower bound at fixed depth, then transfer suitably binned versions
to the specified actual record populations.

## 1. A record block has an independent geometric excess clock

Use the chronological first odd coefficient-descent block law
from [stationarity](RECORD-STATIONARITY.md). Write \(K\) for its
odd-step count, \(A\) for its shortcut clock, and
\[
 h_k=\min\{t:3^k<2^t\},\quad
 D=A-2K,\quad L=A\log2-K\log3>0.
\]
At the first shortcut coefficient drop, the last step cannot
increase the odd count: multiplying the previous multiplier by
\(3/2\) cannot cross below one. Thus
\[
            2^{\tau_*-1}<3^K<2^{\tau_*},
                    \qquad \tau_*=h_K.
\]
The earlier geometric continuation to the first odd endpoint gives
\[
                  A=h_K+G,\qquad
             \mathbf P(G=g)=2^{-g-1},\quad g\ge0,        \tag{1}
\]
where \(G\) is independent of \(K\).

In fact \(G\) is independent of the whole block shape, defined as
\(K\) and the first \(K-1\) valuation letters. If their total is
\(t\), every allowed final total is \(h_K+g\), and the final
letter is \(h_K+g-t\). It is positive because the earlier
prefix has not crossed. Each such word has probability
\(2^{-h_K-g}\); summing over \(g\) assigns the shape probability
\(2^{1-h_K}\). This proves (1) directly.
In particular
\[
 \mathbf P(K=1)=1/2,\quad \mathbf P(K=2)=1/8,\quad
                         h_1=2,\ h_2=4.               \tag{2}
\]

## 2. The centered clock has an exact second moment

Let \(\varepsilon_i\), \(i\ge1\), be the fair future parity bits,
with the initial bit fixed odd. The first odd-record clock \(A\)
is a stopping time for these bits, including its odd endpoint.
Since \(\varepsilon_0=\varepsilon_A=1\),
\[
                   D=\sum_{i=1}^A(1-2\varepsilon_i).
\]
For \(A\wedge H\), the indicator that step \(i\) is taken is
known before \(\varepsilon_i\). Conditional mean-zero increments
and their unit squares imply
\[
 \mathbf E D_{A\wedge H}=0,\qquad
 \mathbf E D_{A\wedge H}^2=\mathbf E(A\wedge H).
\]
The same argument applied between two cutoffs gives the squared
\(L^2\) difference as the expected difference of the cutoffs.
The already proved finite \(\mathbf E A\) therefore permits the
\(L^2\) limit:
\[
         \mathbf E D=0,\qquad
         \operatorname{Var}D=\mathbf E A=2\mathbf E K<7. \tag{3}
\]
The kernel module proves both finite identities for every finite
binary stopping tree. The infinite limit remains written.

We will also use the following deliberately rounded enclosures:
\[
\begin{split}
 \operatorname{Var}K&<29,\\
 \operatorname{Cov}(D,I)&<-1/100,\\
 \operatorname{Cov}(K,I)&<-1/10,\qquad
 I=1_{\{\text{block endpoint}\equiv1\bmod3\}}.           \tag{4}
\end{split}
\]
Here is the finite certificate and its written remainder argument.
For each \(k\) with \(h_k\le H=512\), count all noncrossing
prefixes of length \(k-1\) by their total \(t\). Let their counts
be \(c_{k,t}\), and set
\[
 p_k=2^{1-h_k}\sum_t c_{k,t},\quad
 s_k=2^{1-h_k}\sum_t(-1)^{h_k-t}c_{k,t},\quad
 d_k=h_k-2k.
\]
The last valuation's parity determines the endpoint modulo three.
Since \(\mathbf E(-1)^G=1/3\) and
\(\mathbf E(G(-1)^G)=-1/9\), the exact summands are
\[
\begin{split}
 \mathbf P(K=k,I=1)&=p_k/2+s_k/6,\\
 \mathbf E K^2&=\sum_k k^2p_k,\\
 \operatorname{Cov}(D,I)&=\sum_k s_k(3d_k-1)/18.
\end{split}                                                   \tag{5}
\]
In the last line the omitted half of \(\mathbf E D\) vanishes by
(3). The \(K,I\) covariance is obtained from the first line.
An independent fair-bit recurrence reproduces the same \(p_k\).

Put \(q=7/9\), \(B=H/8=64\). The preceding first-drop tail gives
\[
\begin{split}
 p_*&=\tfrac34q^B\ \ge\mathbf P(\tau_*>H),\\
 T_1&=(3H/4+27)q^B
            \ \ge\mathbf E[\tau_*1_{\{\tau_*>H\}}],\\
 T_2&=H^2p_*+
 q^B\left(\frac{96B+48}{1-q}+\frac{96q}{(1-q)^2}\right)
            \ \ge\mathbf E[\tau_*^2 1_{\{\tau_*>H\}}].
\end{split}                                                   \tag{6}
\]
These follow by summing the survival probabilities in blocks of
eight. Since \(K\le\tau_*\) and \(|d_K|\le\tau_*\), the missing
\(K^2\) mass is at most \(T_2\), and the missing last line of
(5) is at most \(T_1/6+p_*/18\) in absolute value.
The previous enclosure
\(3.492651852185<\mathbf E K<3.492651852190\) closes the
other covariance and variance bounds.
The exact rational certificate gives, for illustration,
\[
\begin{split}
 \operatorname{Var}K&<28.548169,\\
 -0.014855420&<\operatorname{Cov}(D,I)<-0.014841237,\\
 -0.185636413&<\operatorname{Cov}(K,I)<-0.185593621.
\end{split}
\]
The displayed outer decimal bounds are outward rounded.
The finite rational computations do not by themselves prove the
infinite tail inequality (6); that deduction is written.

## 3. Translation smoothing of the accumulated clock and odd count

Let \(S_N=\sum_{i=1}^N(A_i,K_i)\) for independent record blocks.
For \(N\ge1\) and integers \(a,k\),
\[
\boxed{
 d_{\rm TV}\bigl(\mathcal L(S_N),\mathcal L(S_N+(a,k))\bigr)
 \le \frac{|a-2k|}{2\sqrt{2N-1}}
                 +\frac{2|k|}{\sqrt{N+1}}.}            \tag{7}
\]
Bounds exceeding one can of course be replaced by one.

To prove this without a local limit theorem, extract from the
\(K\) law a mixture component of probability \(1/4\) in which
\(K\) is uniformly \(1\) or \(2\), using (2). The residual law
is nonnegative. By (1), all the geometric variables \(G_i\) remain
independent of these choices. Conditional on the mixture indicators
and the residual values, let \(M\) be the number of selected
components. Their total mark has the form
\[
       \text{fixed vector}+(T,0)+B_M(2,1),
\]
where \(B_M\) is fair binomial, \(T=\sum_{i=1}^NG_i\) is negative
binomial, and the two are independent.
The shift \((a,k)\) becomes shifts \(a-2k\) and \(k\) in these
two coordinates.

For a unimodal lattice law, its unit-translation distance is its
largest atom. Telescoping bounds an integer shift by its magnitude
times that atom. The fair binomial peak is at most
\(1/\sqrt{M+1}\). For the negative binomial above it is
\[
 \frac12\,\binom{2N-2}{N-1}4^{-(N-1)}
                      \le\frac1{2\sqrt{2N-1}}.
\]
The central-binomial inequality follows by induction: with
\(c_j=\binom{2j}{j}4^{-j}\), the assertion
\((2j+1)c_j^2\le1\) propagates using
\((2j+2)^2-(2j+1)(2j+3)=1\).

Finally \(M\) has law \({\rm Bin}(N,1/4)\), and
\[
 \mathbf E\frac1{M+1}
   =\frac{4[1-(3/4)^{N+1}]}{N+1}\le\frac4{N+1}.
\]
Cauchy--Schwarz, followed by averaging the conditional translation
bound, proves (7). This also includes \(M=0\).

## 4. Decouple the scale from the last few blocks

For \(r>m\ge1\), let \(Z_r\) be the model endpoint modulo \(3^m\),
and let \(\Lambda_r=3^{\sum K_i}2^{-\sum A_i}\).
Exact ternary forgetting makes \(Z_r\) a function of just the last
\(m\) blocks, with law \(\rho_m=\rho_R\bmod3^m\).
Define \(N=r-m\). Then
\[
\begin{split}
 &d_{\rm TV}\bigl(\mathcal L(\Lambda_r,Z_r),
                      \mathcal L(\Lambda_r)\otimes\rho_m\bigr)\\
 &\quad\le
 \sqrt{\frac{m\,\operatorname{Var}D}{4N-2}}
 +\sqrt{\frac{8m\,\operatorname{Var}K}{N+1}}
 <18\sqrt{\frac m{r-m+1}}.                             \tag{8}
\end{split}
\]
The same bound holds with the whole last \(m\)-block tuple in
place of its residue, or with \(\Lambda_r\) replaced by
\[
                X_r=\Lambda_r U,\qquad
                U\sim{\rm Unif}(0,1)\text{ independent}. \tag{9}
\]

Indeed replace the last \(m\) summands in \(S_r\) by an independent
copy, while retaining their original block tuple as the other mark.
The replacement sum has the original marginal and is independent
of that tuple. Apply (7) to the first \(N\) summands, condition on
the two tails, and average. The two required expected shift
magnitudes are at most
\(\sqrt{2m\operatorname{Var}D}\) and
\(\sqrt{2m\operatorname{Var}K}\).
Equations (3)--(4) give the final bound, since
\(\sqrt7+\sqrt{232}<18\).
Taking measurable images and adding the independent \(U\) proves
the other claims.

## 5. The square-root rate cannot be replaced by all inverse powers

This lower bound concerns ordinary physical model height \(X_r\),
as well as its scale. Write
\[
 \gamma=\mathbf E L=\mathbf E K\log(4/3),\quad
 \sigma^2=\operatorname{Var}L,\quad
 c=\operatorname{Cov}(L,I)
   =(\log2)\operatorname{Cov}(D,I)
      +\log(4/3)\operatorname{Cov}(K,I)<0.               \tag{10}
\]
The negativity follows from the certified signs (4). The variance
is finite, since \(0<L\le A\log2\); it is positive because the
independent \(G\) in (1) has positive variance.
Modulo three the final residue depends only on the last block.

Let \(\phi(t)=\mathbf E e^{it(L-\gamma)}\) and
\(\chi(t)=\mathbf E[e^{it(L-\gamma)}(I-\mathbf E I)]\).
Finite second moments and dominated Taylor expansion give
\[
 \phi(t)=1-\sigma^2t^2/2+o(t^2),\qquad
                         \chi(t)=itc+o(t).
\]
Since \(-\log U\) is independent exponential of mean one, the
difference between the joint and product expectations of the
bounded test
\(e^{it(-\log X_r-r\gamma)/\sqrt r}(I-\mathbf E I)\) is
\[
 \frac{\phi(t/\sqrt r)^{r-1}\chi(t/\sqrt r)}
                              {1-it/\sqrt r}.
\]
For every fixed \(t\ne0\), its absolute value times \(\sqrt r\)
tends to \(|tc|e^{-\sigma^2t^2/2}>0\). A bounded complex test
has expectation difference at most twice total variation, so
\[
\liminf_{r\to\infty}\sqrt r\
 d_{\rm TV}\bigl(\mathcal L(X_r,Z_r\bmod3),
                  \mathcal L(X_r)\otimes\rho_1\bigr)
           \ge \tfrac12|tc|e^{-\sigma^2t^2/2}>0.        \tag{11}
\]
Projection to modulo three gives the same lower order at every
fixed \(m\ge1\). Combining with (8) proves order
\(\Theta_m(r^{-1/2})\) for physical height. The scale/residue
distance is at least the physical-height distance, by adding
independent \(U\), and satisfies the same upper bound.
Thus it has the same order. This is a written characteristic
function proof, not an inference from finite plots or samples.

## 6. Actual physical height and residue, with finite bins

The initial lift depth and final residue depth need not agree.
Let \(\ell\) be the lift depth, \(m<r\) the final residue depth,
\(S=2\cdot3^n\), \(Z_0=Y\bmod3^\ell\), and
\[
 e=\frac{2^H+1}{3^{n-\ell}}+\frac{H}{6\cdot3^n},\qquad
 E_0=\kappa_n(\ell)+\Delta(3^{n-\ell},2^H)
                         +\mu_n(Y\le3^H).
\]
Let \(B_J\) be the \(J\) equal bins on \([0,1)\), with an extra
cemetery mark. Actual missing records keep that mark.
On the preceding height coupling event with total clock at most
\(H\), the model multiplier is at least \(3^r/2^H\), and
\(|Y_r/S-X_r|\le e\).
Conditional on the block tuple, \(X_r\) is uniform on
\((0,\Lambda_r)\). The bin-boundary union therefore costs at most
\(2(J+1)2^H3^{-r}e\).

Consequently, writing \(Q_{r,J}=\mathcal L(B_J(X_r))\),
\[
\begin{split}
 &d_{\rm TV}\left(\mathcal L(Z_0,B_J(Y_r/S),Y_r\bmod3^m),
              \mathcal L(Z_0)\otimes Q_{r,J}\otimes\rho_m\right)\\
 &\quad\le E_0+\mathbf P(A_1+\cdots+A_r>H)
          +2(J+1)\frac{2^H}{3^r}e
          +18\sqrt{\frac m{r-m+1}}.                   \tag{12}
\end{split}
\]
This is a finite-population inequality with explicit inputs.
Before the final decoupling (8), the comparison retains the
correlated pair \((B_J(X_r),Z_r)\), and the square-root term is
absent. If both actual and model laws are censored at clock \(H\),
their programs agree also on nonentry, so that version additionally
omits the model clock-tail term. The verifier checks this last,
fully finite version on complete uniform odd intervals.

For the two earlier canonical record populations, choose
\[
 b=\lfloor n/16\rfloor,\quad r=b,\quad H=8b,\quad
              \ell=\lfloor\sqrt b\rfloor,\quad J=2^{8b}.
                                                               \tag{13}
\]
For large \(n\), the first three errors on the right of (12),
including the boundary term, are smaller than every inverse power.
For the clock error,
\[
 \frac{1312/1275}{(257/256)^8}<999/1000.
\]
For the boundary term, its two parts are bounded respectively by
\[
 8\,3^\ell\left(\frac{2^{24}}{3^{17}}\right)^b,\qquad
 \frac{16b}{3}\left(\frac{2^{16}}{3^{17}}\right)^b.
\]
Both bases are below one. The small-source and progression errors
are exponential, and the previous fine-lift estimate for
\(\kappa_n(\ell)\) gives all inverse-power rates.
The dependencies on Tao and (J) are unchanged.

Replacing the comparison height marginal by its actual marginal
costs at most a second copy of the error in (12).
For any event in the observed initial coarse address and binned
physical height of probability \(p>0\), the conditional final
residue is within twice that error divided by \(p\) of \(\rho_m\).
Thus for \(m\) of order \(\sqrt n\) the unconditional error is
\(O(n^{-1/4})\); conditioning on probability at least \(n^{-\beta}\)
still gives convergence when \(\beta<1/4\). For fixed \(m\) the
upper order is \(n^{-1/2}\), allowing \(\beta<1/2\).

The fixed-depth lower order also transfers. On total clock at most
\(8b\) and \(U\ge3^{-b/2}\), one has \(JX_r\ge3^{b/2}\).
Replacing \(X_r\) in the logarithmic test of Section 5 by the
midpoint of its bin changes that bounded test exponentially little.
The complementary model event has exponential probability.
The actual-to-correlated-model binned coupling has every
inverse-power rate. Therefore the nonzero \(b^{-1/2}\) covariance
in (11) survives in the actual binned law.
The actual final residue marginal also differs from \(\rho_m\)
at every inverse-power rate by the earlier coupling.
Hence for each fixed \(m\ge1\), under the stated dependencies,
\[
 d_{\rm TV}\left(\mathcal L(B_J(Y_r/S),Y_r\bmod3^m),
       \mathcal L(B_J(Y_r/S))\otimes
                         \mathcal L(Y_r\bmod3^m)\right)
                              =\Theta_m(n^{-1/2}).      \tag{14}
\]
Cemetery values are included; the marginal probability of those
values is covered by the coupling error. Neither (12) nor (14)
asserts TV proximity of a discrete real law to a continuous one.

## 7. What remains missing for Collatz

Physical-height restrictions of sufficient probability can now be
made while controlling a coarse residue law. The unavoidable
square-root dependence means that the all-orders product estimate
for multiplier-normalized height cannot be carried over unchanged
to physical height.

These bins still contain many integers in each controlled residue
class. Their law does not determine the finer ternary digits or a
new long future parity block. In particular it supplies neither a
fresh canonical population at the reduced height nor estimates
for arbitrarily small conditioning events. A restart must retain
more of the joint scale/residue law, or prove additional fine-scale
transport. Individual infinite waits, nontrivial cycles and
divergence remain unexcluded.

## 8. Verification scope

[RecordScaleMixing.lean](../lean/RecordScaleMixing.lean) proves finite
stopping-tree mean and square identities, first-drop clock
arithmetic, binomial-peak induction arithmetic, the mixture and
coordinate identities, and the explicit clock and resolution
budgets. No infinite probability measure, covariance enclosure,
translation-coupling theorem, characteristic limit or actual
asymptotic theorem is formalized in Lean here.

The exact Python verifier independently checks the shape and fair-bit
recurrences, the rational inputs to (4)--(6), finite stopping trees,
translation kernels, truncated block dependence, and censored
physical-height transfer on uniform odd integer intervals.
It authenticates the previous certificates and preserves every
finite truncation error. The general remainders and analytic
conclusions remain written.

Run cargo run --release --locked --bin verify-record-scale-mixing -- --threads 16.
See the [verification record](../results/record-scale-mixing/verification.json)
for the exact finite counts and scope of each check.
