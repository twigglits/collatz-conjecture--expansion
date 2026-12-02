# Central record residues: a sharp rate and the required correction

**Status, 2026-11-21: written probability and asymptotic theorems,
with separate kernel arithmetic and independent exact finite checks.
Collatz remains unresolved.** These results use neither Tao's
mixing theorem nor premise (J).

The [fair record-transfer theorem](RECORD-FAIR-TRANSFER.md)
determines the central record probability to first order. The
correction persists after normalizing by that probability.
Here we obtain a uniform comparison on any sublinear number of
ternary digits and an explicit signed correction at every fixed
depth. Modulo nine, changing the geometric gap bias alone cannot
absorb this correction.

## 1. The central actual law and its comparison law

Retain the notation of the preceding note: fair independent positive
gaps, outermost-first totals \(A_j\), multipliers \(L_j=3^j2^{-A_j}\),
coefficient record events \(R_n\), and actual canonical terminal
odd-record events \(E_n\subset R_n\). Let
\[
 q=\mathbf P(R_\infty)>1/4,\qquad
 \sigma=\mathcal L(F_\infty\mid R_\infty),\qquad
 \nu_n=\mathcal L(Y_w\mid A_n=2n,E_n).
\]
Write \(\nu_n^{[m]}\) and \(\sigma^{[m]}\) for projection
modulo \(3^m\), where \(m\le n\).

The central actual event has positive mass for every \(n\ge2\).
One witness is the chronological word \((1,3,2,\ldots,2)\).
The first two steps satisfy \(16y=9x+5\), hence \(y<x\).
Their intermediate state exceeds \(x\). Their terminal value
cannot be one, since the gap-three predecessor would satisfy
\(3z+1=8\). Subsequent gap-two steps have
\(y-1=(3/4)(x-1)\), so they preserve being above one and
descend strictly. This argument applies to the canonical source
realizing the word.

These remain canonical word populations. They are not a law for
all future segments of a particular positive integer orbit.

## 2. A sharper prefix comparison

For a specified first \(m<n\) gaps of total \(s\), central
conditioning changes its weight by
\[
 \mathcal R_{n;m,s}
 =\frac{\mathbf P(A_{n-m}=2n-s)}{p_n},\qquad
 p_n=4^{-n}\binom{2n-1}{n-1}.
\]
Thus the likelihood depends only on the prefix total, and its
fair expectation is one. Put
\(b_k=4^{-k}\binom{2k}{k}\). A sum of \(N\) fair gaps has
maximum point probability \(b_{N-1}/2\), attained at totals
\(2N-2\) and \(2N-1\) when \(N\ge2\). Its central
probability is \(p_n=b_n/2\). Consequently, for \(m\le n-2\),
\[
 \mathcal R_{n;m,s}\le\frac{b_{n-m-1}}{b_n},\qquad
 \left(\frac{b_{n-m-1}}{b_n}\right)^2
                        \le\frac{n}{n-m-1}.           \tag{1}
\]
For the second inequality use \(b_{k-1}/b_k=2k/(2k-1)\)
and telescope the elementary comparison
\(4k^2(k-1)\le k(2k-1)^2\).
The probability-mode argument is a reused kernel input; its
binomial interpretation and telescoping are written.

A likelihood bounded by \(M\ge1\), of mean one, has TV from
its reference law at most \(M-1\). Using
\(M-1\le(M^2-1)/2\) gives
\[
 \boxed{d_{\rm TV}\bigl(\mathcal L(a_1,\ldots,a_m\mid A_n=2n),
                       \mathcal L(a_1,\ldots,a_m)\bigr)
             \le\frac{m+1}{2(n-m-1)}.}                \tag{2}
\]
This improves the earlier quadratic-in-prefix-length estimate.

## 3. Any sublinear residue depth is controlled without mixing

Let \(T\) be the first failure of the coefficient constraint,
\(H_j=\lfloor j\log_2 3\rfloor\), and
\(u_j=\mathbf P(T=j)=b_j^{\rm exit}2^{-H_j}\).
The preceding note proves \(A_T=H_T\),
\(u_j\le r^j\), \(r=35/36\). Its exact exit counts and the
same geometric remainder give the additional moment bound
\[
                         M_2:=\sum j^2u_j<13.         \tag{3}
\]

For \(1\le j\le n/2\), \(n\ge4\), the finite likelihood
product in the preceding note has
\[
 |\log\mathcal R_{n;j,H_j}|\le3j^2/n,
 \qquad 0<\mathcal R_{n;j,H_j}\le2.
\]
The first follows by summing logarithmic remainders: the linear
term has magnitude at most \(j^2/n\), and the remaining terms
cost at most \(4j^3/n^2\). The second follows from (1).
Since \(|e^v-1|\le\max(1,e^v)|v|\),
\[
                 |\mathcal R_{n;j,H_j}-1|\le6j^2/n.   \tag{4}
\]

Define unnormalized residue vectors
\[
 G_{n,m}(z)=\mathbf P(F_m=z,R_n\mid A_n=2n),\qquad
 G_m(z)=\mathbf P(F_m=z,R_\infty)=q\sigma^{[m]}(z).
\]
First retain \(R_m\), then subtract the mutually disjoint exits
\(T=j>m\). The base prefix difference has \(\ell^1\) norm at
most twice (2). For exits through \(n/2\), use (4) and (3).
For later exits, use \(\mathcal R\le1/p_n\le4n\), with
likelihood zero for \(j\ge n\), and sum the geometric tail.
This proves, for \(n\ge4\), \(1\le m\le n-2\),
\[
 \|G_{n,m}-G_m\|_1\le
 \frac{m+1}{n-m-1}+\frac{78}{n}
                    +36(4n+1)r^{\lfloor n/2\rfloor+1}. \tag{5}
\]

Let \(\chi_n=4(n+1)^3(3/8)^{\lfloor n/36\rfloor}\) for
\(n\ge36\). The previous actual-record transfer removes mass
at most \(\chi_n\) from the central coefficient-record vector.
For positive measures \(\alpha,\beta\), normalization costs
\(d_{\rm TV}(\alpha/|\alpha|,\beta/|\beta|)
\le\|\alpha-\beta\|_1/|\beta|\).
As \(|G_m|=q>1/4\),
\[
 \boxed{
 d_{\rm TV}(\nu_n^{[m]},\sigma^{[m]})
 \le4\left[\frac{m+1}{n-m-1}+\frac{78}{n}
       +36(4n+1)r^{\lfloor n/2\rfloor+1}+\chi_n\right].} \tag{6}
\]
It follows uniformly for \(m=o(n)\) that the distance is
\(O((m+1)/n)\). This compares coarse laws with their stationary
projections. It neither asserts uniformity of the finer digits
nor establishes a full-depth central limit.
For example, (6) is less than \(1/8\) at \(n=4608,m=64\).
The kernel budget uses \(r^{256}<1/1000\), so
\(r^{2305}<10^{-27}\), and the preceding \(\chi_{4608}<2^{-128}\).
This example checks constants in the written bound; it does not
enumerate that canonical population.

## 4. The fixed-depth signed correction

Use \(h(j,s)=(2j+3(s-2j)-(s-2j)^2)/4\). Define
\[
\begin{split}
 B_m(z)={}&\mathbf E[h(m,A_m)1_{R_m,F_m=z}]\\
           &-\sum_{j>m}h(j,H_j)\mathbf P(T=j,F_m=z).
                                                               \tag{7}
\end{split}
\]
The first expectation has finite moments; the remaining series
converges absolutely because \(|h(j,H_j)|\le j^2\) and
\(u_j\le r^j\). Its total mass is the preceding coefficient
\(c\), about \(0.6789045671350546\).

The likelihood expansion extends to any \(1\le j\le s\):
\[
 |\mathcal R_{n;j,s}-1-h(j,s)/n|\le8s^4/n^2
                                  \quad(n\ge16s^2).   \tag{8}
\]
Indeed \(|h(j,s)|\le s^2\), the logarithmic remainder costs
at most \(2s^3/n^2\), and the full logarithm has magnitude at
most \(2s^2/n\le1/8\). The exponential estimate from the
preceding note finishes the proof.

For completeness this gives an explicit summable remainder.
Choose \(M\ge m\), \(16M^2\le n\). Put
\[
 V_m=\mathbf E A_m^4=16m^4+48m^3+60m^2+26m,
 \quad a_{m,M}=2^m(3/4)^M,
\]
and \(T_k(M)=\sum_{j>M}j^kr^j\). With the previously enclosed
\(M_4=\sum j^4u_j<15080\),
\[
\begin{split}
 \|G_{n,m}-G_m-B_m/n\|_1
 \le{}&\frac{8(V_m+M_4)}{n^2}
    +(4n+1)[a_{m,M}+T_0(M)]\\
 &+\frac{(9m^2+6m)a_{m,M}+T_2(M)}n.                   \tag{9}
\end{split}
\]
To bound the base-prefix tails, use
\(\mathbf E(4/3)^{A_m}=2^m\) and
\(\mathbf E[A_m^2(4/3)^{A_m}]=(9m^2+6m)2^m\).
For later exits use the earlier expansion at \((j,H_j)\).
Both conditional tails cost at most \(4n\) times their fair
mass. These estimates justify (9), including the unbounded gap
alphabet.

Taking \(M=\lfloor\sqrt n/4\rfloor\), for fixed \(m\),
and then applying the exponential actual-record comparison proves
\[
 \boxed{\nu_n^{[m]}=\sigma^{[m]}+\Gamma_m/n+O_m(n^{-2})
                  \quad\text{in }\ell^1,\qquad
 \Gamma_m=\frac{B_m-c\sigma^{[m]}}q.}                  \tag{10}
\]
The vectors \(\Gamma_m\) have total mass zero and are consistent
under projection. Their variation does admit a linear-depth bound,
which is useful but not enough for an integer-scale restart. Indeed,
write \(D=A_m-2m\), so \(\mathbf E D=0\) and
\(\mathbf E D^2=2m\). From
\[
 h(m,A_m)=\frac{2m+3D-D^2}{4}
\]
and Cauchy--Schwarz,
\[
 \mathbf E|h(m,A_m)|
 \le m+\frac34\sqrt{2m}.
\]
The later-exit part of \(B_m\) has \(\ell^1\) norm at most
\(\sum_{j>m}j^2u_j<13\). Hence
\[
 \|B_m\|_1\le m+\frac34\sqrt{2m}+13.
\]
Since \(|c|\le\|B_m\|_1\), \(q>1/4\), and \(\sigma^{[m]}\)
is a probability vector, the definition of \(\Gamma_m\) gives the
explicit uniform estimate
\[
 \|\Gamma_m\|_1\le 8\left(m+\frac34\sqrt{2m}+13\right).
\]
This confirms consistency across depths with at most linear growth of
the first-order signed response. Combining this with (9) also gives a
uniform first-order expansion on a growing, but still very short,
depth range. If \(m=m(n)=o(n^{1/4})\), choose
\(M=\lfloor\sqrt n/4\rfloor\). Then \(M\ge m\) eventually,
and every term on the right side of (9) is \(o(1/n)\): the
polynomial term is \(O((m^4+1)/n^2)\), while the remaining terms
are bounded by polynomials in \(n,m\) times
\(2^m(3/4)^M+r^M\). The actual-record transfer error is
exponentially small in \(n\), and normalization is safe since
\(q>1/4\). Therefore, uniformly along every such depth sequence,
\[
 \left\|\nu_n^{[m]}-\sigma^{[m]}-\frac{\Gamma_m}{n}\right\|_1
       =o(1/n),\qquad m=o(n^{1/4}).
\]
A finer cancellation may improve this range. In the base-prefix term,
the signed likelihood remainder can be averaged before taking absolute
values. The following exact rational finite checks illustrate this but
do not prove a uniform estimate: summing the negative-binomial prefix
weights times \(|\mathcal R_{n;m,s}-1-h(m,s)/n|\) gives
\[
\begin{array}{c|r|r}
(m,n)&\text{mean absolute remainder}&n^2\text{ times remainder}\\\hline
(1,100)&7.19884572\cdot10^{-5}&0.719885\\
(2,100)&2.10912663\cdot10^{-4}&2.109127\\
(4,100)&7.00470183\cdot10^{-4}&7.004702\\
(8,256)&3.89939446\cdot10^{-4}&25.555072\\
(16,1024)&9.09591613\cdot10^{-5}&95.377594
\end{array}
\]
These are independent finite checks of the scalar base likelihood only;
they omit record conditioning and first-exit tails. Their scale is
consistent with \(O(m^2/n^2)\), rather than the pointwise worst-case
\(O(m^4/n^2)\). That averaged bound is now proved in
[RECORD-RESIDUE-SECOND-ORDER.md](RECORD-RESIDUE-SECOND-ORDER.md). It gives
an \(O((m^2+1)/n^2)\) remainder uniformly for \(m\le n^{1-\delta}\), so the
remainder is \(o(1/n)\) for every \(m=o(n^{1/2})\).
The expansion is not a relative-error assertion about \(\Gamma_m\).
It does not give a finite-variation signed measure on the full
\(3\)-adic space, nor control the expansion at integer-scale depth.

## 5. Relation to changing the gap bias

For positive gaps of weights \(p(1-p)^{a-1}\), let
\(G_{p,m}(z)=\mathbf P_p(F_m=z,R_\infty)\),
\(q_p=\sum_zG_{p,m}(z)\), and
\(\sigma_p^{[m]}=G_{p,m}/q_p\).
These finite projections are twice continuously differentiable
near \(p=1/2\). One direct justification uses
\[
 \mathbf E_p[(7/4)(5/7)^a]=\frac{35p}{8+20p}
                  \le595/596<1
       \quad(15/32\le p\le17/32).
\]
Derivatives of first-exit weights are bounded by a fixed polynomial
in \(j\) times this geometric tail. Base-prefix derivatives are
controlled by geometric gap moments. Termwise differentiation of
the prefix-minus-exits representation is therefore justified.
Continuity and \(q_{1/2}>1/4\) ensure positive normalization
in a neighborhood of \(1/2\).

For a word of length \(j\), total \(s\), put \(D=s-2j\).
At \(p=1/2\), its weight \(w\) satisfies
\[
 w'/w=-2D,\qquad w''/w=4(D^2-s),\qquad
 h(j,s)w=-w''/16-w'/4.
\]
Thus (7) can also be written
\[
 B_m=-\tfrac1{16}G_{p,m}''\big|_{p=1/2}
             -\tfrac14G_{p,m}'\big|_{p=1/2}.           \tag{11}
\]
In particular the central correction includes a second derivative;
it need not equal a single first-order shift of the bias parameter.

## 6. Nonzero correction and failure of a single bias adjustment

Exact residue counts through exit length 2048, with explicit
geometric remainders and a separate prefix-total cutoff, yield
the following approximate values modulo nine. Interval enclosures,
not floating-point signs, are used for the conclusions below.

| Residue | \(\sigma\) | \(\Gamma_2\) | \(D_2=\partial_p\sigma_p|_{1/2}\) |
|---:|---:|---:|---:|
| 1 | 0.311368017 | 0.182587790 | 0.185872922 |
| 2 | 0.199518904 | 0.092212727 | 0.100064323 |
| 4 | 0.145861128 | -0.048849538 | -0.048995127 |
| 5 | 0.187852246 | 0.002196197 | -0.002140389 |
| 7 | 0.102110177 | -0.101255279 | -0.107181139 |
| 8 | 0.053289528 | -0.126891897 | -0.127620590 |

The other residues have zero mass. Projection to residue one
modulo three gives
\[
 0.0324829733946<\Gamma_1(1)<0.0324829733948.
\]
Therefore
\[
 d_{\rm TV}(\nu_n^{[1]},\sigma^{[1]})
                    =\Gamma_1(1)/n+O(n^{-2}),          \tag{12}
\]
so the fixed-depth rate in (6) is sharp. Modulo nine the leading
TV coefficient is \(\tfrac12\sum_z|\Gamma_2(z)|\), enclosed
between 0.2769967137273 and 0.2769967137277.

More strongly, certified intervals give
\[
 |\Gamma_2(1)D_2(5)-\Gamma_2(5)D_2(1)|>3/4000,
 \qquad |D_2(1)|+|D_2(5)|<19/100.
\]
For any real \(\delta\), cancellation of the \(\delta\) terms
and the triangle inequality imply
\[
 \max_{z\in\{1,5\}}|\Gamma_2(z)-\delta D_2(z)|>1/256. \tag{13}
\]
The final rational budget is kernel checked.
If \(p_n\to1/2\), Taylor expansion and (10) consequently give
\[
 \boxed{\liminf_{n\to\infty} n\,
        d_{\rm TV}(\nu_n^{[2]},\sigma_{p_n}^{[2]})
                                    \ge1/256.}        \tag{14}
\]
For bounded \(n(p_n-1/2)\), use convergent subsequences and
(13). If its magnitude tends to infinity on a subsequence, the
nonzero derivative at residue one makes the scaled distance
diverge there. Together these cover every sequence approaching
\(1/2\).

The corrected vector \(\sigma^{[m]}+\Gamma_m/n\) describes
the actual fixed-depth law through error \(O_m(n^{-2})\).
Equation (14) rules out absorbing that correction by a nearby
geometric bias alone. It does not rule out retaining richer
conditional laws, and gives no nonconvergent Collatz trajectory.

## 7. Verification and remaining gap

[RecordResidueResponse.lean](../lean/RecordResidueResponse.lean)
checks peak-ratio budgets, likelihood and derivative identities,
normalization arithmetic, and the finite determinant obstruction.
The independent Python verifier tracks first exits in two ways,
with their residues, and bounds all omitted tails explicitly.
It also compares exact central residue counts with the signed
approximation and replays canonical actual words separately.

Run `cargo run --release --locked --bin verify-record-residue-response -- --threads 16`.
See the [verification record](../results/record-residue-response/verification.json)
for the evidence scopes. Stopping probabilities, differentiability,
the complete TV theorems and asymptotic limits remain written.

Controlling \(m=o(n)\) digits leaves many integer digits at the
new height uncontrolled. These results do not justify an arbitrary
future parity window or a restart that covers every exceptional
history. The positive-integer conjecture remains unresolved.
