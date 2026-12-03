# Central record residues: the second-order remainder is quadratic in depth

**Status, 2026-11-21: written probability theorem with independent exact
finite checks; no new kernel proof. Collatz remains unresolved.** This note
sharpens the growing-depth range of the signed first-order expansion in
[RECORD-RESIDUE-RESPONSE.md](RECORD-RESIDUE-RESPONSE.md) from
\(m=o(n^{1/4})\) to \(m=o(n^{1/2})\). It uses neither Tao's mixing theorem
nor premise (J). Like the preceding note, it concerns canonical word
populations, not every deterministic orbit.

## 1. Statement

Retain the notation of the preceding note: fair positive gaps \(a_i\) with
\(\mathbf P(a_i=k)=2^{-k}\), totals \(A_j\), the likelihood
\[
 \mathcal R_{n;m,s}=\frac{\mathbf P(A_{n-m}=2n-s)}{p_n},\qquad
 p_n=\mathbf P(A_n=2n),
\]
\(h(m,s)=(2m+3D-D^2)/4\) with \(D=s-2m\), the stationary projection
\(\sigma^{[m]}\), the central actual law \(\nu_n^{[m]}\), and the signed
first-order vector \(\Gamma_m=(B_m-c\sigma^{[m]})/q\) from its (10).

The preceding note bounds the base-prefix remainder pointwise, by
\(8s^4/n^2\), and therefore needs \(m=o(n^{1/4})\). That worst case is
approached only at atypical totals. Averaging over the prefix law before
taking the worst case removes two powers of \(m\).

**Theorem.** There is an absolute constant \(C\) with the following
property. For every \(\delta\in(0,1)\) there is \(n_\delta\) such that for
all \(n\ge n_\delta\) and \(1\le m\le n^{1-\delta}\),
\[
 \boxed{\left\|\nu_n^{[m]}-\sigma^{[m]}-\frac{\Gamma_m}{n}\right\|_1
        \le C\,\frac{m^2+1}{n^2}.}                         \tag{1}
\]
In particular the remainder is \(o(1/n)\) whenever \(m=o(n^{1/2})\).

The base-prefix part of the unnormalized estimate is Proposition 4
below, with the explicit constant \(189\); normalization multiplies it by
at most \(1/Q'\le8\). The checks in Section 6 give about \(0.35\) to
\(0.40\) for that part. This is consistent with order \(m^2\) for the base
likelihood, but no matching lower bound is proved.

## 2. An exact product form of the likelihood

**Lemma 1.** Let \(N=n-m\ge2\) and \(D=s-2m\ge-m\). Then
\(\mathcal R_{n;m,s}=\Lambda_{n,m}\Phi_N(D)\), where
\[
 \Lambda_{n,m}=\prod_{k=N+1}^{n}\frac{2k}{2k-1},
\]
\[
 \Phi_N(D)=\prod_{i=0}^{D-1}\Bigl(1-\frac{i-1}{2N-1-i}\Bigr)
 \quad(0\le D\le N),\qquad
 \Phi_N(-d)=\prod_{i=1}^{d}\Bigl(1-\frac{i+1}{2N+2i}\Bigr)
 \quad(d\ge1),
\]
and \(\mathcal R_{n;m,s}=0\) for \(D>N\).

*Proof.* \(\mathbf P(A_N=t)=\binom{t-1}{N-1}2^{-t}\). First,
\(\mathcal R=(p_N/p_n)\cdot\mathbf P(A_N=2N-D)/\mathbf P(A_N=2N)\), and
\(p_k=b_k/2\) with \(b_{k-1}/b_k=2k/(2k-1)\) gives \(p_N/p_n=\Lambda_{n,m}\).
For \(D\ge0\), \(\binom{a-1}{b}/\binom ab=(a-b)/a\) applied \(D\) times
gives
\(\binom{2N-1-D}{N-1}/\binom{2N-1}{N-1}=\prod_{i<D}(N-i)/(2N-1-i)\).
Multiplying by \(2^D\) gives \(\Phi_N(D)\). For \(D=-d<0\),
\(\binom{a+1}b/\binom ab=(a+1)/(a+1-b)\) gives
\(\prod_{i=1}^d(2N-1+i)/(N+i)\), and multiplying by \(2^{-d}\) gives
\(\Phi_N(-d)\). For \(D>N\) the total \(2N-D\) is below \(N\). \(\square\)

The leading terms reproduce \(h\). Indeed
\(\sum_{i<D}(i-1)=(D^2-3D)/2\) and \(\sum_{i=1}^d(i+1)=(d^2+3d)/2\), so in
both cases
\[
 \frac hn=\frac m{2n}-\frac{D^2-3D}{4n}.                    \tag{2}
\]

## 3. A pointwise logarithmic bound

**Lemma 2.** Let \(N=n-m\ge2\) and \(-m\le D\le N/2\). Write
\(L=\log\mathcal R_{n;m,2m+D}\). Then
\[
 \Bigl|L-\frac hn\Bigr|\le\varepsilon(D):=
 \frac{m^2}{4N^2}+\frac{(2m+|D|)(D^2+2)}{4nN}
 +\frac{(|D|+2)^3}{3N^2}.                                  \tag{3}
\]

*Proof.* We use \(0\le-\log(1-x)-x\le x^2\) for \(0\le x\le1/2\), and
\(|\log(1-x)+x|\le x^2\) for \(|x|\le1/2\).

*The factor \(\Lambda\).* With \(x=1/(2k)\),
\[
 0\le\log\Lambda_{n,m}-\frac m{2n}
 \le\sum_{k=N+1}^{n}\frac{n-k}{2kn}+\sum_{k=N+1}^n\frac1{4k^2}
 \le\frac{m(m-1)}{4Nn}+\frac m{4N^2}\le\frac{m^2}{4N^2}.
\]

*The factor \(\Phi\), \(D\ge1\).* Put \(x_i=(i-1)/(2N-1-i)\). Since
\(i\le N/2\), we have \(2N-1-i\ge N\) and \(|x_i|\le1/3\). Then
\[
 \log\Phi_N(D)+\frac{D^2-3D}{4n}
 =\sum_{i<D}\bigl[\log(1-x_i)+x_i\bigr]
  +\sum_{i<D}\Bigl[\frac{i-1}{2n}-x_i\Bigr].
\]
The second summand equals \(-(i-1)(2m+1+i)/(2n(2N-1-i))\). Its absolute
value is at most \(|i-1|(2m+D)/(2nN)\), and
\(\sum_{i<D}|i-1|\le(D^2+2)/2\). The first sum is at most
\(\sum_{i<D}(i-1)^2/N^2\le(D+2)^3/(3N^2)\).

*The factor \(\Phi\), \(D=-d<0\).* Put \(y_i=(i+1)/(2N+2i)\le1/2\). Then
\(|(i+1)/(2n)-y_i|=(i+1)|i-m|/(n(2N+2i))\le(i+1)m/(2nN)\), whose sum over
\(i\le d\) is \(m(d^2+3d)/(4nN)\le(2m+d)(d^2+2)/(4nN)\). Also
\(\sum y_i^2\le(d+2)^3/(12N^2)\). Combining with (2) proves (3).
\(\square\)

## 4. Moments and tails of the prefix total

Let \(D=A_m-2m\), a sum of \(m\) independent copies of \(X=a-2\). From
\(\sum k^j2^{-k}=2,6,26,150\) for \(j=1,\ldots,4\),
\[
 \mathbf EX=0,\quad\mathbf EX^2=2,\quad\mathbf EX^3=6,\quad
 \mathbf EX^4=38,
\]
hence \(\mathbf ED^2=2m\), \(\mathbf ED^3=6m\) and
\(\mathbf ED^4=12m^2+26m\). Expanding
\((2m+3D-D^2)^2\) gives the exact value
\[
 \mathbf E\,h(m,A_m)^2=\frac{m^2+m}2.                       \tag{4}
\]
Also \(\mathbf E|D|^3\le(\mathbf ED^2\,\mathbf ED^4)^{1/2}\le8.8m^{3/2}\).

*Tail.* \(\log\mathbf Ee^{\theta X}=f(\theta)=-\theta-\log(2-e^\theta)\),
with \(f(0)=f'(0)=0\) and \(f''(\theta)=2e^\theta/(2-e^\theta)^2\), which
increases with \(\theta\). Its value at \(1/4\) is below \(5.01\), and its
value at zero is \(2\). Thus \(f(\theta)\le3\theta^2\) on \([0,1/4]\) and
\(f(\theta)\le\theta^2\) on \([-1/4,0]\). The Chernoff bound with
\(\theta=\min(1/4,t/(6m))\), respectively \(\min(1/4,t/(2m))\), gives
\[
 \mathbf P(|D|\ge t)\le2\exp\bigl(-\min(t^2/(12m),\,t/8)\bigr).   \tag{5}
\]

## 5. The averaged bound and the theorem

**Proposition 4.** For \(\delta\in(0,1)\) there is \(n_\delta\) such that
for \(n\ge n_\delta\) and \(1\le m\le n^{1-\delta}\),
\[
 \mathbf E\Bigl|\mathcal R_{n;m,A_m}-1-\frac{h(m,A_m)}n\Bigr|
 \le189\,\frac{m^2+1}{n^2}+7\exp\bigl(-n^{\delta/4}/24\bigr).    \tag{6}
\]

*Proof.* Put \(t=\sqrt{m+1}\,n^{\delta/4}\) and \(G=\{|D|\le t\}\). On
\(G\), with \(m\le n^{1-\delta}\), each term of \(\varepsilon(D)\) tends
to zero uniformly. For example \(2mD^2/(4nN)\le4n^{-3\delta/2}\) once
\(N\ge n/2\). So for large \(n\), every point of \(G\) has \(|D|\le N/2\)
and \(\varepsilon(D)\le1\).

By (1) of the preceding note, \(\mathcal R\le2\) whenever
\(n/(n-m-1)\le4\). Hence \(|e^L-1-L|\le\tfrac12L^2\max(1,e^L)\le L^2\).
On \(G\), Lemma 2 then gives
\[
 \Bigl|\mathcal R-1-\frac hn\Bigr|\le L^2+\varepsilon
 \le\frac{2h^2}{n^2}+2\varepsilon^2+\varepsilon
 \le\frac{2h^2}{n^2}+3\varepsilon.
\]
By (4), \(2\mathbf Eh^2/n^2=(m^2+m)/n^2\le1.5(m^2+1)/n^2\). Using
\(N\ge n/2\), the moments of Section 4, \(m^{3/2}\le(m^2+m)/2\) and
\(m\le(m^2+1)/2\), the three terms of \(\mathbf E\varepsilon\) are at
most \(1\), \(6.8\) and \(54.4\) times \((m^2+1)/n^2\). So
\(3\mathbf E\varepsilon\le186.6(m^2+1)/n^2\).

Off \(G\), \(|\mathcal R-1-h/n|\le3+|h|/n\). Cauchy–Schwarz with (4) and
(5) bounds this contribution by
\((18+(m^2+m)/n^2)^{1/2}\sqrt2\,e^{-n^{\delta/4}/24}\le7e^{-n^{\delta/4}/24}\).
\(\square\)

*Proof of the theorem.* In the proof of (9) of the preceding note,
\(G_{n,m}-G_m-B_m/n\) is a sum of two parts. The base-prefix part is the
vector
\[
 z\mapsto\mathbf E\bigl[(\mathcal R_{n;m,A_m}-1-h(m,A_m)/n)
         \,1_{R_m,F_m=z}\bigr],
\]
whose \(\ell^1\) norm is at most the left side of (6). The exit part is
bounded there by \(8M_4/n^2+(4n+1)T_0(M)+T_2(M)/n\), with
\(M=\lfloor\sqrt n/4\rfloor\), and does not involve \(m\). That bound
remains valid when \(m>M\): the exit sum runs over \(j>m\), each term is
covered either by the expansion at \((j,H_j)\) for \(j\le M\) or by the
tail for \(j>M\), and the range of \(j\) only shrinks as \(m\) grows. The
condition \(M\ge m\) in (9) serves only its base-prefix terms. Replacing only
the base-prefix estimate gives
\[
 \|G_{n,m}-G_m-B_m/n\|_1\le C_1\frac{m^2+1}{n^2}
\]
for \(n\ge n_\delta\), \(m\le n^{1-\delta}\).

For normalization, write \(G'=G^{E}_{n,m}\) for the actual-record vector,
with \(\|G_{n,m}-G'\|_1\le\chi_n\), and \(Q'=|G'|\). This total does not
depend on \(m\). The case \(m=1\) gives \(Q'=q+c/n+e\) with
\(|e|=O(n^{-2})\). Put \(E=G'-q\sigma^{[m]}-B_m/n\). Then
\[
 Q'\Bigl(\nu_n^{[m]}-\sigma^{[m]}-\frac{\Gamma_m}n\Bigr)
 =-e\sigma^{[m]}+\frac{B_m}n\cdot\frac{q-Q'}q
  +\frac{c\,\sigma^{[m]}(Q'-q)}{qn}+E.
\]
The preceding note's linear bound
\(\|B_m\|_1\le m+\tfrac34\sqrt{2m}+13\) and \(Q'\ge q/2>1/8\) give (1).
\(\square\)

## 6. Exact finite checks

[`src/bin/verify-record-residue-second-order.rs`](../src/bin/verify-record-residue-second-order.rs),
paired with the Rust binary
[`src/bin/verify-record-residue-second-order.rs`](../src/bin/verify-record-residue-second-order.rs),
writes [results](../results/record-residue-second-order/verification.json).
Both use only integer arithmetic: exact rationals and 256-bit fixed-point
intervals with directed rounding. Every check is therefore rigorous, and
the two implementations must agree byte for byte.

The verifier checks Lemma 1 against binomial ratios in exact rationals. It
checks (3) at every admissible \(D\) for five \((m,n)\) pairs, 1,188
points in all, using interval logarithms; the largest ratio to the bound is
below \(0.7832\). It checks the moment identities and (4) exactly, and
\(f''(1/4)<5.0097\). It encloses the mean absolute remainder with rigorous
interval sums and bounds the omitted tails in closed form. The five pairs
of the preceding note's table are reproduced to every printed digit. Some
values:
\[
\begin{array}{r|r|r}
 (m,n)&n^2\,\mathbf E|\mathcal R-1-h/n|&\text{divided by }m^2+1\\\hline
 (1,10^5)&0.7085&0.3542\\
 (4,10^5)&6.758&0.3975\\
 (16,10^5)&94.33&0.3670\\
 (1,10^6)&0.7085&0.3542\\
 (16,10^6)&94.32&0.3670
\end{array}
\]
An interval sweep over \(n=10^4,10^5,10^6\), with \(m\) from \(1\) to
\(\lfloor n^{0.7}\rfloor\) (up to \(m=15848\)), encloses the same ratio
between \(0.3506\) and \(0.3976\), each to within \(10^{-6}\), tails
included. These are checks of the scalar base likelihood. They do not
evaluate record events, the exit part or the constant \(C\).

## 7. Scope

The useful range of (1) is \(m=o(n^{1/2})\), where the remainder is
\(o(1/n)\). For \(n^{1/2}\ll m\le n^{1-\delta}\) the remainder bound
\(Cm^2/n^2\) exceeds \(1/n\). The only lower bound available,
\(\|\Gamma_m\|_1\ge\|\Gamma_1\|_1\approx0.065\) by contraction under
projection, does not show that \(\Gamma_m/n\) dominates there. The theorem
does not reach integer-scale depth. The zeroth-order comparison, (6) of the
preceding note, was already \(O((m+1)/n)\) for \(m=o(n)\). The vectors
\(\Gamma_m\) have only an upper bound linear in \(m\), so (1) is not a
relative-error statement.
No finite-variation signed measure on the full \(3\)-adic space is
asserted. Nothing here controls an individual orbit, a suitable restart,
nontrivial cycles or divergence.
