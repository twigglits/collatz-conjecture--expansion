# Survivor counts beyond the horizon for almost every length

**Status, 2026-11-27, record and review 2026-11-30: two written theorems
with explicit constants and one corollary, with exact finite support. Not a
Collatz proof.** Theorems 1 and 2 and Corollary 3 below are written
mathematics without independent human review. An independent model referee
(not a human) re-derived Sections 1 to 4 and 6, the lemmas of the
continuation note that they cite and the quoted lower bound for the
survivor count, checked them by exact brute force at small sizes, and found
no error and no gap; its seven minor findings (an exponent written as 0.95
instead of \(\gamma\), a missing \(O\), an unstated step, Lemma 6 stated for
one function at a time, the range of the \(2^{43}\) claim, and two loose
sentences in Section 6) are fixed. They rest on Lemmas 1, 2, 3 and 9 and on the proof of
Theorem 10 of [the continuation note](SURVIVOR-BINARY-CONTINUATION.md),
which are written mathematics of the same standing, and on one lower bound
for the survivor count from Section 7.4 of
[the collision note](SURVIVOR-COLLISION-CRITERION.md). The finite
statements of Section 5 are certified by a native Rust computation in exact
integer and rational arithmetic; see
[the verification record](../results/survivor-count-most-lengths/verification.json).
Nothing here is kernel checked. The positive-integer Collatz conjecture
remains unresolved.

Let \(M(t,L)\) be the number of integers \(0\le N<2^t\) whose first
\(t+L\) parities under the shortcut map form a coefficient survivor. The
residue sieve gives \(M(t,L)\le\#G_t\) and nothing more, because the count
depends on where the least element of each survivor class lies. The
continuation note reduced \(M(t,L)\) to Fourier coefficients of single
classes (Proposition 8 there) and certified it at the two lengths 400 and
1000, given the Erdős–Turán inequality. The collision note showed that an
upper bound at a depth \(L\) proportional to \(t\) would lower the exponent
of the survivor count. This note proves the first statement about
\(M(t,L)\) in this repository that holds for infinitely many lengths.

- **Written, unconditional.** For \(T\le t<2T\) the mean square of the
  Fourier coefficients of the single classes \(G_{t,k}\), weighted by the
  class sizes, is at most \(T^{-\gamma+o(1)}2^L\), with
  \(\gamma=0.94995\ldots\) (Theorem 1). This is the
  class-resolved form of Theorem 10 of the continuation note and has the
  same proof with one more use of Cauchy–Schwarz. Smoothing at the scale of
  one more block of binary digits turns it into a bound for the mean square
  of the relative deviation of \(M(t,L)\) from the density prediction
  \(\#G_{t+L}/2^L\), with explicit constants (Theorem 2). Hence, for every
  \(c<0.4517\) there is \(\kappa>0\) such that, for all lengths \(t\)
  outside a set with \(O(X^{1-\kappa})\) elements below \(X\),
  \(M(t,L)=(1+O(t^{-\kappa}))\,\#G_{t+L}/2^L\) for all
  \(1\le L\le c\log_2t\) (Corollary 3).
- **Certified, finite.** The exact counts \(M(t,L)\) for
  \(16\le t\le36\) and \(L\le8\): in every case the deviation from the
  prediction is smaller than the square root of the prediction. The
  deterministic steps of the proof of Theorem 2 in exact rational
  arithmetic at twelve triples \((t,L,r)\), the integer statements behind
  Theorem 1, and the exact value of the bound of Theorem 2 at
  \(T=2^{40},\dots,2^{1000}\). For \(L=1\) and \(T=2^j\) the bound is above
  one for \(j\le42\) and below one for every \(43\le j\le400\); larger depths
  need larger \(T\).
- **Limits.** Nothing is proved here for any individual length.
  (**Update, 2026-12-01:** for each fixed \(L\),
  [the decay note](SURVIVOR-DECAY-EVERY-LENGTH.md) proves
  \(M(t,L)/P(t,L)\to1\) at every length, without a rate; it uses
  inequality (3.5) below.) The depth is
  logarithmic in \(t\), and the criterion of the collision note needs a
  depth proportional to \(t\). The statements hold verbatim for \(3x-1\).
  They count exponentially many starts and cannot see a bounded number of
  them, so they say nothing about cycles or divergent trajectories.

## 1. Setting and statements

Let \(T\), \(G_t\), \(G_{t,k}\), \(N_w\), \(v_w\), \(X_w\), \(k_{\min}\),
\(\beta=\log_23\) and \(e(x)\) be as in Sections 1 to 3 and 9 of the
continuation note. As there, \(T\) is the map in \(T(n)\) and \(T^i(n)\)
and a window parameter otherwise. For \(w\in G_{t,k}\) and \(L\ge1\),
\[
 y_w=\frac{X_w\bmod2^{t+L}}{2^{t+L}},\qquad
 j_L(w)=\lfloor2^Ly_w\rfloor,\qquad X_w\bmod2^t=N_w,            \tag{1.1}
\]
and the parity word \(u(w)\in\{0,1\}^L\) of \(v_w\), the continuation of
the least start \(N_w\), is the image of \(j_L(w)\) under a bijection that
depends on \(k\) and \(L\) only (Lemmas 1 and 2 there). Write
\(n_{t,k}=\#G_{t,k}\) and
\[
 F_{t,k}(h;L)=\sum_{w\in G_{t,k}}e\Bigl(\frac{hX_w}{2^{t+L}}\Bigr)
 =\sum_{w\in G_{t,k}}e(hy_w).
\]

**The count.** For an integer \(N\ge0\) let \(\sigma(N)\) be the least
\(i\ge1\) such that the parity word of \(N\) of length \(i\) is not a
coefficient survivor, and \(\sigma(N)=\infty\) if there is none. Then
\[
 M(t,L)=\#\{0\le N<2^t:\ \sigma(N)>t+L\}
       =\#\{w\in G_t:\ w\,u(w)\in G_{t+L}\}.
\]
The set \(\{N:\sigma(N)>s\}\) is a union of \(\#G_s\) residue classes
modulo \(2^s\). Its natural density is \(\#G_s/2^s\), and a segment
\([0,X)\) with \(X\) much larger than \(2^s\) contains
\((1+o(1))X\#G_s/2^s\) of its elements. \(M(t,L)\) is the number of its
elements in \([0,2^{s-L})\) for \(s=t+L\), a segment shorter than the
modulus. The **density prediction** is
\[
 P(t,L)=\frac{\#G_{t+L}}{2^L}.
\]

**Suffix sets.** For \(\lambda\ge1\) and \(w\in G_{s,k}\) let
\(A_\lambda(s,k)\) be the set of \(u\in\{0,1\}^\lambda\) with
\(wu\in G_{s+\lambda}\). It depends on \(s\), \(k\) and \(\lambda\) only:
the condition is \(3^{k+m_j}>2^{s+j}\) for every prefix of \(u\) of length
\(j\) with \(m_j\) ones. Let \(A_{\lambda,m}(s,k)\) be its subset of words
with \(m\) ones.

**The class-resolved mean square.** For an integer \(h\) and \(L\ge0\) put
\[
 E_t(h;L)=\frac1{\#G_t}\sum_{k:\ n_{t,k}>0}\frac{|F_{t,k}(h;L)|^2}{n_{t,k}} .
\]
Then \(0\le E_t\le1\), \(E_t(-h;L)=E_t(h;L)\), and by Cauchy–Schwarz
\(|S_t(h;L)|^2\le E_t(h;L)\) for the coefficient
\(S_t=\sum_kF_{t,k}/\#G_t\) of the continuation note. Since
\(X_w\bmod2^{t+L-1}\) is the reduction of \(X_w\bmod2^{t+L}\),
\[
 E_t(2h;L)=E_t(h;L-1)\qquad(L\ge1).                              \tag{1.2}
\]

**Theorem 1.** Let \(h\) be odd, \(L\ge1\), \(T\ge16\),
\(\ell=\lceil\log_2T\rceil+2\) and \(J=\lceil4.1\log_2T\rceil+8\). Then
\[
 \sum_{t=T}^{2T-1}E_t(h;L)\ \le\ c_1\,\frac{2^{\ell+L}}{\#G_\ell}+1,
 \qquad c_1=2(J+1)(\ell+1)\Bigl(\frac{\ell(\ell+3)}2+1\Bigr).
\]
The same bound holds for every integer \(h\) that is not divisible by
\(2^L\).

**Theorem 2.** Let \(T\ge16\), \(L\ge1\) and \(0\le r\le T-1\), and let
\(\ell\) and \(c_1\) be as in Theorem 1. Then
\[
 \frac1T\sum_{t=T}^{2T-1}\Bigl(\frac{M(t,L)}{P(t,L)}-1\Bigr)^2
 \ \le\ \frac{2^{2L+r+3}}{3\,T\,\#G_L}
        \Bigl(c_1\,\frac{2^{\ell+L}}{\#G_\ell}+1\Bigr)
        +\frac{2^{2L+3}}{(\#G_L\,\#G_{r+1})^2}.
\]

**Corollary 3.** Let \(\gamma=H(\log_32)=0.94995\ldots\) be the exponent
of the survivor count and
\[
 c_0=\frac{\gamma^2}{1+2\gamma-\gamma^2}=0.45177\ldots
\]

1. For every \(c<c_0\) there are \(\kappa>0\) and \(T_0\) such that for all
   \(T\ge T_0\) and all integers \(1\le L\le c\log_2T\)
   \[
    \frac1T\sum_{t=T}^{2T-1}\Bigl(\frac{M(t,L)}{P(t,L)}-1\Bigr)^2\le T^{-\kappa}.
   \]
2. For every \(c<c_0\) there are \(\kappa'>0\) and \(C\) such that for
   every \(X\ge2\) the number of lengths \(t\le X\) with
   \[
    \Bigl|\frac{M(t,L)}{P(t,L)}-1\Bigr|>t^{-\kappa'}
    \quad\text{for some integer }1\le L\le c\log_2t
   \]
   is at most \(CX^{1-\kappa'}\).

So for all lengths outside a set of density zero the number of starts
below \(2^t\) that survive \(L\) further steps is asymptotic to the density
prediction, uniformly in \(L\le c\log_2t\).

## 2. Proof of Theorem 1

The proof is that of Theorem 10 of the continuation note, with the
classes kept apart.

**Lemma 4 (prefix and suffix).** Let \(t=t'+\ell\) with \(t',\ell\ge1\),
\(L\ge0\) and \(h\) an integer. For \(A\subset\{0,1\}^\ell\) put
\(\Phi_A(g)=\sum_{u\in A}e(gX_u/2^{\ell+L})\), and let
\(g_{k'}=h3^{-k'}\bmod2^{\ell+L}\). Then for every \(k\)
\[
 F_{t,k}(h;L)=\sum_{k'+m=k}\Phi_{A_{\ell,m}(t',k')}(g_{k'})\,
              F_{t',k'}(h;L+\ell),
 \qquad
 n_{t,k}=\sum_{k'+m=k}n_{t',k'}\,\#A_{\ell,m}(t',k').           \tag{2.1}
\]
Consequently
\[
 E_t(h;L)\le\sum_{k'}p_t(k')\,R_{A_\ell(t',k')}(g_{k'}),        \tag{2.2}
\]
where \(p_t(k')=n_{t',k'}\,\#A_\ell(t',k')/\#G_t\) is a probability vector
and, for \(A\subset\{0,1\}^\ell\) with \(A_m\) its set of words with \(m\)
ones,
\[
 R_A(g)=\frac1{\#A}\sum_{m:\ A_m\ne\emptyset}\frac{|\Phi_{A_m}(g)|^2}{\#A_m}
 \ \in[0,1].
\]

*Proof.* Every \(w\in G_{t,k}\) is \(w'u\) for exactly one pair
\(w'\in G_{t',k'}\), \(u\in A_{\ell,m}(t',k')\) with \(k'+m=k\), because a
prefix of a survivor is a survivor. This gives the second identity. By
part 1 of Lemma 9 of the continuation note,
\(X_w=X_{w'}+2^{t'}3^{-k'}X_u\) in \(\mathbf Z_2\). Since
\(h3^{-k'}\equiv g_{k'}\pmod{2^{\ell+L}}\),
\[
 hX_w\equiv hX_{w'}+2^{t'}\,g_{k'}X_u\pmod{2^{t'+\ell+L}},
\]
so \(e(hX_w/2^{t+L})=e(hX_{w'}/2^{t'+\ell+L})\,e(g_{k'}X_u/2^{\ell+L})\).
Summing over \(w'\) and \(u\) for fixed \((k',m)\) gives the first
identity. Now bound \(|F_{t',k'}|\) by \(n_{t',k'}\) and apply
Cauchy–Schwarz with the weights \(n_{t',k'}\#A_{\ell,m}(t',k')\), which add
up to \(n_{t,k}\):
\[
 \frac{|F_{t,k}(h;L)|^2}{n_{t,k}}
 \le\sum_{k'+m=k}n_{t',k'}\,
    \frac{|\Phi_{A_{\ell,m}(t',k')}(g_{k'})|^2}{\#A_{\ell,m}(t',k')},
\]
the sum being over the pairs with \(A_{\ell,m}(t',k')\) nonempty. Summing
over \(k\) and dividing by \(\#G_t\) gives (2.2). The weights \(p_t(k')\)
add up to one by the second identity of (2.1), and \(R_A\le1\) because
\(|\Phi_{A_m}|\le\#A_m\). \(\square\)

*Proof of Theorem 1.* Fix \(t\in[T,2T)\) and put \(t'=t-\ell\). Since
\(\ell<\log_2T+3<T\), \(t'\ge1\). For \(w'\in G_{t',k'}\) the condition
\(u\in A_\ell(t',k')\) is \(\eta>j-m\beta\) for every prefix of \(u\) of
length \(j\) with \(m\) ones, where \(\eta=k'\beta-t'>0\). There are
\(\ell(\ell+3)/2\) thresholds \(j-m\beta\) with \(1\le j\le\ell\) and
\(0\le m\le j\), so the family \(\mathcal A_\ell\) of all sets
\(A_\ell(t',k')\) has at most \(\ell(\ell+3)/2+1\) members. Each contains
\(G_\ell\), because the concatenation of two survivors is a survivor. Let
\(R^*(g)=\max_{A\in\mathcal A_\ell}R_A(g)\le1\). By (2.2),
\[
 E_t(h;L)\le\sum_{k'}p_t(k')\,R^*(g_{k'}).                       \tag{2.3}
\]
By part 2 of Lemma 9 there, applied to each nonempty \(A_m\),
\(\sum_{g\bmod2^{\ell+L}}|\Phi_{A_m}(g)|^2=2^{\ell+L}\#A_m\). So
\[
 \sum_{g\bmod2^{\ell+L}}R^*(g)\le\sum_{A\in\mathcal A_\ell}\frac{(\ell+1)2^{\ell+L}}{\#A}
 \le\Bigl(\frac{\ell(\ell+3)}2+1\Bigr)(\ell+1)\frac{2^{\ell+L}}{\#G_\ell}. \tag{2.4}
\]
The rest is as in the continuation note. By parts 3 and 5 of Lemma 9,
\(n_{t',k'}\le\binom{t'}{k'}\le(3/5)^{k'-k_{\min}(t')}\binom{t'}{k_{\min}(t')}\)
and \(\#G_t\ge n_{t',k_{\min}(t')}\ge\binom{t'}{k_{\min}(t')}/t'\), so
\(p_t(k')\le t'2^\ell(3/5)^{k'-k_{\min}(t')}\). With \(t'<2T\) and
\(2^\ell<8T\), the sum of \(p_t(k')\) over \(k'>k_{\min}(t')+J\) and over
the \(T\) values of \(t\) is at most
\(2T\cdot8T\cdot\tfrac52(3/5)^{J+1}\cdot T=40T^3(3/5)^{J+1}\le1\), because
\(J+1\ge4.1\log_2T+9\) and \((3/5)^{4.1}<1/8\). For the other classes,
\(k_{\min}(t-\ell)\in[k'-J,k']\) holds for at most \(2(J+1)\) values of
\(t\), because \(k_{\min}\) takes each value at most twice. Only
\(k'\le t'\) carry mass, since \(p_t(k')=0\) for \(k'>t'\), and
\(t'\le2T-1-\ell<2T\); the window \([k_{\min}(t'),k_{\min}(t')+J]\) may
reach beyond \(2T\), but its part above \(t'\) contributes nothing. With
(2.3),
\[
 \sum_{t=T}^{2T-1}E_t(h;L)\le2(J+1)\sum_{1\le k'<2T}R^*(g_{k'})+1 .
\]
The order of \(3\) modulo \(2^{\ell+L}\) is \(2^{\ell+L-2}\ge2T\) and \(h\)
is odd, so the residues \(g_{k'}\), \(1\le k'<2T\), are distinct, and the
sum over \(k'\) is at most (2.4). This is the bound for odd \(h\).

If \(h=2^ah'\) with \(h'\) odd and \(1\le a<L\), then
\(E_t(h;L)=E_t(h';L-a)\) by (1.2), and the bound for \((h',L-a)\) is at
most the bound for \(L\). \(\square\)

## 3. Proof of Theorem 2

**Lemma 5 (admissible sets).** Let \(t,L\ge1\). For every \(k\) there is a
set \(J_{t,k}\subset\{0,\dots,2^L-1\}\) with
\(a_{t,k}=\#J_{t,k}=\#A_L(t,k)\) elements such that, for
\(w\in G_{t,k}\), \(w\,u(w)\in G_{t+L}\) exactly when
\(j_L(w)\in J_{t,k}\). Moreover \(\sum_kn_{t,k}a_{t,k}=\#G_{t+L}\).

*Proof.* Whether \(wu\) is a survivor depends on \(u\) and \((t,k)\)
only, and \(u(w)\) is the image of \(j_L(w)\) under a bijection that
depends on \(k\) and \(L\) only. Let \(J_{t,k}\) be the preimage of
\(A_L(t,k)\). Every survivor of length \(t+L\) is \(wu\) for exactly one
\(w\in G_t\) and \(u\in A_L(t,k)\). \(\square\)

Let \(f_{t,k}\) be the indicator function on \(\mathbf R/\mathbf Z\) of
the union of the blocks \([j2^{-L},(j+1)2^{-L})\), \(j\in J_{t,k}\). By
(1.1) and Lemma 5,
\[
 M(t,L)=\sum_k\sum_{w\in G_{t,k}}f_{t,k}(y_w).                    \tag{3.1}
\]

**The kernel.** Let \(r\ge0\), \(\delta=2^{-(L+r+1)}\), and let
\(K(y)=\max(0,\delta-|y|)/\delta^2\) on \(\mathbf R/\mathbf Z\), the
triangular density of half-width \(\delta\le1/4\). Then
\[
 \hat K(h)=\Bigl(\frac{\sin\pi h\delta}{\pi h\delta}\Bigr)^2\ge0,\qquad
 \sum_{h\in\mathbf Z}\hat K(h)^2=\int K^2=\frac2{3\delta},      \tag{3.2}
\]
and \((K*K)(y)=B(|y|/\delta)/\delta\) with \(B(u)=\tfrac23-u^2+\tfrac12u^3\)
for \(0\le u\le1\), \(B(u)=(2-u)^3/6\) for \(1\le u\le2\) and \(B(u)=0\)
for \(u\ge2\).

**Lemma 6 (smoothing).** Let \(t\ge r+1\) and let
\[
 B_{t,r}=\{w\in G_t:\ N_w<2^{t-r-1}\ \text{or}\ N_w>2^t-2^{t-r-1}\}.
\]
Then \(\#B_{t,r}\le2\,\#G_{t-r-1}\le2\,\#G_t/\#G_{r+1}\). For every
function \(f\) on \(\mathbf R/\mathbf Z\) with values in \([0,1]\) that is
constant on every block \([j2^{-L},(j+1)2^{-L})\), \(|f*K-f|\le1\), and
\((f*K)(y_w)=f(y_w)\) for all \(w\in G_t\setminus B_{t,r}\). The set
\(B_{t,r}\) does not depend on \(f\) or \(L\), so one set serves all the
functions \(f_{t,k}\) at once.

*Proof.* Both \(f\) and \(f*K\) take values in \([0,1]\). By (1.1),
\(y_w=j_L(w)2^{-L}+N_w2^{-(t+L)}\), so \(y_w\) lies at distance
\(N_w2^{-(t+L)}\) from the left end of its block and at distance
\((2^t-N_w)2^{-(t+L)}\) from the right end. If both are at least
\(\delta\), then \(f\) is constant on the support of \(K\) around \(y_w\)
and \((f*K)(y_w)=f(y_w)\). Otherwise \(N_w<2^{t-r-1}\) or
\(N_w>2^t-2^{t-r-1}\), that is, \(w\in B_{t,r}\). In the first case the binary digits of \(N_w\) at
the positions \(t-r-1,\dots,t-1\) are all zero, in the second they are all
one. In both cases \(w\) is determined by \(N_w\bmod2^{t-r-1}\), that is,
by its prefix of length \(t-r-1\), which is a survivor. So at most
\(2\,\#G_{t-r-1}\) words are of this kind, and
\(\#G_{t-r-1}\,\#G_{r+1}\le\#G_t\) by part 4 of Lemma 9 of the
continuation note, with \(\#G_0=1\). \(\square\)

**Lemma 7 (one class).** Let \(t,L\ge1\), \(r\ge0\), \(k\) with
\(n=n_{t,k}>0\), and let \(f\) be the indicator function of a union of
\(a\) blocks \([j2^{-L},(j+1)2^{-L})\). Put
\[
 Q_k=\sum_{h\in\mathbf Z}\hat K(h)^2|F_{t,k}(h;L)|^2,\qquad
 Q_k^0=\sum_{h\in2^L\mathbf Z}\hat K(h)^2|F_{t,k}(h;L)|^2 .
\]
Then
\[
 \Bigl|\sum_{w\in G_{t,k}}(f*K)(y_w)-\frac{na}{2^L}\Bigr|^2
 \le\frac a{2^L}\Bigl(1-\frac a{2^L}\Bigr)\,(Q_k-Q_k^0).         \tag{3.3}
\]
Moreover, with \(\|x\|\) the distance from \(x\) to the nearest integer,
\[
 Q_k=\sum_{w,w'\in G_{t,k}}(K*K)(\|y_w-y_{w'}\|),\qquad
 Q_k^0=\frac1{2^L}\sum_{w,w'\in G_{t,k}}\ \sum_{j=0}^{2^L-1}
       (K*K)\bigl(\|y_w-y_{w'}+j2^{-L}\|\bigr),                 \tag{3.4}
\]
and \(Q_k\ge Q_k^0\ge n^2\). For \(r\ge1\) the inner sum in (3.4) is
\((K*K)\bigl(2^{-L}\|(N_w-N_{w'})/2^t\|\bigr)\).

*Proof.* The Fourier coefficients of \(f*K\) are \(\hat f(h)\hat K(h)\)
and are absolutely summable, so
\[
 \sum_{w\in G_{t,k}}(f*K)(y_w)=\sum_{h\in\mathbf Z}\hat f(h)\hat K(h)F_{t,k}(h;L).
\]
The term \(h=0\) is \(na/2^L\). If \(f\) is the indicator of the blocks
\(j\in J\), then for \(h\ne0\)
\[
 \hat f(h)=\frac{1-e(-h/2^L)}{2\pi ih}\sum_{j\in J}e(-hj/2^L),
\]
which vanishes when \(2^L\) divides \(h\). So only the frequencies not
divisible by \(2^L\) remain. Cauchy–Schwarz and
\(\sum_{h\ne0}|\hat f(h)|^2=\int f^2-(\int f)^2=(a/2^L)(1-a/2^L)\) give
(3.3). The function \(K*K\) is continuous with nonnegative, summable
Fourier coefficients \(\hat K(h)^2\), and its support \([-2\delta,2\delta]\)
is shorter than one, so \(\sum_h\hat K(h)^2e(hy)=(K*K)(\|y\|)\). This gives
the first formula of (3.4), and the second follows from
\(2^{-L}\sum_{j=0}^{2^L-1}e(hj/2^L)=[2^L\mid h]\). The term \(h=0\) of
\(Q_k^0\) is \(n^2\) and all terms are nonnegative. If \(r\ge1\) then
\(4\delta\le2^{-L}\), so at most one \(j\) contributes to the inner sum,
and by (1.1) the differences \(y_w-y_{w'}\) modulo \(2^{-L}\) are the
differences \((N_w-N_{w'})/2^{t+L}\) modulo \(2^{-L}\). \(\square\)

*Proof of Theorem 2.* Fix \(t\in[T,2T)\), so \(t\ge r+1\). Write \(n_k\),
\(a_k\), \(f_k\) for \(n_{t,k}\), \(a_{t,k}\), \(f_{t,k}\), and \(P\) for
\(P(t,L)\). Let \(S_k=\sum_{w\in G_{t,k}}(f_k*K)(y_w)\). By (3.1) and
Lemma 6, applied with the one set \(B_{t,r}\) to every \(f_k\),
\[
 \Bigl|M(t,L)-\sum_kS_k\Bigr|\le\frac{2\,\#G_t}{\#G_{r+1}} .
\]
Let \(v_k=(a_k/2^L)(1-a_k/2^L)\). By (3.3) and Cauchy–Schwarz over \(k\),
\[
 \sum_k\Bigl|S_k-\frac{n_ka_k}{2^L}\Bigr|
 \le\Bigl(\sum_kn_kv_k\Bigr)^{1/2}
    \Bigl(\sum_k\frac{Q_k-Q_k^0}{n_k}\Bigr)^{1/2}.
\]
By Lemma 5, \(\sum_kn_ka_k/2^L=P\), so \(\sum_kn_kv_k\le P\). By the
definitions,
\[
 \sum_k\frac{Q_k-Q_k^0}{n_k}=\#G_t\,D_t,\qquad
 D_t=\sum_{h:\ 2^L\nmid h}\hat K(h)^2E_t(h;L).
\]
Hence \(|M(t,L)-P|\le2\,\#G_t/\#G_{r+1}+(P\,\#G_t\,D_t)^{1/2}\). Since
\(P\ge\#G_t\,\#G_L/2^L\) by part 4 of Lemma 9,
\[
 \Bigl|\frac{M(t,L)}P-1\Bigr|\le\frac{2^{L+1}}{\#G_L\,\#G_{r+1}}
 +\Bigl(\frac{2^L}{\#G_L}D_t\Bigr)^{1/2}.                         \tag{3.5}
\]
Square, use \((x+y)^2\le2x^2+2y^2\), and sum over \(t\). By Theorem 1,
applied to every \(h\) not divisible by \(2^L\), and by (3.2),
\[
 \sum_{t=T}^{2T-1}D_t\le\Bigl(c_1\frac{2^{\ell+L}}{\#G_\ell}+1\Bigr)
 \sum_{h\ne0}\hat K(h)^2
 \le\Bigl(c_1\frac{2^{\ell+L}}{\#G_\ell}+1\Bigr)\frac{2^{L+r+2}}3 .
\]
Dividing by \(T\) gives the theorem. \(\square\)

## 4. Proof of Corollary 3

By Section 7.4 of the collision note, \(\#G_s\ge2^{\gamma s}/(4s^2)\) for
\(s\ge8\). Since \(\#G_s\ge1\) and \(2^{7\gamma}<256\),
\[
 \#G_s\ge\frac{2^{\gamma s}}{256\,s^2}\qquad(s\ge1).              \tag{4.1}
\]
Let \(c<c_0\), that is, \(c\,(2-\gamma+1/\gamma)<\gamma\). Choose
\(\eta>0\) with \(c\,(2-\gamma+1/\gamma)+\eta/\gamma<\gamma\). Let \(T\) be
large, \(1\le L\le c\log_2T\), and
\[
 r+1=\Bigl\lceil\frac{(1-\gamma)L+\eta\log_2T}{\gamma}\Bigr\rceil .
\]
Then \(1\le r+1=O(\log T)\), so \(r\le T-1\), and
\(2^{\gamma(r+1)}\ge2^{(1-\gamma)L}T^\eta\). In what follows \(O(\cdot)\)
has absolute implied constants.

*Second term of Theorem 2.* By (4.1),
\(\#G_L\,\#G_{r+1}\ge2^{\gamma L+\gamma(r+1)}/(2^{16}L^2(r+1)^2)
 \ge2^LT^\eta/(2^{16}L^2(r+1)^2)\). So the second term is at most
\(2^{35}L^4(r+1)^4T^{-2\eta}=O((\log T)^8T^{-2\eta})\).

*First term.* Since \(2^\ell\ge\#G_\ell\) and \(c_1\ge1\), the bracket is
at most \(2c_12^{\ell+L}/\#G_\ell\). For \(T\ge64\), \(\ell\ge8\), and
\(2^\ell<8T\) gives
\(2^\ell/\#G_\ell\le4\ell^22^{(1-\gamma)\ell}\le8\ell^2T^{1-\gamma}\). With
(4.1) for \(\#G_L\), the first term is at most
\[
 \frac{2^{2L+r+3}}{3T}\cdot\frac{256L^2}{2^{\gamma L}}\cdot
 16\,c_1\ell^2\,2^L\,T^{1-\gamma}
 =O\bigl((\log T)^8\bigr)\,2^{(3-\gamma)L+r+1}\,T^{-\gamma},
\]
because \(c_1=O((\log T)^4)\). Now
\(2^{r+1}\le2\cdot2^{(1-\gamma)L/\gamma}T^{\eta/\gamma}\) and
\((3-\gamma)+(1-\gamma)/\gamma=2-\gamma+1/\gamma\), so the first term is
\[
 O\bigl((\log T)^8\bigr)\,T^{\,c(2-\gamma+1/\gamma)+\eta/\gamma-\gamma}.
\]
Both exponents of \(T\) are negative. This proves part 1 with any
\(\kappa\) smaller than
\(\min\bigl(2\eta,\ \gamma-\eta/\gamma-c\,(2-\gamma+1/\gamma)\bigr)\), and
\(c\,(2-\gamma+1/\gamma)<\gamma\) is the condition \(c<c_0\).

*Part 2.* Let \(c<c'<c_0\), and let \(\kappa\) and \(T_0\) belong to
\(c'\) in part 1. Let \(T=2^j\ge T_0\) be so large that
\(c\log_2(2T)\le c'\log_2T\). For \(t\in[T,2T)\) every \(L\le c\log_2t\)
satisfies \(L\le c'\log_2T\). By Chebyshev's inequality and part 1, for
each such \(L\) at most \(T^{1-\kappa/3}\) lengths \(t\in[T,2T)\) have
\(|M(t,L)/P(t,L)-1|>T^{-\kappa/3}\). There are at most \(\log_2T\) values
of \(L\). Let \(\kappa'=\kappa/4\). For large \(T\) and \(t<2T\),
\(t^{-\kappa'}\ge T^{-\kappa/3}\). Summing over the dyadic windows up to
\(X\) gives at most \(O(X^{1-\kappa/3}\log X)=O(X^{1-\kappa'})\)
exceptional lengths. \(\square\)

The constant \(c_0\) is where the two terms of Theorem 2 balance. The
first term has the factor \(2^{(3-\gamma)L+r}T^{-\gamma}\): the factor
\(2^LT^{-\gamma}\) is the saving of Theorem 1, the factor \(2^{L+r}\) is
the number of frequencies that the smoothed block functions use, and
\(2^{(1-\gamma)L}\) is the ratio of \(\#G_t\) to the prediction. The second
term forces \(2^{\gamma r}\) to exceed \(2^{(1-\gamma)L}\).

## 5. Certified data

Every number in this section is in
[the finite checks](../results/survivor-count-most-lengths/finite-checks.json)
or follows from them by the arithmetic stated. The verifier enumerates
survivors with machine integers, checks class and total counts against the
exact recursion, and compares in exact integer or rational arithmetic.
Ratios with six decimals are rounded down; multiples of a square root with
two decimals are rounded up.

**Exact counts.** For every length \(16\le t\le36\) the verifier follows
every survivor of length \(t\) (527,682,754 of them at \(t=36\)) for up to
eight further steps. This gives \(M(t,L)\) exactly for \(0\le L\le8\), and
\(M(t,0)=\#G_t\) is checked against the recursion. The table shows the
ratio \(M(t,L)/P(t,L)\) at four depths and, in the last column, the largest
value of \(|M(t,L)-P(t,L)|/\sqrt{P(t,L)}\) over \(1\le L\le8\).

| \(t\) | \(\#G_t\) | \(L=1\) | \(L=2\) | \(L=4\) | \(L=8\) | largest \(\lvert M-P\rvert/\sqrt P\) |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 2,114 | 1.000000 | 0.994796 | 0.981264 | 0.980832 | 0.81 |
| 17 | 4,228 | 0.994529 | 0.994529 | 0.985175 | 0.985299 | 0.81 |
| 18 | 7,495 | 1.000000 | 0.994730 | 0.995644 | 0.996238 | 0.44 |
| 19 | 14,990 | 0.998829 | 0.997704 | 0.997494 | 1.005816 | 0.49 |
| 20 | 27,328 | 1.000407 | 1.000407 | 1.000429 | 0.999860 | 0.11 |
| 21 | 46,611 | 1.000000 | 0.999911 | 0.999117 | 0.994672 | 0.85 |
| 22 | 93,222 | 1.000005 | 1.000122 | 1.000187 | 0.999663 | 0.14 |
| 23 | 168,807 | 1.000624 | 1.000624 | 1.001549 | 1.001798 | 0.71 |
| 24 | 286,581 | 1.000000 | 1.000815 | 1.000510 | 0.999723 | 0.42 |
| 25 | 573,162 | 0.999687 | 0.999851 | 0.999733 | 0.999541 | 0.27 |
| 26 | 1,037,374 | 0.999787 | 0.999787 | 0.999742 | 0.999468 | 0.41 |
| 27 | 1,762,293 | 1.000000 | 0.999932 | 0.999943 | 0.999653 | 0.36 |
| 28 | 3,524,586 | 0.999958 | 0.999958 | 1.000041 | 0.999666 | 0.48 |
| 29 | 6,385,637 | 1.000000 | 0.999969 | 1.000047 | 0.999738 | 0.51 |
| 30 | 12,771,274 | 1.000015 | 1.000039 | 0.999992 | 1.000038 | 0.13 |
| 31 | 23,642,078 | 0.999990 | 0.999990 | 1.000011 | 1.000017 | 0.17 |
| 32 | 41,347,483 | 1.000000 | 0.999994 | 0.999984 | 1.000017 | 0.11 |
| 33 | 82,694,966 | 1.000002 | 0.999993 | 1.000009 | 1.000020 | 0.15 |
| 34 | 151,917,636 | 0.999989 | 0.999989 | 1.000007 | 1.000001 | 0.20 |
| 35 | 263,841,377 | 1.000000 | 1.000003 | 1.000010 | 1.000023 | 0.31 |
| 36 | 527,682,754 | 1.000000 | 1.000000 | 0.999997 | 1.000000 | 0.19 |

Over all 168 pairs \((t,L)\) with \(16\le t\le36\) and \(1\le L\le8\), the
largest value of \((M-P)^2/P\) is 0.708027, at \(t=21\), \(L=8\). So
\(|M(t,L)-P(t,L)|<0.8415\sqrt{P(t,L)}\) in every case: the counts deviate
from the density prediction by less than the square root of the
prediction. (This is not smaller than random: independent indicators with
mean \(P\) among \(\#G_t\) trials have standard deviation
\(\sqrt{P(1-P/\#G_t)}\), and at \(t=17\), \(L=1\) the deviation is about
one such standard deviation.) At \(L=1\), eight of the 21 lengths give
\(M(t,1)=P(t,1)\) exactly. These are the lengths with
\(k_{\min}(t+1)=k_{\min}(t)\), where every survivor continues and
\(\#G_{t+1}=2\,\#G_t\). Otherwise both signs occur at every depth: the
numbers of lengths with \(M<P\) and \(M>P\) are 7 and 6 at \(L=1\), and
between 11 and 14, and 7 and 10, at \(L=2,\dots,8\).

Over the dyadic window \(16\le t\le31\), the mean of
\((M(t,L)/P(t,L)-1)^2\) is at most \(2^{-18}\), \(2^{-17}\) and \(2^{-16}\)
for \(L=1,2,3\), and at most \(2^{-14}\) for \(4\le L\le8\). The largest
single relative deviation in the window is \(0.55\%\) for \(L=1,2\) and at
most \(2.11\%\) for \(L\le8\), at the short lengths. Theorem 2 says nothing
at \(T=16\); the data are far stronger than the theorem at these sizes.

**The steps of the proof of Theorem 2.** For twelve triples \((t,L,r)\)
the verifier enumerates \(G_t\) and checks, in exact integer arithmetic:
Lemma 5 (\(M(t,L)\) is the number of words with \(j_L(w)\in J_{t,k}\), and
\(\sum_kn_{t,k}a_{t,k}=\#G_{t+L}\)); Lemma 6 (the words with
\(N_w<2^{t-r-1}\) and those with \(N_w>2^t-2^{t-r-1}\) number at most
\(\#G_{t-r-1}\) each, \(\#G_{t-r-1}\#G_{r+1}\le\#G_t\), and the smoothed
count \(\sum_kS_k\) differs from \(M(t,L)\) by at most the number of these
boundary words); and Lemma 7 for every class (\(Q_k\ge Q_k^0\ge n_k^2\)
and inequality (3.3), with \(S_k\), \(Q_k\) and \(Q_k^0\) computed exactly
from the definition of \(K\) and from (3.4)). The last column is the
largest ratio of the left side of (3.3) to its right side over the classes.

| \((t,L,r)\) | \(M(t,L)\) | \(\#G_{t+L}\) | boundary words | \(2\,\#G_{t-r-1}\) | classes | largest ratio in (3.3) |
|---|---:|---:|---:|---:|---:|---:|
| (12,1,1) | 185 | 367 | 114 | 128 | 5 | 0.330501 |
| (12,2,3) | 185 | 734 | 31 | 38 | 5 | 0.006047 |
| (14,1,2) | 643 | 1,295 | 184 | 256 | 6 | 0.099051 |
| (14,3,4) | 528 | 4,228 | 48 | 76 | 6 | 0.001058 |
| (16,2,2) | 1,864 | 7,495 | 526 | 734 | 6 | 0.044713 |
| (16,2,6) | 1,864 | 7,495 | 35 | 76 | 6 | 0.001293 |
| (18,1,3) | 7,495 | 14,990 | 932 | 1,468 | 7 | (both sides 0) |
| (18,3,5) | 5,801 | 46,611 | 226 | 452 | 7 | 0.004656 |
| (20,2,4) | 23,315 | 93,222 | 1,692 | 2,590 | 8 | 0.000512 |
| (20,4,6) | 17,919 | 286,581 | 406 | 734 | 8 | 0.000087 |
| (22,1,8) | 84,404 | 168,807 | 340 | 734 | 9 | 0.000004 |
| (22,3,7) | 71,654 | 573,162 | 705 | 1,468 | 9 | 0.000080 |

At \((18,1,3)\) every survivor continues, so every class has
\(a_k=2^L\) and both sides of (3.3) vanish. The small ratios show how much
Cauchy–Schwarz loses in (3.3) once the classes are large.

**Ingredients of Theorem 1.** For \((t,\ell,L)\) in
\(\{(12,4,1),(14,5,2),(16,6,3),(18,6,1),(20,7,2),(22,8,4)\}\) and every
survivor \(w\) of length \(t\) (226 to 93,222 words), the verifier checks
that \(X_w\bmod2^t=N_w\), that the next \(L\) binary digits of \(X_w\) are
\(j_L(w)=-v_w3^{-k}\bmod2^L\), and that
\(X_{w'u}\equiv X_{w'}+2^{t'}3^{-k'}X_u\pmod{2^{t+L}}\) for the split of
\(w\) into a prefix of length \(t'=t-\ell\) and a suffix of length
\(\ell\). It checks that the \(2^\ell\) residues \(X_u\bmod2^\ell\) are
distinct, and the second identity of (2.1): the number of survivors with
prefix class \(k'\) and \(m\) ones in the suffix is
\(n_{t',k'}\#A_{\ell,m}(t',k')\), and these numbers add up to \(n_{t,k}\).
For the suffix lengths \(\ell=1,2,3,4,5,6,8,10\) and all \(t'\le6\ell+40\)
there are 2, 4, 6, 9, 13, 17, 28 and 41 distinct suffix sets
\(A_\ell(t',k')\), against the bound \(\ell(\ell+3)/2+1\) = 3, 6, 10, 15,
21, 28, 45 and 66, and each contains \(G_\ell\). For \(T=2^j\),
\(4\le j\le8\), \(\ell=j+2\) and every \(t\in[T,2T)\), the weights
\(p_t(k')\) add up to one and satisfy
\(p_t(k')\le t'2^\ell(3/5)^{k'-k_{\min}(t')}\), with
\(\#G_\ell\le\#A_\ell(t',k')\le2^\ell\) (112, 494, 2,099, 8,685 and
35,416 pairs \((t,k')\)). The tail estimate \(40T^3(3/5)^{J+1}\le1\) is
checked for \(T=2^j\), \(4\le j\le1000\); the written proof covers every
\(T\ge16\). The inequality \(k_{\min}(s+2)>k_{\min}(s)\) is checked for
every \(s\le1670\), and the order of 3 modulo \(2^n\) is \(2^{n-2}\) for
\(3\le n\le64\).

**Theorem 2 at large lengths.** The verifier evaluates the right side of
Theorem 2 exactly at \(T=2^j\), with \(\ell=j+2\) and
\(J=\lceil4.1j\rceil+8\), and minimises over \(0\le r\le600\). An entry
\(x\) means that the minimum is at most \(2^{-x}\) and not at most
\(2^{-x-1}\); a negative entry means that the bound exceeds one.

| \(j\) | \(L=1\) | \(L=8\) | \(L=32\) | \(L=\lfloor j/5\rfloor\) | \(L=\lfloor3j/10\rfloor\) | \(L=\lfloor2j/5\rfloor\) | \(L=\lfloor9j/20\rfloor\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 40 | −2 | −13 | −64 | −13 | −21 | −30 | −34 |
| 60 | 8 | −4 | −48 | −10 | −18 | −31 | −37 |
| 100 | 30 | 17 | −16 | 0 | −14 | −30 | −41 |
| 200 | 88 | 75 | 40 | 29 | 1 | −25 | −44 |
| 400 | 208 | 195 | 160 | 92 | 37 | −18 | −45 |
| 1000 | 575 | 563 | 527 | 292 | 154 | 16 | −51 |

For \(L=1\) the minimised bound is at least one for every \(4\le j\le42\)
and below one for every \(43\le j\le400\). At \(T=2^{1000}\) the mean
square of the relative deviation is at most \(2^{-16}\) for \(L=400\), but
the bound is empty at \(L=450\): at finite \(T\) the logarithmic factors
keep the usable depth below \(c_0\log_2T\).

## 6. What the statements say, and their limits

- **Sizes.** The bounds are far from the truth. Section 5 shows deviations
  below the square root of the count at every length that can be
  enumerated, while for \(L=1\) and \(T=2^j\) Theorem 2 is empty for
  \(j\le42\). Theorem 1 gives \(T^{-\gamma+o(1)}2^L\) on average. In
  floating-point computations with the recursion of Lemma 3 of the
  continuation note, for \(h\in\{1,3\}\), \(L\in\{1,4\}\) and sampled
  \(16\le t\le127\), \(E_t\) lay between about \(0.03\) and \(6\) times the
  number of classes divided by \(\#G_t\). These computations are not part
  of the record.
- **No individual length.** Parseval controls the suffix sums at almost
  every frequency \(g\) modulo \(2^{\ell+L}\). The frequencies that occur,
  \(h3^{-k'}\), are distinct for different \(k'\). Each length uses about
  \(J\approx4.1\log_2T\) consecutive values of \(k'\), and each \(k'\) is
  used by at most \(2(J+1)\) lengths, so the few frequencies where Parseval
  gives nothing spoil only few lengths. That is why the saving appears only
  on average over \(t\). A bound for one length needs a bound at the
  particular frequencies of that length, which is the conjecture of
  Section 10 of the continuation note.
- **Logarithmic depth.** The proof uses the last \(\ell\approx\log_2T\)
  letters of a word and no others. The bound of Theorem 1 is at least
  \(T\), hence empty, when \(2^L\ge\#G_\ell\); that is, the method stops
  below \(L=\gamma\log_2T\) at the latest. The criterion of
  [the collision note](SURVIVOR-COLLISION-CRITERION.md) needs an upper
  bound for collision counts at a depth \(L\) proportional to \(t\). The
  gap between \(0.45\log_2t\) and a multiple of \(t\) is not narrowed here.
- **Both signs.** For \(3x-1\) the points \(X_w\) are replaced by \(-X_w\)
  and every coefficient by its complex conjugate (Section 3 of the
  continuation note). \(E_t\), the admissible sets up to the reflection
  \(j\mapsto-j\) and every step above are unchanged, so Theorems 1 and 2
  and Corollary 3 hold verbatim for \(3x-1\). That map has positive cycles
  whose starts survive forever. This is not a contradiction: \(M(t,L)\) is
  of exponential size and the statements have relative errors
  \(t^{-\kappa}\), so they cannot see a bounded number of starts. For the
  same reason they say nothing about cycles or divergent trajectories of
  \(3x+1\).
- **What is gained.** For almost every \(t\) the least elements of the
  survivor classes modulo \(2^t\) continue, for \(c\log_2t\) further steps,
  in the proportion that the residue classes modulo \(2^{t+L}\) predict.
  In particular \(M(t,L)\ge(1-o(1))\,\#G_t\,\#G_L/2^L\) for these \(t\),
  a lower bound of the true order, where the residue sieve gives only the
  upper bound \(\#G_t\). The exponent of the survivor count is not
  improved.

## 7. Reproduction

```
cargo run --release --locked --bin verify-survivor-count-most-lengths
```

The run takes about four seconds on ten cores and less than 40 MB of
memory. It writes
`results/survivor-count-most-lengths/finite-checks.json` and
`verification.json`, which pins the SHA-256 digests of this note, of the
verifier source and of the finite checks. `--checks-only PATH` writes the
finite checks only, and `--quick PATH` does the same on a reduced grid.
