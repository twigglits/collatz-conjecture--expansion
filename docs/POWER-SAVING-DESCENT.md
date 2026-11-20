# Power-saving exceptional sets for polynomial descent

**Status, 2026-11-21: written proof, with kernel-checked finite
arithmetic and exact finite checks. Not a proof of Collatz.**
No mixing theorem is used: neither Tao's Proposition 1.14 nor 1.17,
nor premise (J) of the [integer horizon note](INTEGER-HORIZON-TRANSITION.md),
nor an irrationality measure. The only external theorem is Hoeffding's
inequality for a binomial tail. The counting input is the fixed-total
injectivity of [Proposition 2.10](PROFINITE-ERGODICITY.md), used here
for a single total. No novelty is claimed. The review status is in
Section 9.

For every \(\theta>0\), all positive integers \(x\le X\) outside a set
of size \(O(X^{1-\kappa})\), \(\kappa=\kappa(\theta)>0\), have an
iterate below \(x^\theta\), reached within \(O(\log x)\) steps. Earlier
statements of this kind:

| source | minimum reached | exceptional set |
| --- | --- | --- |
| Korec (1994) | \(x^\theta\), \(\theta>\log_4 3\approx0.7925\) | natural density zero |
| Tao (2022) | any \(f(x)\to\infty\) | logarithmic density zero |
| [Theorem ND](NATURAL-DENSITY-ALMOST-BOUNDED.md) (written, uses Tao) | \(N_0\) | \(\ll X(\log N_0)^{-c}\) |
| this note | \(x^\theta\), every \(\theta>0\) | \(\ll X^{1-\kappa(\theta)}\) |

The present bound is weaker than Tao's in the size of the minimum and
stronger in the size of the exceptional set. It supplies a count, and
says nothing about any individual orbit.

## 1. Statements

Use the shortcut map \(T(x)=x/2\) for even \(x\) and
\(T(x)=(3x+1)/2\) for odd \(x\). Put \(b=\log_2 3\),
\(\alpha=b/2\approx0.79248\), and
\[
 M_K(x)=\min_{0\le j\le K}T^j(x),\qquad
 \operatorname{Col}_{\min}(x)=\inf_K M_K(x).
\]
Fix a parameter \(0<\zeta\le1/20\) and set
\[
 a=\alpha+\zeta(1+b)<1,\qquad c=\frac2{1-a},\qquad
 \lambda=\frac{\log2}{\log(1/a)},\qquad
 \beta(m)=e^{-2\zeta^2m}+2^{-\zeta m}.
\]
For integers \(s>m>c\) put
\[
 J=J(s,m)=\left\lceil\frac{\log(s/(m-c))}{\log(1/a)}\right\rceil\ge1,
 \qquad
 N=N(s,m)=s+\left\lceil\frac{s}{1-a}+cJ\right\rceil .
\]

**Theorem 1 (explicit descent bound).** For all integers \(s>m>c\),
\[
 \#\{1\le x<2^s:\ T^j(x)\ge2^m\text{ for all }0\le j\le N\}
 \le 9\,J\,s^3\,2^s\,\beta(m)^{2^{1-J}}.                    \tag{1.1}
\]
Moreover \(2^{J-1}\le(s/(m-c))^\lambda\). When \(\beta(m)\le1\) the last
factor is therefore at most \(\beta(m)^{((m-c)/s)^\lambda}\).

**Corollary 2 (power saving).** For every \(0<\theta<1\) there are
\(\kappa>0\), \(C\) and \(C'\) such that for all \(X\ge1\),
\[
 \#\{1\le x\le X:\ T^j(x)>x^\theta\text{ for all }0\le j\le C'\log(x+1)\}
 \le CX^{1-\kappa}.                                           \tag{1.2}
\]
In particular \(\operatorname{Col}_{\min}(x)\le x^\theta\) for all
\(x\le X\) outside a set of size \(O_\theta(X^{1-\kappa})\). Every
\[
 \kappa<\theta\,\min\bigl(2\zeta^2\log_2e,\ \zeta\bigr)\,
          2^{-\lfloor\log(1/\theta)/\log(1/a)\rfloor}        \tag{1.3}
\]
is admissible, for every \(0<\zeta\le1/20\). For example
\(\theta=1/2\), \(\zeta=0.0302\) gives \(\kappa=8\cdot10^{-5}\).

**Corollary 3 (below every power).** Put
\[
 \lambda_0=\frac{\log2}{\log(1/\alpha)}=2.9801\ldots,\qquad
 \gamma_0=\frac{\lambda_0}{1+\lambda_0}=0.7487\ldots .
\]
For every \(\gamma_0<\gamma<1\) there is \(\eta>0\) with
\[
 \#\{1\le x\le X:\ \operatorname{Col}_{\min}(x)>\exp((\log x)^\gamma)\}
 \ll_\gamma X\exp(-(\log X)^\eta).                           \tag{1.4}
\]

The constants are far from optimized. They come from Hoeffding's
inequality and from one Cauchy--Schwarz step per stage.

## 2. Marks, words and images

Let \(s\ge1\) and let \(x<2^s\) be odd. In its first \(s\) parities
\(\varepsilon(T^ix)\), \(0\le i<s\), let \(t<s\) be the last odd
position and \(n\) the number of earlier odd positions. Call \((n,t)\)
the **mark** of \(x\), and put
\[
 d=s-t,\qquad z=T^t(x).
\]
The odd positions \(0=\tau_0<\tau_1<\cdots<\tau_n=t\) give the
**valuation word** \(w=(a_1,\ldots,a_n)\), \(a_i=\tau_i-\tau_{i-1}\ge1\),
of total \(|w|=a_1+\cdots+a_n=t\). For a word of positive integers put
\[
 G(w)=\sum_{m=1}^{n}3^{\,n-m}\,2^{\,a_1+\cdots+a_{m-1}},
 \qquad G(\emptyset)=0.                                       \tag{2.1}
\]
This is `numerator` in `lean/SyracuseEnergy.lean`, and \(B\) of
Proposition 2.10 for the reversed word. It does not involve \(a_n\).

**Lemma 2.1.** Let \(s\ge1\).

1. The map \(x\mapsto(n,t,w)\) is a bijection from the odd integers
   below \(2^s\) onto the triples with \(0\le n\le t<s\), \(w\) a word
   of \(n\) positive integers and \(|w|=t\). Consequently a mark with
   \(1\le n\le t<s\) contains exactly \(\binom{t-1}{n-1}\) starts, the
   mark \((0,0)\) contains one, and for a uniform odd start below
   \(2^s\)
   \[
    n\sim{\rm Binom}(s-1,\tfrac12),\qquad
    \mathbf P(d\ge j)=2^{1-j}\quad(1\le j\le s).              \tag{2.2}
   \]
2. \(2^tz=3^nx+G(w)\).
3. \(z\) is odd and \(z<3^n2^d\).

*Proof.* The first \(s\) parities identify the residue of \(x\) modulo
\(2^s\), and every parity word occurs
([Lemma 1.1](PROFINITE-ERGODICITY.md), kernel `iter_class`). The odd
starts are the words with first entry one. Such a word is the same
datum as its odd positions up to the last one, which gives part 1; the
last \(j-1\) entries vanish with probability \(2^{1-j}\).

For part 2, suppose \(2^{\tau}y=3^kx+G(u)\) at an odd position
\(\tau\) with word \(u\), and the next odd position is \(\tau+a\).
Then \(T^{\tau+a}x=(3y+1)/2^a\) and
\[
 2^{\tau+a}\,T^{\tau+a}x=3\cdot2^\tau y+2^\tau
        =3^{k+1}x+3G(u)+2^{|u|},
\]
which is \(G\) of the extended word (kernel `append_outer`).

For part 3, the mark says that position \(t\) is odd and positions
\(t+1,\ldots,s-1\) are even, so \(T^sx=(3z+1)/2^d\). There are \(n+1\)
odd positions among the first \(s\), and \(T^sx<3^{n+1}\) by the kernel
theorem `iter_horizon`. Hence \(z<3^n2^d\), which is
`mark_image_bound`. ∎

## 3. Collisions at one total

For \(n\ge1\) and \(t\ge n\) let
\[
 C_{n,t}=\#\{(w,w'):\ |w|=|w'|=t,\ G(w)\equiv G(w')\pmod{3^n}\}
\]
count ordered pairs of words of \(n\) positive integers, the diagonal
included.

**Lemma 3.1 (same-total collisions).** For every \(n\ge1\),
\[
 \sum_{t\ge n}\frac{3^n}{4^t}\,C_{n,t}\le1+\frac{2n}3,
 \qquad\text{so}\qquad
 3^{n+1}C_{n,t}\le(2n+3)\,4^t\quad(t\ge n).                  \tag{3.1}
\]

*Proof.* At fixed \(n\) and \(t\), the integer \(G(w)\) identifies the
word: \(G(w)-3^{n-1}=2^{a_1}G(a_2,\ldots,a_n)\) with an odd cofactor,
so its two-adic valuation is \(a_1\); induction and the total recover
the rest (kernel `fixed_total_injective`). A fibre of \(m\) words over
one residue therefore consists of \(m\) distinct positive integers in
one class modulo \(3^n\). In increasing order the \(j\)-th one is at
least \((j-1)3^n\), and
\[
 m^2\le m+2\sum_{w\text{ in the fibre}}\lfloor G(w)/3^n\rfloor
     \le\sum_{w\text{ in the fibre}}\Bigl(1+\frac{2G(w)}{3^n}\Bigr),
\]
the first step being `ranked_square_bound`. Summing over the fibres,
\(C_{n,t}\le\sum_{|w|=t}(1+2G(w)/3^n)\). Now
\(\sum_{a\ge1}4^{-a}=1/3\) and \(\sum_{a\ge1}2^{-a}=1\), so over all
words of length \(n\)
\[
 \sum_w4^{-|w|}=3^{-n},\qquad
 \sum_w4^{-|w|}G(w)=\sum_{m=1}^n3^{\,n-m}\cdot1^{\,m-1}\cdot3^{-(n-m+1)}
                  =\frac n3 .
\]
All terms are nonnegative, so the sums may be rearranged. Multiplying
by \(3^n\) gives the first bound in (3.1), and each term of a
nonnegative series is at most its sum. ∎

This is the counting step of Proposition 2.10 restricted to one total.
No Cauchy--Schwarz over totals is taken, which is why the bound is
linear in \(n\) and not quadratic. Different totals do collide, and
Proposition 2.4 shows that the full energy is unbounded; they are not
needed below.

## 4. The transfer inequality

**Lemma 4.1 (transfer).** Let \(s\ge2\), let \((n,t)\) be a mark with
\(1\le n\le t<s\), \(d=s-t\), and let \(A\) be any set of positive
integers. Then
\[
 N_{n,t}(A):=\#\{x<2^s\text{ odd with mark }(n,t):\ T^tx\in A\}
\]
satisfies
\[
 3^{n+1}\,N_{n,t}(A)^2\le(2n+3)\,4^t\,\#\bigl(A\cap[1,3^n2^d)\bigr).
                                                              \tag{4.1}
\]

*Proof.* For an integer \(z\) let \(c(z)\) be the number of starts with
this mark and image \(z\). By Lemma 2.1 the starts of one mark have
distinct words of total \(t\). If two of them have the same image
\(z\), then \(3^nx+G(w)=2^tz=3^nx'+G(w')\), so
\(G(w)\equiv G(w')\pmod{3^n}\) (`collision_congruence`). Therefore
\[
 \sum_zc(z)^2\le C_{n,t}.
\]
Only \(z\in A\) with \(z<3^n2^d\) can have \(c(z)>0\). Cauchy--Schwarz
over those \(z\) gives
\(N_{n,t}(A)^2\le\#(A\cap[1,3^n2^d))\,C_{n,t}\)
(`cauchy_schwarz_list`, `transfer_square`), and (3.1) finishes
(`transfer_bound`). ∎

The lemma is a second-moment bound for the *unnormalized* image
measure of a whole mark. It does not condition on a rare total and is
consistent with Section 5 of the integer horizon note.

**Remark 4.2 (a power loss is unavoidable for arbitrary sets).** If
the last \(j\) valuations before \(z\) all equal one and \(z'\) is the
odd state \(j\) Syracuse steps earlier, then
\(2^j(z+1)=3^j(z'+1)\). The set \(\{z\equiv-1\bmod3^j\}\) has density
\(3^{-j}\) and receives a proportion of order \(2^{-j}\) of the
starts. No bound \(O(\delta^{\eta})\) for arbitrary sets of density
\(\delta\) can have \(\eta>\log2/\log3\). Lemma 4.1 has \(\eta=1/2\).

## 5. One stage

For an integer \(\sigma\ge1\), a horizon \(K\ge0\) and a real
\(y\ge0\) put
\[
 p_K(\sigma;y)=2^{1-\sigma}\,\#\{z<2^\sigma\text{ odd}:\ M_K(z)>y\}.
\]
It is nonincreasing in \(K\) and in \(y\), and it vanishes when
\(2^\sigma\le y+1\).

**Proposition 5.1 (stage inequality).** Let \(s\ge2\), \(K\ge0\),
\(y\ge0\), and let \(\mathcal G\) be any set of marks with \(n\ge1\).
For a uniform odd start below \(2^s\),
\[
 p_{K+s}(s;y)\le\mathbf P\bigl((n,t)\notin\mathcal G\bigr)
  +\sum_{(n,t)\in\mathcal G}\Bigl(1+\frac{2n}3\Bigr)^{1/2}
        2^{\,1-d/2}\;p_K\bigl(d+\lceil nb\rceil;\,y\bigr)^{1/2}.
                                                              \tag{5.1}
\]

*Proof.* Let \(x\) have a mark in \(\mathcal G\) and \(M_{K+s}(x)>y\).
Since \(t<s\),
\[
 M_K(T^tx)=\min_{t\le i\le t+K}T^ix\ge M_{K+s}(x)>y .
\]
So \(z=T^tx\) lies in \(A=\{z\text{ odd}:M_K(z)>y\}\). Put
\(\sigma=d+\lceil nb\rceil\). Then \(3^n2^d\le2^\sigma\)
(`scale_bound`), so
\(\#(A\cap[1,3^n2^d))\le2^{\sigma-1}p_K(\sigma;y)\), and
\(2^{\sigma-1}\le3^n2^d\) because \(\lceil nb\rceil-1<nb\). Lemma 4.1
gives
\[
 N_{n,t}(A)\le\Bigl(1+\frac{2n}3\Bigr)^{1/2}2^t3^{-n/2}
     \bigl(3^n2^d\,p_K(\sigma;y)\bigr)^{1/2}
   =\Bigl(1+\frac{2n}3\Bigr)^{1/2}2^{\,s-d/2}\,p_K(\sigma;y)^{1/2}.
\]
Divide by the number \(2^{s-1}\) of odd starts and add the marks
outside \(\mathcal G\). ∎

The inequality is finite and exact. It uses no information about the
law of \(z\) beyond Lemma 3.1.

## 6. Proof of Theorem 1

*Good marks.* For \(\sigma\ge2\) put
\(h=\lfloor(\tfrac12+\zeta)\sigma\rfloor\),
\(D=\lceil\zeta\sigma\rceil\), and call a mark of height \(\sigma\)
good when \(1\le n\le h\) and \(d\le D\). The other marks have
\(n\ge h+1\) or \(d\ge D+1\); the mark \((0,0)\) has \(d=\sigma\ge D+1\).
By (2.2), \(\mathbf P(d\ge D+1)\le2^{-D}\le2^{-\zeta\sigma}\). Since
\(h+1>(\tfrac12+\zeta)\sigma\), Hoeffding's inequality for
\({\rm Binom}(\sigma-1,\tfrac12)\) gives
\[
 \mathbf P(n\ge h+1)\le\exp\Bigl(-\frac{2\zeta^2\sigma^2}{\sigma-1}\Bigr)
                   \le e^{-2\zeta^2\sigma}.
\]
The bad marks have probability at most \(\beta(\sigma)\). For a good
mark,
\[
 d+\lceil nb\rceil<\zeta\sigma+1+(\tfrac12+\zeta)\sigma b+1=a\sigma+2,
\]
so this integer is at most \(\lfloor a\sigma\rfloor+2\). Finally
\(h\le0.55\,\sigma\) and \(1+2h/3\le0.87\,\sigma\) for \(\sigma\ge2\),
and \(\sum_{d\ge1}2^{1-d/2}=2(\sqrt2+1)\), so the coefficients in
(5.1) add up to at most
\[
 2(\sqrt2+1)\,h\,(1+2h/3)^{1/2}\le3\,\sigma^{3/2}.           \tag{6.1}
\]

*Scales and horizons.* Fix \(s>m>c\) and \(y=2^m-1\). Put \(S_0=s\)
and \(S_{j+1}=\lfloor aS_j\rfloor+2\). Then
\(S_j<a^js+c\). Let \(J'\) be the least index with \(S_{J'}\le m\).
Because \(a^Js\le m-c\), one has \(J'\le J\). For \(j<J'\) one has
\(S_j>m>c\), hence \(S_{j+1}<S_j\). Put
\[
 K_j=\sum_{i=j}^{J'-1}S_i,\qquad
 V_j=\max_{1\le\sigma\le S_j}p_{K_j}(\sigma;y)\qquad(0\le j\le J').
\]
Then \(K_{J'}=0\) and \(V_{J'}=0\), because \(2^\sigma\le2^m=y+1\) for
\(\sigma\le S_{J'}\).

*Recursion.* Let \(j<J'\) and \(\sigma\le S_j\). If \(\sigma\le m\)
then \(p_{K_j}(\sigma;y)=0\). Otherwise \(\sigma\ge2\), and
\(K_j\ge\sigma+K_{j+1}\) gives
\(p_{K_j}(\sigma;y)\le p_{\sigma+K_{j+1}}(\sigma;y)\). Apply (5.1) at
height \(\sigma\) with horizon \(K_{j+1}\) and the good marks. Each
scale on the right is at most \(\lfloor a\sigma\rfloor+2\le S_{j+1}\),
and \(\beta(\sigma)\le\beta(m)\). With (6.1),
\[
 V_j\le\beta(m)+3\,S_j^{3/2}\,V_{j+1}^{1/2}\qquad(0\le j<J').  \tag{6.2}
\]

*Unrolling.* Write \(\beta=\beta(m)\). If \(\beta>1\) then (1.1) is
trivial, so let \(\beta\le1\). By downward induction on \(j\), using
\((u+v)^{1/2}\le u^{1/2}+v^{1/2}\),
\[
 V_j\le\sum_{k=j}^{J'-1}\Bigl[\prod_{i=j}^{k-1}
        \bigl(3S_i^{3/2}\bigr)^{2^{-(i-j)}}\Bigr]\beta^{\,2^{-(k-j)}} .
\]
For \(j=0\) each product is at most \((3s^{3/2})^2=9s^3\), and
\(\beta^{2^{-k}}\le\beta^{2^{1-J}}\) for \(k\le J'-1\le J-1\). Thus
\[
 V_0\le9\,J\,s^3\,\beta(m)^{2^{1-J}} .                       \tag{6.3}
\]

*All positive starts.* Write \(x=2^eu\) with \(u\) odd, \(u<2^{s-e}\).
The first \(e\) steps are halvings, so
\(M_{K_0+s}(x)\le M_{K_0}(u)\). Hence
\[
 \#\{x<2^s:\ M_{K_0+s}(x)>y\}
   \le\sum_{e=0}^{s-1}2^{\,s-e-1}p_{K_0}(s-e;y)<2^sV_0 .
\]
Finally \(K_0\le\sum_{j<J'}(a^js+c)\le s/(1-a)+cJ\), so
\(N\ge K_0+s\), and \(M_N(x)\ge2^m\) is the same as \(M_N(x)>y\). This
proves (1.1). The inequality \(2^{J-1}\le(s/(m-c))^\lambda\) follows
from \(J-1\le\log(s/(m-c))/\log(1/a)\). ∎

## 7. Proofs of the corollaries

*Corollary 2.* Put \(r=\min(2\zeta^2\log_2e,\zeta)\), so
\(\beta(m)\le2\cdot2^{-rm}\), and
\(J_\theta=1+\lfloor\log(1/\theta)/\log(1/a)\rfloor\). For
\(2^{s-1}\le x<2^s\) one has \(x^\theta\ge2^{m}\) with
\(m=m_s=\lfloor\theta(s-1)\rfloor\). As \(s\to\infty\) the ratio
\(s/(m_s-c)\) tends to \(1/\theta\), and
\(\log(1/\theta)/\log(1/a)<J_\theta\) strictly, so \(J(s,m_s)\le
J_\theta\) for \(s\ge s_0(\theta,\zeta)\). For those \(s\), (1.1) bounds
the number of \(x<2^s\) with \(T^j(x)\ge2^{m_s}\) for all \(j\le
N(s,m_s)\) by
\[
 18\,J_\theta\,s^3\,2^{\,s-r\,m_s2^{1-J_\theta}}
 \ll_{\theta,\zeta}s^3\,2^{\,s(1-r\theta2^{1-J_\theta})}.
\]
Also \(N(s,m_s)\le C'\log(x+1)\). Sum over
\(s\le\lceil\log_2(X+1)\rceil\); the heights below \(s_0\) contribute
\(O(1)\). This gives (1.2) for every \(\kappa\) as in (1.3), since
\(2^{1-J_\theta}=2^{-\lfloor\log(1/\theta)/\log(1/a)\rfloor}\). ∎

*Corollary 3.* Given \(\gamma>\gamma_0\), choose \(\zeta\) so small
that \(\lambda\) satisfies \(\gamma(1+\lambda)>\lambda\); this is
possible because \(\lambda\to\lambda_0\) as \(\zeta\to0\). For
\(2^{s-1}\le x<2^s\) one has \(\exp((\log x)^\gamma)\ge2^{m}\) with
\(m=\lfloor((s-1)\log2)^\gamma/\log2\rfloor\), of order \(s^\gamma\).
With \(\beta(m)\le2\cdot2^{-rm}\) and \(J\le s\) for large \(s\),
(1.1) is at most
\[
 18\,s^4\,2^s\exp\bigl(-r(\log2)\,m\,((m-c)/s)^\lambda\bigr)
 \le2^s\exp\bigl(-s^{\eta'}\bigr)
\]
for every \(\eta'<\gamma(1+\lambda)-\lambda\) and large \(s\). Sum
over the heights up to \(\lceil\log_2(X+1)\rceil\). Heights below
\(\tfrac12\log_2X\) contribute at most \(2\sqrt X\). ∎

## 8. Remarks and limits

**Why the stages can be chained.** The image \(T^tx\) of a uniform
start is not uniformly distributed, and its law could in principle
concentrate on the exceptional set of the next stage. This is the
obstruction to iterating Korec's argument described in the
introduction of Tao's paper. Lemma 4.1 limits that concentration: a
set of relative size \(\delta\) receives at most about
\(n^{1/2}\delta^{1/2}\) of a mark. A first-stage exceptional set with
a power saving therefore pulls back to one with a power saving.

**The price.** Each stage halves the exponent, and by Remark 4.2 some
power loss is forced for arbitrary target sets. A scale shrinks by
about \(\alpha\) per stage, which gives the exponent \(\lambda_0\) in
Theorem 1 and the threshold \(\gamma_0\) in Corollary 3. The method
does not reach a bounded or slowly growing minimum. For
\(N_0\le\exp((\log X)^{\gamma_0})\) the bound of
[Theorem ND](NATURAL-DENSITY-ALMOST-BOUNDED.md), which uses Tao's
estimates, is the stronger one.

**What would improve it.** The exceptional sets here are unions of
binary residue classes, while the concentration in Remark 4.2 is
three-adic. Exploiting that needs a fine-scale mixing rate for the
Syracuse law that is exponentially small. The polynomial rate of Tao's
Proposition 1.14 gives only the \(s^{-A}\) of Proposition 8.4.

**Limits.** These are counts of starts. An exceptional set of size
\(X^{1-\kappa}\) can contain a divergent orbit or the members of
another cycle. Nothing here bounds a single orbit, and nothing is
asserted after conditioning on an ascending history.

## 9. Verification scope

[`lean/PowerSavingDescent.lean`](../lean/PowerSavingDescent.lean) has
eight kernel roots: `collision_congruence`, `mark_image_bound`,
`scale_bound`, `two_mul_le`, `cross_bound`, `cauchy_schwarz_list`,
`transfer_square` and `transfer_bound`. They use only `propext` and
`Quot.sound`. The note also cites `fixed_total_injective`,
`ranked_square_bound` and `append_outer` of `lean/SyracuseEnergy.lean`
and `iter_class`, `iter_horizon` of `lean/ProfiniteErgodicity.lean`;
the verifier authenticates those sources against their records.

The [verifier](../verify_power_saving_descent.py) makes these exact
checks.

- All 262,143 valuation words of total at most 18, in 171 groups of
  fixed length and total: the recursion for \(G\), injectivity, the
  rank bound in each of 146,253 fibres, and (3.1). The largest ratio
  of the two sides of (3.1) is \(9/20\).
- The closed generating function of \(\sum_wG(w)u^{|w|}\) against the
  enumeration, and its partial sums at \(u=1/4\) against \(n/3\) for
  \(n\le12\).
- All 65,535 odd starts below \(2^{16}\): Lemma 2.1, and (4.1) against
  the \(k\) most popular images for every \(k\) in each of 680 marks.
  These 46,279 sets are extremal, so (4.1) holds there for every
  target set.
- For heights up to 11 and horizons 0, 3, 9: the comparison
  \(M_{K+s}(x)\le M_K(T^tx)\), 3,930 single-mark forms of (5.1), and
  342 summed forms, with rational lower bounds for the square roots.

A floating-point table illustrates (6.2) and (6.3) and the sample
exponents; it is not a certificate. Run

```sh
python3 verify_power_saving_descent.py --threads 16
```

The record is
[`results/power-saving-descent/verification.json`](../results/power-saving-descent/verification.json).

**What is not machine checked.** The probability assembly, Hoeffding's
inequality, the unrolling in Section 6, and both corollaries are
written mathematics. The finite checks do not certify an asymptotic
statement: at the heights enumerated every orbit reaches one, so the
exceptional sets of Theorem 1 are empty there and only the lemmas are
tested.

**Review.** REVIEW-STATUS-PLACEHOLDER

## References

- I. Korec, *A density estimate for the 3x+1 problem*, Math. Slovaca
  44 (1994), 85--89.
- T. Tao, *Almost all orbits of the Collatz map attain almost bounded
  values*, Forum Math. Pi 10 (2022), e12;
  [arXiv:1909.03562](https://arxiv.org/abs/1909.03562).
- W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*, J. Amer. Statist. Assoc. 58 (1963), 13--30.
- N. El Jaouhari, *Uniform Syracuse atoms and exact density regularity
  with quantitative Collatz predecessor counts*, 14 October 2026,
  [doi:10.5281/zenodo.23377671](https://doi.org/10.5281/zenodo.23377671),
  for the fixed-total counting method, as recorded under
  Proposition 2.10.
