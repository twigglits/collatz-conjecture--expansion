# Power-saving exceptional sets for descent

**Status, 2026-11-21: written proof, with kernel-checked finite
arithmetic and exact finite checks. Not a proof of Collatz.**
No mixing theorem is used: neither Tao's Proposition 1.14 nor 1.17,
nor premise (J) of the [integer horizon note](INTEGER-HORIZON-TRANSITION.md),
nor an irrationality measure. The external inputs are Hoeffding's
inequality for a binomial tail and the classical parity bijection of
Terras and Everett, whose two-line proof is recalled in Section 3. The
arguments are elementary and no novelty is claimed. The review status
is in Section 8.

Two transfer inequalities are proved for the shortcut map. At a
**first passage** below a height, the map from starts to passage
locations has polynomially bounded multiplicity, so a set of relative
size \(\delta\) receives at most a polynomial multiple of \(\delta\)
(Lemma 2.3). At a **fixed time**, a second-moment bound gives a
polynomial multiple of \(\delta^{1/2}\) (Lemma 5.3). The first one
makes the chaining of one-stage descent estimates immediate.

| source | minimum reached | exceptional set among \(x\le X\) |
| --- | --- | --- |
| Korec (1994) | \(x^\theta\), \(\theta>\log_4 3\approx0.7925\) | natural density zero |
| Tao (2022) | any \(f(x)\to\infty\) | logarithmic density zero |
| [Theorem ND](NATURAL-DENSITY-ALMOST-BOUNDED.md) (written, uses Tao) | \(N_0\) | \(\ll X(\log N_0)^{-c}\) |
| this note | \(N_0\) | \(\ll X(\log X)^3N_0^{-c}\), \(c=0.028\) |

The last line is the stronger one roughly when
\(N_0>(\log X)^{3/c}\); below that its right side exceeds \(X\). It
gives \(x^\theta\) with a power saving and \((\log x)^C\) with a
saving of any power of \(\log X\). It does not reach a bounded or
slowly growing minimum, and it says nothing about any individual
orbit. Later notes in this repository sharpen it; they are listed in
Section 6.

## 1. Statements

Use the shortcut map \(T(x)=x/2\) for even \(x\) and
\(T(x)=(3x+1)/2\) for odd \(x\). Put \(b=\log_2 3\),
\(\alpha=b/2\approx0.79248\),
\[
 M_K(x)=\min_{0\le j\le K}T^j(x),\qquad
 \operatorname{Col}_{\min}(x)=\inf_K M_K(x),\qquad
 D_\sigma=\{x\in\mathbb Z:\ 2^{\sigma-1}\le x<2^\sigma\}.
\]
Fix a parameter \(0<\zeta<(1-\alpha)/b\approx0.1309\) and set
\[
 a=b\,(\tfrac12+\zeta)<1,\qquad
 N_s=\Bigl\lceil\frac{3s}{1-a}\Bigr\rceil .
\]

**Theorem 1 (descent below a prescribed height).** For all integers
\(s>m\ge1+3/(1-a)\) with \(2^{m+1}\ge N_s\),
\[
 \#\{1\le x<2^s:\ T^i(x)\ge2^m\text{ for all }0\le i\le N_s\}
 \le s\,N_s^2\,2^s\,e^{-2\zeta^2m}.                           \tag{1.1}
\]
For \(\zeta=1/10\) this gives \(N_s\le\lceil61.2\,s\rceil\) and
\(e^{-2\zeta^2m}=2^{-0.0288\ldots m}\). The right side is below
\(2^s\) only for large heights: with \(\zeta=1/10\), first at
\(s=1511\). For \(s=10^4\) and \(m=5000\) it is
\(2^{\,s-92.5}\).

**Corollary 2 (power saving).** For every \(0<\theta<1\) and every
\(\kappa<2\zeta^2\theta\log_2e\) there are \(C\), \(C'\) with
\[
 \#\{1\le x\le X:\ T^i(x)>x^\theta\text{ for all }0\le i\le C'\log(x+1)\}
 \le CX^{1-\kappa}\qquad(X\ge1).                              \tag{1.2}
\]
In particular \(\operatorname{Col}_{\min}(x)\le x^\theta\) outside a set
of size \(O(X^{1-\kappa})\). Letting \(\zeta\) increase to
\((1-\alpha)/b\), every \(\kappa<0.0494\,\theta\) is admissible.

**Corollary 3 (a polylogarithmic minimum).** For every \(A>0\) and
every \(C>(A+3)/(2\zeta^2\log_2e)\),
\[
 \#\{2\le x\le X:\ \operatorname{Col}_{\min}(x)>(\log_2x)^C\}
 \ll_{A,C,\zeta}X(\log X)^{-A}.                               \tag{1.3}
\]
For \(\zeta=1/10\) the condition is \(C>34.7\,(A+3)\).

**Corollary 4 (every threshold).** For all \(X\ge2\) and \(N_0\ge1\),
\[
 \#\{1\le x\le X:\ \operatorname{Col}_{\min}(x)>N_0\}
 \ll_\zeta X(\log X)^3\,N_0^{-2\zeta^2\log_2e}.               \tag{1.4}
\]

**Proposition 5 (parity block after the binary horizon).** Let
\(s\ge2\), \(L\ge1\), \(B\subseteq\{0,1\}^L\), and
\(\mathcal B_{s,L}(x)=(\varepsilon(T^sx),\ldots,\varepsilon(T^{s+L-1}x))\)
with \(\varepsilon\) the parity. For \(x\) uniform on \(1\le x<2^s\),
\[
 \mathbf P\bigl(\mathcal B_{s,L}(x)\in B\bigr)
 \le\mathbf P\bigl({\rm Binom}(s,\tfrac12)<1+L/b\bigr)+2^{1-s}
   +5\,s^{3/2}\Bigl(\frac{|B|}{2^L}\Bigr)^{1/2}.              \tag{1.5}
\]
This is unconditional and holds for every \(L\). Its first term is the
transition term of the [integer horizon note](INTEGER-HORIZON-TRANSITION.md),
whose lower bound (11) shows that it cannot be removed. Unlike
Proposition 8.4 it has no \(s^{-A}\) term, at the price of the square
root.

The constants are not optimized.

## 2. Bounded distortion and first passages

For an integer \(h\ge1\) and a start \(x\ge h\) let
\[
 \tau_h(x)=\min\{i\ge0:\ T^i(x)<h\},\qquad
 \operatorname{Pass}_h(x)=T^{\tau_h(x)}(x),
\]
when such a time exists. Since \(T(v)\ge v/2\) (`half_le_T`), the
value before the passage is at least \(h\) and
\[
 h/2\le\operatorname{Pass}_h(x)<h .                           \tag{2.1}
\]

**Lemma 2.1 (bounded distortion).** Let \(x\ge1\), \(u\ge0\), and let
\(k\) be the number of odd values among \(T^i(x)\), \(0\le i<u\). Then
\[
 3^kx\le2^uT^u(x).
\]
If moreover \(T^i(x)\ge h\ge1\) for all \(0\le i<u\), then
\[
 (3h)^k\,2^u\,T^u(x)\le(3h+1)^k\,3^k\,x .                      \tag{2.2}
\]

*Proof.* An even step halves. An odd step at \(v\) multiplies by
\((3v+1)/(2v)\), which is at least \(3/2\), and at most
\(\tfrac32(1+\tfrac1{3h})\) when \(v\ge h\). Multiply over the steps.
The kernel theorems are `affine_lower` and `distortion_upper`. ∎

**Lemma 2.2 (multiplicity at a first passage).** Let \(h\ge1\),
\(u\ge1\), \(k\ge0\) and \(y<h\). Put \(X=2^uy/3^k\). Every start
\(x\ge h\) with \(\tau_h(x)=u\), with \(k\) odd steps before time \(u\)
and with \(\operatorname{Pass}_h(x)=y\) satisfies
\[
 X\,(1+\tfrac1{3h})^{-k}\le x\le X .
\]
There are at most \(1+Xk/(3h)\) such starts.

*Proof.* Before time \(u\) every iterate is at least \(h\), so Lemma
2.1 applies with \(T^u(x)=y\). An interval of length \(\ell\) contains
at most \(1+\ell\) integers, and
\(1-(1+\tfrac1{3h})^{-k}\le k/(3h)\) by Bernoulli's inequality. ∎

Only the pair \((k,u)\) enters, not the valuation word. All words with
one \((k,u)\) act almost identically on an orbit that stays high.

**Lemma 2.3 (first-passage transfer).** Let \(s>\mu\ge1\),
\(h=2^\mu\), and \(2\le N\le h\). For every set \(A\subseteq D_\mu\),
\[
 \#\{x\in D_s:\ \tau_h(x)\le N,\ \operatorname{Pass}_h(x)\in A\}
 \le|A|\;N\,\bigl(1+N\,2^{\,s-\mu-1}\bigr).                   \tag{2.3}
\]
Dividing by \(|D_s|=2^{s-1}\), a set of relative size \(\delta\) in
\(D_\mu\) receives a proportion at most \(N^2\delta\) of the starts.

*Proof.* Fix \(y\in A\) and \(1\le u\le N\); a passage time is at
least one because \(x\ge2^{s-1}\ge h\). Let \(x\in D_s\) pass at time
\(u\) to \(y\) with \(k\) odd steps. As \(k\le N\le h\), Lemma 2.1
gives \(3^kx\le2^uy\le e^{1/3}3^kx\). With \(2^{s-1}\le x<2^s\),
\[
 e^{-1/3}\,2^{\,u-s}y<3^k\le2^{\,u-s+1}y .
\]
The endpoints have ratio \(2e^{1/3}<3\), so at most one \(k\) occurs
(`one_power_of_three`). For it, \(X=2^uy/3^k\le e^{1/3}x<e^{1/3}2^s\),
and Lemma 2.2 allows at most
\[
 1+\frac{Xk}{3h}<1+\frac{e^{1/3}}3\,N\,2^{\,s-\mu}<1+N\,2^{\,s-\mu-1}
\]
starts. Sum over \(u\) and over \(y\in A\). ∎

For example, let \(L\le\mu-1\) and \(B\subseteq\{0,1\}^L\). The
locations in \(D_\mu\) whose first \(L\) parities lie in \(B\) number
\(|B|2^{\mu-1-L}\). So the starts in \(D_s\) that pass below \(2^\mu\)
within \(N\) steps, and whose \(L\) parities after the passage lie in
\(B\), number at most \(N^2|B|2^{-L}|D_s|\).

## 3. One stage in a dyadic block

For an integer \(\sigma\ge2\) put
\[
 k^*(\sigma)=\bigl\lfloor(\tfrac12+\zeta)(\sigma-1)\bigr\rfloor,\qquad
 \sigma^+=\lceil b\,k^*(\sigma)\rceil+2 ,
\]
so that \(2^{\sigma^+}\ge4\cdot3^{k^*(\sigma)}\) and
\(\sigma^+\le a(\sigma-1)+3\).

**Lemma 3.1 (one stage).** For every \(\sigma\ge2\),
\[
 \#\{y\in D_\sigma:\ M_{\sigma-1}(y)\ge2^{\sigma^+}\}
 \le2^{\sigma-1}e^{-2\zeta^2(\sigma-1)} .
\]

*Proof.* Put \(L=\sigma-1\), \(k^*=k^*(\sigma)\), \(h'=2^{\sigma^+}\).
The \(2^L\) consecutive integers of \(D_\sigma\) have distinct parity
words of length \(L\), so every word occurs once. This is the
classical parity bijection ([Lemma 1.1](PROFINITE-ERGODICITY.md)): two
integers with one word undergo the same affine map
\(v\mapsto(3^kv+G)/2^L\), so \(2^L\) divides \(3^k\) times their
difference. The number of them with more than \(k^*\) odd steps among the first \(L\)
is \(2^L\,\mathbf P({\rm Binom}(L,\tfrac12)>k^*)\), and
\(k^*+1>(\tfrac12+\zeta)L\), so Hoeffding's inequality bounds it by
\(2^Le^{-2\zeta^2L}\).

Let \(y\in D_\sigma\) have \(k\le k^*\) odd steps among the first
\(L\), and suppose \(T^i(y)\ge h'\) for all \(i\le L\). By (2.2),
\[
 T^L(y)\le\Bigl(1+\frac1{3h'}\Bigr)^k\frac{3^k}{2^L}\,y
       <e^{k^*/(3h')}\,3^{k^*}\cdot2 .
\]
Since \(h'\ge4\cdot3^{k^*}\) and \(k^*\le3^{k^*}\), the exponential
factor is at most \(e^{1/12}<2\). Hence \(T^L(y)<4\cdot3^{k^*}\le h'\),
a contradiction. ∎

## 4. Proof of Theorem 1 and its corollaries

**Proposition 4.1 (the chain).** Let \(\sigma_0=s\) and
\(\sigma_{j+1}=\sigma_j^+\). Let \(J\ge1\) be such that
\(\sigma_0>\sigma_1>\cdots>\sigma_J\), put
\(N=\sum_{j<J}(\sigma_j-1)\), and suppose \(2\le N\le2^{\sigma_{J-1}}\).
Then
\[
 \#\{x\in D_s:\ M_N(x)\ge2^{\sigma_J}\}
 \le2^{s-1}\Bigl[e^{-2\zeta^2(s-1)}
      +N^2\sum_{j=1}^{J-1}e^{-2\zeta^2(\sigma_j-1)}\Bigr].    \tag{4.1}
\]

*Proof.* For \(0\le j<J\) let
\(A_j=\{y\in D_{\sigma_j}:\ M_{\sigma_j-1}(y)\ge2^{\sigma_{j+1}}\}\).
By Lemma 3.1, \(|A_j|\le2^{\sigma_j-1}e^{-2\zeta^2(\sigma_j-1)}\). Put
\(N_j=\sum_{i<j}(\sigma_i-1)\le N\).

Let \(x\in D_s\) and \(y_0=x\). Suppose that for some \(j<J\) the
orbit of \(x\) first goes below \(2^{\sigma_j}\) at a time at most
\(N_j\), at the location \(y_j\in D_{\sigma_j}\); for \(j=0\) this is
the start itself. If \(y_j\notin A_j\), the orbit of \(y_j\) goes
below \(2^{\sigma_{j+1}}\) within \(\sigma_j-1\) further steps. Then
the orbit of \(x\) first goes below \(2^{\sigma_{j+1}}\) at a time at
most \(N_{j+1}\), and by (2.1) at a location
\(y_{j+1}\in D_{\sigma_{j+1}}\). If this happens for every \(j<J\),
then \(M_N(x)<2^{\sigma_J}\).

So a start counted in (4.1) lies in \(A_0\), or for some
\(1\le j\le J-1\) in
\[
 F_j=\{x\in D_s:\ \tau_{2^{\sigma_j}}(x)\le N,\
        \operatorname{Pass}_{2^{\sigma_j}}(x)\in A_j\}.
\]
Lemma 2.3 applies with \(\mu=\sigma_j\), because
\(N\le2^{\sigma_{J-1}}\le2^{\sigma_j}\). With \(\sigma_j\le s-1\),
\[
 |F_j|\le|A_j|\,N\,(1+N2^{\,s-\sigma_j-1})
      \le e^{-2\zeta^2(\sigma_j-1)}\,N\,(2^{\sigma_j-1}+N2^{\,s-2})
      \le e^{-2\zeta^2(\sigma_j-1)}\,N^2\,2^{\,s-1}. \qquad∎
\]

The set \(A_j\) depends on the scale only. No conditioning on the
earlier history is made: the history enters through the count of
Lemma 2.3 alone.

*Proof of Theorem 1.* Let \(m<\sigma\le s\) and run the chain from
\(\sigma_0=\sigma\). While \(\sigma_j>m\) one has
\((1-a)(\sigma_j-1)\ge3\), hence
\(\sigma_{j+1}\le a(\sigma_j-1)+3\le\sigma_j-1\). Let \(J\) be the
first index with \(\sigma_J\le m\); then \(J\le\sigma-m<s\). From
\(\sigma_{j+1}-1\le a(\sigma_j-1)+2\),
\[
 N=\sum_{j<J}(\sigma_j-1)\le\frac{\sigma-1+2J}{1-a}\le N_s,
 \qquad N\ge\sigma-1\ge m\ge2 .
\]
Also \(N\le N_s\le2^{m+1}\le2^{\sigma_{J-1}}\). In (4.1) every
exponent \(\sigma_j-1\), \(j\le J-1\), is at least \(m\), so the
bracket is at most \((1+N^2(J-1))e^{-2\zeta^2m}\le sN_s^2e^{-2\zeta^2m}\).
A start of \(D_\sigma\) counted in (1.1) is counted in (4.1), because
\(N_s\ge N\) and \(2^m\ge2^{\sigma_J}\). Sum \(2^{\sigma-1}\) over
\(m<\sigma\le s\). Starts below \(2^m\) are not counted in (1.1). ∎

*Proof of Corollary 2.* For \(x\in D_s\) one has \(x^\theta\ge2^m\)
with \(m=\lfloor\theta(s-1)\rfloor\). For large \(s\) the hypotheses
of Theorem 1 hold, and the proof above bounds the starts of \(D_s\)
counted in (1.2) by
\(2^{s-1}sN_s^2e^{-2\zeta^2m}\ll s^32^{\,s(1-2\zeta^2\theta\log_2e)}\),
provided \(C'\log(x+1)\ge N_s\). Sum over
\(s\le\lceil\log_2(X+1)\rceil\). ∎

*Proof of Corollary 3.* For \(x\in D_s\), \(s\ge3\), one has
\((\log_2x)^C\ge(s-1)^C\ge2^m\) with
\(m=\lfloor C\log_2(s-1)\rfloor\). For large \(s\) the hypotheses hold
(\(C>1\)), and the starts of \(D_s\) counted in (1.3) number at most
\(2^{s-1}sN_s^2e^{-2\zeta^2m}\ll2^s\,s^{\,3-2\zeta^2C\log_2e}\). Sum
over \(s\); the exponent of \(s\) is at most \(-A\). ∎

*Proof of Corollary 4.* Put \(s=\lceil\log_2(X+1)\rceil\) and
\(m=\lfloor\log_2N_0\rfloor\). If \(m\ge s\) then \(N_0>X\) and the
set is empty. If \(N_0<2^{2+3/(1-a)}\) or \(N_0<N_s\), the right side
of (1.4) exceeds \(X\) for a suitable implied constant. Otherwise
\(m\ge1+3/(1-a)\) and \(2^{m+1}>N_0\ge N_s\), and Theorem 1 applies
with \(e^{-2\zeta^2m}\le e^{2\zeta^2}N_0^{-2\zeta^2\log_2e}\). ∎

## 5. A fixed time: the second-moment transfer

At a fixed time an orbit may have dipped well below its current
value, and Lemma 2.2 then allows a large multiplicity. A second
moment still controls the images.

### 5.1 Marks, words and images

Let \(s\ge1\) and let \(x<2^s\) be odd. In its first \(s\) parities
let \(t<s\) be the last odd position and \(n\) the number of earlier
odd positions. Call \((n,t)\) the **mark** of \(x\), and put
\(d=s-t\), \(z=T^t(x)\). The odd positions
\(0=\tau_0<\tau_1<\cdots<\tau_n=t\) give the **valuation word**
\(w=(a_1,\ldots,a_n)\), \(a_i=\tau_i-\tau_{i-1}\ge1\), of total
\(|w|=t\). For a word of positive integers put
\[
 G(w)=\sum_{m=1}^{n}3^{\,n-m}\,2^{\,a_1+\cdots+a_{m-1}},
 \qquad G(\emptyset)=0.                                       \tag{5.1}
\]
This is `numerator` in `lean/SyracuseEnergy.lean`, and \(B\) of
[Proposition 2.10](PROFINITE-ERGODICITY.md) for the reversed word. It
does not involve \(a_n\).

**Lemma 5.1.** Let \(s\ge1\).

1. The map \(x\mapsto(n,t,w)\) is a bijection from the odd integers
   below \(2^s\) onto the triples with \(0\le n\le t<s\), \(w\) a word
   of \(n\) positive integers and \(|w|=t\). A mark with
   \(1\le n\le t<s\) contains exactly \(\binom{t-1}{n-1}\) starts, the
   mark \((0,0)\) contains one, and for a uniform odd start
   \[
    n\sim{\rm Binom}(s-1,\tfrac12),\qquad
    \mathbf P(d\ge j)=2^{1-j}\quad(1\le j\le s).              \tag{5.2}
   \]
2. \(2^tz=3^nx+G(w)\).
3. \(z\) is odd and \(z<3^n2^d\).

*Proof.* By the parity bijection recalled in Section 3, the first
\(s\) parities identify the residue of \(x\) modulo \(2^s\) and every
parity word occurs. The odd starts are the words
with first entry one, and such a word is the same datum as its odd
positions up to the last one. The last \(j-1\) entries vanish with
probability \(2^{1-j}\).

For part 2, suppose \(2^{\tau}v=3^kx+G(u)\) at an odd position
\(\tau\) with word \(u\), and the next odd position is \(\tau+a\).
Then \(T^{\tau+a}x=(3v+1)/2^a\) and
\(2^{\tau+a}T^{\tau+a}x=3^{k+1}x+3G(u)+2^{|u|}\), which is \(G\) of
the extended word (kernel `append_outer`).

For part 3, position \(t\) is odd and positions \(t+1,\ldots,s-1\)
are even, so \(T^sx=(3z+1)/2^d\). There are \(n+1\) odd positions
among the first \(s\), and \(T^sx<3^{n+1}\) by the kernel theorem
`iter_horizon`. Hence \(z<3^n2^d\) (`mark_image_bound`). ∎

### 5.2 Collisions at one total

For \(n\ge1\) and \(t\ge n\) let \(C_{n,t}\) be the number of ordered
pairs \((w,w')\) of words of \(n\) positive integers with
\(|w|=|w'|=t\) and \(G(w)\equiv G(w')\pmod{3^n}\), the diagonal
included.

**Lemma 5.2 (same-total collisions).** For every \(n\ge1\),
\[
 \sum_{t\ge n}\frac{3^n}{4^t}\,C_{n,t}\le1+\frac{2n}3,
 \qquad\text{so}\qquad
 3^{n+1}C_{n,t}\le(2n+3)\,4^t\quad(t\ge n).                  \tag{5.3}
\]

*Proof.* At fixed \(n\) and \(t\) the integer \(G(w)\) identifies the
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
by \(3^n\) gives the first bound, and each term of a nonnegative
series is at most its sum. ∎

This is the counting step of Proposition 2.10 for a single total. No
Cauchy--Schwarz over totals is taken, so the bound is linear in \(n\).
In a separate floating-point computation, which is not part of the
verification record, the left side of (5.3) is
\(1.0005,\,1.0106,\ldots,1.1590\) for \(n=2,\ldots,10\), and it
increases by about \(0.024\) per level from \(n=7\).

### 5.3 The transfer inequality and the stage inequality

**Lemma 5.3 (second-moment transfer).** Let \(s\ge2\), let \((n,t)\)
be a mark with \(1\le n\le t<s\), \(d=s-t\), and let \(A\) be any set
of positive integers. Then
\(N_{n,t}(A)=\#\{x<2^s\text{ odd with mark }(n,t):\ T^tx\in A\}\)
satisfies
\[
 3^{n+1}\,N_{n,t}(A)^2\le(2n+3)\,4^t\,\#\bigl(A\cap[1,3^n2^d)\bigr).
                                                              \tag{5.4}
\]

*Proof.* Let \(c(z)\) be the number of starts with this mark and image
\(z\). The starts of one mark have distinct words of total \(t\). If
two of them have the same image \(z\), then
\(3^nx+G(w)=2^tz=3^nx'+G(w')\), so \(G(w)\equiv G(w')\pmod{3^n}\)
(`collision_congruence`). Therefore \(\sum_zc(z)^2\le C_{n,t}\). Only
\(z\in A\) with \(z<3^n2^d\) can have \(c(z)>0\). Cauchy--Schwarz over
those \(z\) gives
\(N_{n,t}(A)^2\le\#(A\cap[1,3^n2^d))\,C_{n,t}\)
(`cauchy_schwarz_list`, `transfer_square`), and (5.3) finishes
(`transfer_bound`). ∎

**Remark 5.4 (the square root is sharp, and comes from climbs).** The
last \(j\) valuations before \(z\), a word \(v\), determine \(z\)
modulo \(3^j\): \(2^{|v|}z\equiv G(v)\). Fix \(k\ge0\) and let \(A\) be
the set of \(z\) whose residue modulo \(3^j\) comes from a word \(v\) of
\(j\) positive integers with \(|v|=j+k\). There are
\(\binom{j+k-1}{k}\) such words, so \(A\) has density
\(\delta\le\binom{j+k-1}{k}3^{-j}\). It contains the image of every
start whose last \(j\) valuations have total \(j+k\), a proportion
\(p\) of about \(\binom{j+k-1}{k}2^{-j-k}\). Then \(p^2/\delta\) is
about \(\binom{j+k-1}{k}3^j4^{-j-k}\), the probability that \(j\)
letters of law \(3\cdot4^{-a}\) have total \(j+k\). For \(k\) near
\(j/3\) this is of order \(j^{-1/2}\). So at a fixed time no bound
\(O(\delta^\eta)\) for arbitrary sets can have \(\eta>1/2\), and Lemma
5.3 is optimal up to powers of \(n\). The words in this family multiply
by \(3^j2^{-j-k}\approx1.19^{\,j}\): these orbits have climbed from a
lower value. At a first passage no climb is possible, which is why
Lemma 2.3 is linear in \(\delta\).

**Proposition 5.5 (stage inequality at a fixed time).** Put
\(p_K(\sigma;y)=2^{1-\sigma}\#\{z<2^\sigma\text{ odd}:M_K(z)>y\}\). Let
\(s\ge2\), \(K\ge0\), \(y\ge0\), and let \(\mathcal G\) be any set of
marks with \(n\ge1\). For a uniform odd start below \(2^s\),
\[
 p_{K+s}(s;y)\le\mathbf P\bigl((n,t)\notin\mathcal G\bigr)
  +\sum_{(n,t)\in\mathcal G}\Bigl(1+\frac{2n}3\Bigr)^{1/2}
        2^{\,1-d/2}\;p_K\bigl(d+\lceil nb\rceil;\,y\bigr)^{1/2}.
                                                              \tag{5.5}
\]

*Proof.* Let \(x\) have a mark in \(\mathcal G\) and \(M_{K+s}(x)>y\).
Since \(t<s\), \(M_K(T^tx)\ge M_{K+s}(x)>y\). So \(z=T^tx\) lies in
\(A=\{z\text{ odd}:M_K(z)>y\}\). Put \(\sigma=d+\lceil nb\rceil\). Then
\(3^n2^d\le2^\sigma\) (`scale_bound`), so
\(\#(A\cap[1,3^n2^d))\le2^{\sigma-1}p_K(\sigma;y)\), and
\(2^{\sigma-1}\le3^n2^d\). Lemma 5.3 gives
\(N_{n,t}(A)\le(1+\tfrac{2n}3)^{1/2}2^{\,s-d/2}p_K(\sigma;y)^{1/2}\).
Divide by \(2^{s-1}\) and add the marks outside \(\mathcal G\). ∎

Iterating (5.5) also gives a descent bound, with an exponent that
halves at every stage. Theorem 1 is stronger, so that iteration is not
written out.

### 5.4 Proof of Proposition 5

Let \(S\ge1\) and let \(u<2^S\) be a uniform odd start with mark
\((n,t)\), \(d=S-t\), \(z=T^tu\). Then \(T^{S+i}u=T^{d+i}z\), so the
block is read from the parities of \(z\) at positions
\(d,\ldots,d+L-1\). These depend on \(z\) modulo \(2^{d+L}\), and
exactly \(|B|2^{d-1}\) odd classes are admissible. Hence the set \(A\)
of admissible odd \(z\) has
\[
 \#\bigl(A\cap[1,3^n2^d)\bigr)\le\lceil3^n/2^L\rceil\,|B|\,2^{d-1}
   \le3^n2^{d-1}\,\delta\,(1+2^L3^{-n}),\qquad\delta=|B|/2^L .
\]
By (5.4), a mark with \(3^n\ge2^L\) contributes a proportion at most
\((1+\tfrac{2n}3)^{1/2}\,2^{-(d-1)/2}\,(2\delta)^{1/2}\). The sum over
\(d\ge1\) of \(2^{-(d-1)/2}\) is \(2+\sqrt2\), and
\(1+\tfrac{2n}3\le S\), so these marks contribute at most
\(5S^{3/2}\delta^{1/2}\). The other marks have \(3^n<2^L\) and are
charged in full.

For \(1\le x<2^s\) write \(x=2^eu\) with \(u<2^{s-e}\) odd. Then
\(\mathcal B_{s,L}(x)=\mathcal B_{s-e,L}(u)\), and the number
\(\mathcal J\) of odd steps of \(x\) among the first \(s\) equals
\(n+1\). The charged event is \(3^{\mathcal J-1}<2^L\). On
\(0\le x<2^s\) the count \(\mathcal J\) is exactly
\({\rm Binom}(s,\tfrac12)\); removing \(x=0\) changes a probability by
at most \(2^{1-s}\). Averaging over \(e\) gives (1.5). ∎

## 6. Remarks and limits

**Why the stages can be chained.** The location reached by a uniform
start is not uniformly distributed, and in principle it could
concentrate on the exceptional set of the next stage. This is the
difficulty described in the introduction of Tao's paper for iterating
the results of Terras and Korec. Lemma 2.3 limits the concentration at
a first passage to a factor \(N^2\), with \(N\) the time allowed. A
one-stage exceptional set with a power saving in its own scale
therefore pulls back to the original starts with the same saving.
Each stage is compared with the original starts directly, so the
losses do not multiply.

**Why it stops at a power of \(\log X\).** The factor \(N^2\) has two
sources: the passage time may take any of \(N\) values, and the
distortion (2.2) is bounded by the number of steps. Both are of order
\(\log X\), so the bound depends on the height of the start. The
saving at a scale \(2^m\) is \(e^{-2\zeta^2m}\), which beats \(N^2\)
only when \(2^m\) exceeds a power of \(\log X\). A multiplicity bound
\(D(\mu)\) depending on the target scale alone would give, by the same
union bound, a count \(\ll X\,D(\log N_0)\,N_0^{-c}\) for every
threshold. No such bound is proved here, although the multiplicities
observed in Section 7 do not grow with the starting height. The known
route to small thresholds is different: Tao's stabilisation property,
used for natural density in
[Theorem ND](NATURAL-DENSITY-ALMOST-BOUNDED.md), makes the passage law
nearly independent of the starting scale.

**Later notes in this repository.** These are written arguments from
concurrent work. They are not covered by the review recorded in
Section 8.

- [RECORD-MINIMUM-DESCENT.md](RECORD-MINIMUM-DESCENT.md): the states
  before a first passage are distinct, which improves (2.2) to
  \(2^uy\le3^kx\,(1+k/(3h))\). This removes the hypothesis \(N\le h\)
  from Lemma 2.3 at the cost of a factor two. Summing the stage errors
  geometrically then gives \((\log X)^2\) in (1.4) and removes the
  condition \(2^{m+1}\ge N_s\) from Theorem 1.
- [CENTRAL-BRIDGE-DENSITY.md](CENTRAL-BRIDGE-DENSITY.md): each single
  total contributes at most \(3\) to the left side of (5.3).
- [CENTRAL-MOMENT-BARRIER.md](CENTRAL-MOMENT-BARRIER.md): the exponent
  \(1/2\) of Lemma 5.3 cannot be raised without a factor exponential
  in the depth.
- [UNIFORM-MINIMUM-BOOTSTRAP.md](UNIFORM-MINIMUM-BOOTSTRAP.md):
  combined with the stability estimate behind Theorem ND, the
  finite-range bound gives a count \(\ll XN_0^{-\rho}\) uniformly in
  \(X\). That conclusion rests on the stability estimate, which is
  written and has no independent review.

**Limits.** These are counts of starts. An exceptional set of size
\(X(\log X)^{-A}\) or \(X^{1-\kappa}\) can contain a divergent orbit
or the members of another cycle. Nothing here bounds a single orbit,
and nothing is asserted after conditioning on an ascending history.

## 7. Numerical illustration

For uniform odd starts in \(D_s\) and the pairs
\((s,\mu)=(14,8),(16,8),(16,10),(17,12)\), the most frequent
first-passage location below \(2^\mu\) receives
\(7.5,\ 7.8,\ 11.6,\ 14.6\) times the average number of starts, and
the mean square of this ratio over the locations is
\(2.8,\ 2.8,\ 3.0,\ 3.0\). In separate floating-point runs over all
starts of \(D_s\) for \(s\le27\) and thresholds \(2^8\) to \(2^{20}\),
which are not part of the verification record, the largest ratio is
close to \(\mu\) and the mean square stays between \(2.7\) and
\(3.1\), with no visible dependence on \(s\). The bound of Lemma 2.3
is far larger. These numbers are observations.

## 8. Verification scope

[`lean/PowerSavingDescent.lean`](../lean/PowerSavingDescent.lean) has
fourteen kernel roots. For Sections 2 to 4: `T_even`, `T_odd`,
`half_le_T`, `affine_lower`, `distortion_upper` and
`one_power_of_three`. For Section 5: `collision_congruence`,
`mark_image_bound`, `scale_bound`, `two_mul_le`, `cross_bound`,
`cauchy_schwarz_list`, `transfer_square` and `transfer_bound`. They
use only `propext` and `Quot.sound`. The note also cites
`fixed_total_injective`, `ranked_square_bound` and `append_outer` of
`lean/SyracuseEnergy.lean` and `iter_class`, `iter_horizon` of
`lean/ProfiniteErgodicity.lean`; the verifier authenticates those
sources against their records.

The [verifier](../src/bin/verify-power-saving-descent.rs) makes these exact
checks.

- *First passages.* For every block \(D_s\), \(6\le s\le16\), and
  every threshold \(2^\mu\), \(3\le\mu<s\): (2.1), both inequalities of
  Lemma 2.1 for each of 786,400 pairs of a start and a threshold, the
  count of Lemma 2.2 in each of 265,869 classes \((u,k,y)\), the
  uniqueness of \(k\) for each \((u,y)\), and (2.3) for a single target
  at every horizon \(2\le N\le h\). The count changes only at a passage
  time, which leaves 258,984 binding pairs of a target and a horizon.
  The largest ratio of the two sides is \(1/3\).
- *Stages.* Lemma 3.1 at 64 pairs of a height \(\sigma\le17\) and
  \(\zeta\in\{1/100,1/50,1/20,1/10\}\). In 25 of them
  \(\sigma^+<\sigma\); in the others the lemma is empty. For the 25
  chains available at heights up to 17, of which 17 have two or more
  stages, every one of 46,061 starts that stay high is located in
  \(A_0\) or in some \(F_j\). The sizes of the \(F_j\) are also compared
  with Lemma 2.3, but in all 35 cases that bound exceeds the block
  size, so this comparison cannot fail.
- *Words.* All 262,143 valuation words of total at most 18, in 171
  groups of fixed length and total: the recursion for \(G\),
  injectivity, the rank bound in each of 146,253 fibres, the second
  bound of (5.3), and the first bound of (5.3) for the partial sums
  over totals up to 18. The largest ratio of the two sides is \(9/20\).
- The closed generating function of \(\sum_wG(w)u^{|w|}\) against the
  enumeration, and its partial sums at \(u=1/4\) against \(n/3\) for
  \(n\le12\).
- *Marks.* The 65,535 pairs of a height \(s\le16\) and an odd start
  below \(2^s\): Lemma 5.1, including distinct words within a mark and
  the laws (5.2), and (5.4) against the \(k\) most popular images for
  every \(k\) in each of 680 marks. These 46,279 sets are extremal, so
  (5.4) holds there for every target set.
- For heights up to 11 and horizons 0, 3, 9: the comparison
  \(M_{K+s}(x)\le M_K(T^tx)\), 3,930 single-mark forms of (5.5), of
  which 1,880 have a nonzero count and a target set that is not full,
  and 342 summed forms, with rational lower bounds for the square
  roots.
- *Proposition 5.* For heights up to 13 and block lengths up to 8: the
  single-mark inequality of Section 5.4,
  \(3^{n+1}N^2\le(2n+3)\,4^t\lceil3^n/2^L\rceil\,|B|\,2^{d-1}\), against
  the \(k\) most frequent blocks of each mark, in 24,099 cases with
  largest ratio \(9/20\); and the sum over marks and (1.5) itself
  against 6,172 extremal sets. At these heights the right sides of the
  last two are at least one, so only the single-mark form has content.

A floating-point section records the multiplicities of Section 7 and
sample values of (1.1). It is not a certificate.

Run

```sh
cargo run --release --locked --bin verify-power-saving-descent -- --threads 16
```

The record is
[`results/power-saving-descent/verification.json`](../results/power-saving-descent/verification.json).

**What is not machine checked.** The probability assembly, Hoeffding's
inequality, the real-variable steps of Lemmas 2.2 to 3.1, the chain,
and all corollaries are written mathematics. The finite checks do not
certify an asymptotic statement. At every enumerated height the right
side of (1.1) exceeds \(2^s\) and the right side of (1.5) exceeds one,
so both final bounds are vacuous there: the lemmas are tested and the
final bounds are not. The first non-vacuous cases are \(s=1511\) for
(1.1) with \(\zeta=1/10\) and \(s=27\) for (1.5).

**Review.** A separate model instance refereed two versions of this
note adversarially, with its own code. For the first version, built on
the fixed-time lemmas now in Section 5, it found no error in a lemma
or a constant and corrected remarks and descriptions of the checks.
For the present version it reported Lemmas 2.1 to 2.3, Lemma 3.1,
Proposition 4.1, Theorem 1, Corollaries 2 to 4 and Proposition 5
correct as stated, reproduced the constants of Section 1, and found no
step that uses uniformity of the passage location or independence
between stages. Its exact tests covered the first-passage lemmas for
every block up to \(s=16\), Lemma 2.3 at horizons \(2\le N\le h\),
chains up to \(s=21\), and (1.5) on all starts below \(2^{28}\) at
three block lengths. Its findings were an inaccurate explanation in
Section 6 and checks in this section that could not fail. Both are
corrected here, and the corrected text was not sent back for a third
round. Neither it nor a literature search found an earlier source for
Corollaries 2 and 3; this is not a claim of priority. It is a model
review, not a human one. It recommended a reading by an outside
expert and a kernel formalisation of Lemmas 2.2, 2.3, 3.1 and
Proposition 4.1 before any outside claim. Neither has been done.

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
  for the fixed-total counting method of Section 5.2, as recorded
  under Proposition 2.10.
