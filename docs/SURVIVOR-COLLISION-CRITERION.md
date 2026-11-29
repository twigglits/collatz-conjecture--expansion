# Collisions of survivor images: a second-moment criterion beyond the horizon

**Status, 2026-11-27: exact identities, elementary inequalities, an open
hypothesis with exhaustive finite evidence, and a family of maps
\(3x-D\) in which that hypothesis fails for explicit constants and its
consequence holds on average. Not a Collatz proof.** The lemmas,
propositions, theorems and corollaries below are written mathematics
without human review. An independent model referee re-derived Sections 1
to 4 and reproduced the finite record by brute force. A second one
reviewed Proposition 7, the remarks of Section 4 and every table against
the record. A third one reviewed Proposition 8, Theorem 9, Corollary 10
and the rest of Section 7 as it then stood, and found no error in the
proofs. Theorem 11, Propositions 12 and 13 and Corollary 14 were added
after that and reviewed by the same referee in a follow-up, which found
no error and one missing line. All corrections are incorporated. Unless
marked
otherwise, every number in Sections 5 and 7 is certified by a native Rust
computation that uses integer arithmetic only; see
[the verification record](../results/survivor-collision-criterion/verification.json).
Nothing here is kernel checked. The hypothesis of Section 4 is not proved
for any length beyond the enumerated ones. The positive-integer Collatz
conjecture remains unresolved.

The [binary continuation note](SURVIVOR-BINARY-CONTINUATION.md) asked how
many starts below \(2^t\) keep their coefficient above one for \(L\) steps
beyond the binary horizon. The residue sieve gives only the survivor count
\(2^{\gamma t+o(t)}\), \(\gamma\approx0.9500\), whatever \(L\) is. That note
showed that uniform exponential decay of Fourier coefficients, for
exponentially many frequencies, would improve the exponent. This note
replaces that requirement by a single second-moment statement and tests it.

- **Written, elementary.** The number of starts below \(2^t\) that survive
  \(L\) further steps is at most a sum of square roots of collision counts:
  the number of pairs of survivors whose images after \(t\) steps agree
  modulo \(2^L\) (Theorem 5).
- **Conditional.** If those collision counts are within a factor \(P\) of
  what a random assignment gives, then at \(L=\lfloor\gamma t\rfloor\) the
  count is at most \(\sqrt P\,(3+2\sqrt t)\,2^{\gamma(1+\gamma)t/2}\), with
  \(\gamma(1+\gamma)/2\approx0.9262\) (Corollary 6). The classical exponent
  is \(\gamma\approx0.9500\).
- **Exact structure.** The image of a survivor is its start rescaled by
  \(3^k/2^t\), up to an offset below \(\tfrac k3\,3^k/2^t\). A collision is
  a divisibility \(2^{t-p+L}\mid3^k\delta-q\), equivalently a run of \(L\)
  equal binary digits in an integer multiple of \(3^{-k}\). Two words that
  share a long suffix collide only if their images are equal, and then
  their starts differ by less than \(k/3\).
- **Certified, finite.** For every survivor class of every length from 20
  to 36 (527,682,754 survivors at length 36) and every modulus \(2^L\), the
  exact collision count is at most \(1.2308\) times the random value. In
  the classes that carry at least a tenth of the survivors it is at most
  \(1.0131\) times, and at most \(1.0025\) times from length 27 on. The
  exact number of starts below \(2^{36}\) that survive \(L\) further steps
  agrees with the density prediction \(\#G_{36+L}/2^L\) to within \(0.11\)
  percent for every tabulated \(L\le96\).
- **The family of additive constants.** For the maps
  \(n\mapsto n/2,\ (3n-D)/2\) the sieve bound is the same for every odd
  \(D\). For \(D=3^k-2^t\) every survivor word of length \(t\) with \(k\)
  ones is the parity word of a periodic point, and for \(D=3^k\) every
  survivor word with \(k\) ones leads a start to the fixed point. For
  these constants the sieve exponent \(\gamma\) is attained and the
  analogue of the hypothesis is false by an exponential factor
  (Propositions 7 and 8). Over all odd constants modulo \(2^{t+L}\) the
  mean of the count is exactly the density prediction. Over the odd
  constants below \(2^{L/\gamma}\) times a power of \(t\) the mean is at
  most 24 times the density prediction, and it is asymptotic to it on a
  slightly longer range (Theorems 9 and 11, written and unconditional).
  So for each large \(t\), all but a proportion \(1/t\) of these constants
  have a count at \(L=ct\) of at most
  \(2^{(\gamma-(1-\gamma)c)t+O(\log t)}\) (Corollary 10). The exceptional
  set depends on \(t\), and nothing follows for a particular constant.
- **Bounded constants.** The collision counts for \(D\) and \(-D\) are
  equal, and for every odd \(D\) they are within the factor \(|D|\) of
  those of \(3x+1\) (Proposition 12). So the hypothesis is one statement
  about all bounded constants, and it does not separate \(3x+1\) from
  \(3x-1\). For the constants \(3^k-2^t\) of either sign the collisions
  are forced by periodic points. So (4.2) in the lowest class, at the
  largest power of two not above the class size, implies
  \(|3^k-2^t|\ge2^{\gamma(1-\gamma)t}/(6\,t^{1.11}P)\) for all \(k\) and
  \(t\ge9\), and the collision hypothesis of Section 4 implies the same
  with \(48\,t^{3.11}P\) (Corollary 14). A proof of the hypothesis would
  therefore yield a lower bound for \(|3^k-2^t|\) that is exponential in
  \(t\). Such bounds are known, by Diophantine approximation.
- **Open.** The collision hypothesis for all lengths. Section 6 explains
  why it sits exactly where the two-adic and three-adic information stop
  being independent.

## 1. Setting

Notation is that of the [binary continuation note](SURVIVOR-BINARY-CONTINUATION.md).
\(T(n)=n/2\) for even \(n\) and \(T(n)=(3n+1)/2\) for odd \(n\). For a word
\(w\in\{0,1\}^t\) with \(k\) ones at positions
\(0\le\tau_0<\cdots<\tau_{k-1}\le t-1\), the integers with parity word \(w\)
form a class modulo \(2^t\) with least element \(N_w\in[0,2^t)\), and
\[
 v_w=T^t(N_w),\qquad 2^t\,T^t(n)=3^kn+c_w,\qquad
 c_w=\sum_{i=0}^{k-1}3^{k-1-i}2^{\tau_i}.                       \tag{1.1}
\]
For a concatenation, \(c_{xz}=3^{|z|_1}c_x+2^{|x|}c_z\), where \(|z|_1\) is
the number of ones of \(z\). The coefficient survivors are
\[
 G_t=\{w:\ 3^{k_i}>2^i\ (1\le i\le t)\},\qquad G_{t,k}=\{w\in G_t:k_t=k\},
\]
with \(k_i\) the number of ones among the first \(i\) letters. Equivalently
\(\tau_0=0\), \(2^{\tau_i}<3^i\) for \(1\le i<k\), and \(2^t<3^k\). Put
\(\beta=\log_23\) and \(\gamma=H(1/\beta)\approx0.94996\), where \(H\) is the
binary entropy.

For \(L\ge0\) and a nonempty class \(G_{t,k}\) let \(A_{t,k}(L)\) be the set
of words \(u\in\{0,1\}^L\) such that \(wu\in G_{t+L}\) for \(w\in G_{t,k}\).
It depends on \((t,k)\) only, and
\[
 \sum_k\#G_{t,k}\,|A_{t,k}(L)|=\#G_{t+L}.                         \tag{1.2}
\]
Let
\[
 M(t,L)=\#\{0\le N<2^t:\ \text{the parity word of length }t+L\text{ of }N
        \text{ lies in }G_{t+L}\}.
\]
Such an \(N\) equals \(N_w\) for the word \(w\in G_t\) of its first \(t\)
parities, and its next \(L\) parities are those of \(v_w\). Hence
\[
 M(t,L)=\sum_k\#\{w\in G_{t,k}:\ u(w)\in A_{t,k}(L)\},            \tag{1.3}
\]
where \(u(w)\) is the parity word of length \(L\) of \(v_w\); it is a
bijective image of \(v_w\bmod2^L\).

By the [finite coefficient-stopping theorem](COEFFICIENT-STOPPING.md), for
\(2\le t+L\le19456\) the number \(M(t,L)\) is exactly the number of integers
\(2\le N<2^t\) with \(T^i(N)\ge N\) for all \(i\le t+L\).

The residue sieve gives \(M(t,L)\le M(t,0)=\#G_t\) for every \(L\). If the
survivor classes modulo \(2^{t+L}\) had their least elements equidistributed,
one would expect \(M(t,L)\approx\#G_{t+L}/2^L\), the **density prediction**.
The bound \(\#G_t\le\tfrac52\,2^{\gamma t}\) follows from
\(\binom s{k+1}\le\tfrac35\binom sk\) for \(3^k>2^s\) (Lemma 9 of the
continuation note) and \(\binom sk\le2^{sH(k/s)}\). It is the source of the
classical bound \(O(X^{\gamma})\) for the number of integers below \(X\) with
infinite stopping time. This note recalls that bound from Lagarias's 1985
survey: Theorem D there bounds the density of integers with stopping time
above \(k\) by \(2^{-\eta k}\), \(\eta=1-\gamma\), and a companion statement
with the same constant counts the integers below \(x\) without finite
stopping time. The online copy of the survey renders the formulas as
images, so the exponent was not re-read. No later improvement of the
exponent was found in a brief search on 2026-11-27. That is not a
literature claim.

The central quantity is the **collision count**
\[
 C_{t,k}(L)=\#\{(w,w')\in G_{t,k}^2:\ v_w\equiv v_{w'}\pmod{2^L}\},
\]
ordered pairs, the diagonal included. If the \(n=\#G_{t,k}\) images were
assigned to residues modulo \(2^L\) independently and uniformly, the expected
count would be \(n+n(n-1)/2^L\). The **random value** below is
\(n^2/2^L+n\).

## 2. Images of survivors

**Lemma 1.** Let \(t\ge2\) and \(w\in G_{t,k}\).

1. \(2^tv_w=3^kN_w+c_w\) and \(0<c_w<\tfrac k3\,3^k\).
2. \(0\le v_w<3^k\).
3. \(v_w=\lceil3^kN_w/2^t\rceil+j_w\) with an integer
   \(0\le j_w<\tfrac k3\,3^k/2^t\).

*Proof.* The identity is (1.1). Next,
\(c_w/3^k=\sum_{i<k}2^{\tau_i}/3^{i+1}\). The term \(i=0\) is \(1/3\) and the
others are below \(1/3\); there is another term because \(t\ge2\) forces
\(k\ge2\). For part 2, \(T\) maps nonnegative integers to nonnegative
integers and negative integers to negative integers. So \(v_w\ge0\), and
\(N_w-2^t<0\) has the same parity word, hence
\(T^t(N_w-2^t)=v_w-3^k<0\). For part 3 let
\(r\in[0,2^t)\) with \(r\equiv-3^kN_w\pmod{2^t}\). Then \(c_w\equiv r\), so
\(c_w=r+2^tj_w\) with \(j_w\ge0\), and
\((3^kN_w+r)/2^t=\lceil3^kN_w/2^t\rceil\). \(\square\)

So \(v_w/3^k=N_w/2^t+c_w/(2^t3^k)\): the image is the start rescaled by the
real factor \(3^k/2^t\), which lies in \((1,3)\) for the lowest class, up to
fewer than \(k/3\) units of that factor. The low \(L\) bits of \(v_w\) are
bits \(t\) to \(t+L-1\) of the integer \(3^kN_w+c_w\).

**Lemma 2.** Let \(t\ge2\).

1. For every integer \(z\), at most \(\lceil k/3\rceil\) words
   \(w\in G_{t,k}\) have \(v_w=z\).
2. \(C_{t,k}(L)\le\lceil k/3\rceil\,\lceil3^k/2^L\rceil\,\#G_{t,k}\).

*Proof.* If \(v_w=v_{w'}\) with \(w\ne w'\), then
\(3^k(N_w-N_{w'})=c_{w'}-c_w\), and \(N_w\ne N_{w'}\) because distinct words
give distinct classes. The offsets of the words of one fibre are therefore
distinct, pairwise congruent modulo \(3^k\), and lie in an interval of length
\(\tfrac k3\,3^k\). For part 2 fix \(w\). The images of its partners lie in
\([0,3^k)\cap(v_w+2^L\mathbf Z)\), which has at most
\(\lceil3^k/2^L\rceil\) elements, each with at most \(\lceil k/3\rceil\)
preimages. \(\square\)

For \(2^L\ge3^k\) this is the random value up to the factor
\(\lceil k/3\rceil\). For \(2^L\le\#G_{t,k}\) it exceeds the random value by
a factor of order \(k\,3^k/\#G_{t,k}\), which is about \(2^{(1-\gamma)t}\)
in the lowest classes. That factor is the whole problem.

## 3. Collisions as divisibility

**Proposition 3.** Let \(t\ge2\) and \(w\ne w'\) in \(G_{t,k}\). Let
\(p\ge1\) be the length of their longest common prefix, \(w=ax\),
\(w'=ax'\), \(s=t-p\), and
\[
 \delta=\frac{N_{w'}-N_w}{2^p},\qquad q=c_x-c_{x'} .
\]
Then \(\delta\) is an odd integer with \(|\delta|<2^s\), and for every
\(L\ge0\)
\[
 v_w\equiv v_{w'}\pmod{2^L}\iff 2^{\,s+L}\mid3^k\delta-q .        \tag{3.1}
\]
If moreover \(x=yz\) and \(x'=y'z\) with a common suffix \(z\), and
\(n=k-|z|_1\), then \(2^{s+L}\mid3^k\delta-q\) if and only if
\(2^{s+L}\mid3^n\delta-(c_y-c_{y'})\).

*Proof.* Both starts lie in the class of \(a\), so \(N_w=N_a+2^pj\) and
\(N_{w'}=N_a+2^pj'\) with \(0\le j,j'<2^s\), and \(\delta=j'-j\). It is odd
because the words of length \(p+1\) differ. With \(\kappa=|a|_1\),
\(T^p(N_w)=v_a+3^\kappa j\) and \(T^p(N_{w'})=v_a+3^\kappa j'\). Both \(x\)
and \(x'\) have \(k-\kappa\) ones and length \(s\), so by (1.1)
\[
 v_{w'}-v_w=\frac{3^{k-\kappa}3^\kappa(j'-j)+c_{x'}-c_x}{2^s}
           =\frac{3^k\delta-q}{2^s}.
\]
For the last claim, \(c_{yz}-c_{y'z}=3^{|z|_1}(c_y-c_{y'})\), so
\(3^k\delta-q=3^{|z|_1}\bigl(3^n\delta-(c_y-c_{y'})\bigr)\), and
\(3^{|z|_1}\) is odd. \(\square\)

*Digit form.* Since \(|\delta|<2^s\) and \(\delta\equiv q3^{-k}\) modulo
\(2^s\), (3.1) says that the binary digits of the 2-adic integer
\(q\,3^{-k}=(X_{w'}-X_w)/2^p\) at positions \(s,\dots,s+L-1\) are all equal:
zeros if \(\delta>0\), ones if \(\delta<0\). A collision is a run of \(L\)
equal digits in an integer multiple of \(3^{-k}\), at the depth of the first
letter where the words differ. These are the runs of Section 5 of the
continuation note, with the multiplier \(q\) in place of a fixed frequency.
For two words that differ by exchanging one adjacent pair of letters,
\(q=\pm3^{j}\) for some \(j\), and a collision is a run of length \(L\) in
\(3^{-n}\) itself.

**Proposition 4 (pairs with a long common suffix).** In the setting of
Proposition 3 with a common suffix \(z\), let \(m_1=|y|_1\) and
\(n=k-|z|_1\). If \(3^n\le2^{L-1}\) and \(v_w\equiv v_{w'}\pmod{2^L}\), then
\[
 3^n\delta=c_y-c_{y'}\qquad\text{and}\qquad
 0<|N_w-N_{w'}|=2^p|\delta|<\frac{m_1}3 .
\]
In particular such a pair never collides when \(m_1\le3\cdot2^p\).
Since \(3^k\delta-q=3^{|z|_1}(3^n\delta-(c_y-c_{y'}))\), the equality says
\(v_w=v_{w'}\): under \(3^n\le2^{L-1}\) a collision modulo \(2^L\) happens
only between equal images. Consequently, by Lemma 2, for every \(t\), \(k\)
and \(L\), at most \((\lceil k/3\rceil-1)\,\#G_{t,k}\) ordered pairs \(w\ne w'\) in \(G_{t,k}\) collide
modulo \(2^L\) and have at most \(\log_3(2^{L-1})\) ones outside their
longest common suffix.

*Proof.* Let \(\kappa=|a|_1\ge1\), so \(n=\kappa+m_1\). The \(i\)-th one of
\(y\), at position \(\tau_i\) of \(y\), is one number \(\kappa+i\ge1\) of
\(w\), at position \(p+\tau_i\). Survival gives
\(2^{p+\tau_i}<3^{\kappa+i}\), hence
\[
 0<c_y=\sum_{i<m_1}3^{m_1-1-i}2^{\tau_i}<\frac{m_1\,3^{n-1}}{2^p},
\]
and the same for \(y'\). Therefore
\(|3^n\delta-(c_y-c_{y'})|<3^n2^s+m_13^{n-1}\le3^n2^{s+1}\), because
\(m_1\le s\le2^s\). If \(3^n\le2^{L-1}\) this is below \(2^{s+L}\), and by
Proposition 3 the divisibility forces \(3^n\delta=c_y-c_{y'}\). Then
\(|\delta|<m_1/(3\cdot2^p)\), and \(\delta\ne0\) because \(w\ne w'\). For
the count, the partners of \(w\) lie in its fibre, which has at most
\(\lceil k/3\rceil\) words by Lemma 2. \(\square\)

So collisions between words that agree on a long final stretch are
controlled unconditionally and without any digit information. The pairs
that matter are those that differ within the last \(t-L+O(\sqrt t)\)
letters. For \(L\) near \(\gamma t\) these are almost all pairs.

## 4. The second-moment criterion

**Theorem 5.** For all \(t\ge2\) and \(L\ge0\),
\[
 M(t,L)\le\sum_k\bigl(|A_{t,k}(L)|\;C_{t,k}(L)\bigr)^{1/2}.       \tag{4.1}
\]
If \(P\ge1\) and
\[
 C_{t,k}(L)\le P\Bigl(\frac{(\#G_{t,k})^2}{2^L}+\#G_{t,k}\Bigr)
 \qquad\text{for every }k,                                       \tag{4.2}
\]
then
\[
 M(t,L)\le\sqrt P\,\Bigl[\Bigl(\frac{\#G_t\,\#G_{t+L}}{2^L}\Bigr)^{1/2}
        +\bigl(t\,\#G_{t+L}\bigr)^{1/2}\Bigr].                   \tag{4.3}
\]

*Proof.* Let \(n_k(u)\) be the number of \(w\in G_{t,k}\) with \(u(w)=u\).
Two words have the same \(u\) exactly when their images agree modulo
\(2^L\), so \(\sum_un_k(u)^2=C_{t,k}(L)\). By (1.3) and Cauchy–Schwarz,
\[
 M(t,L)=\sum_k\sum_{u\in A_{t,k}(L)}n_k(u)
 \le\sum_k|A_{t,k}(L)|^{1/2}\,C_{t,k}(L)^{1/2}.
\]
Write \(n_k=\#G_{t,k}\) and \(a_k=|A_{t,k}(L)|\). Under (4.2),
\((a_kC_{t,k})^{1/2}\le\sqrt P\,\bigl(2^{-L/2}n_k^{1/2}(a_kn_k)^{1/2}
+(a_kn_k)^{1/2}\bigr)\). Sum over \(k\), apply Cauchy–Schwarz to each sum,
and use (1.2), \(\sum_kn_k=\#G_t\), and the fact that at most \(t\) classes
are nonempty. \(\square\)

**Corollary 6.** Let \(t\ge2\) and \(L=\lfloor\gamma t\rfloor\). If (4.2)
holds at \((t,L)\), then
\[
 M(t,L)\le\sqrt P\,(3+2\sqrt t)\;2^{\gamma(1+\gamma)t/2},
 \qquad\frac{\gamma(1+\gamma)}2\approx0.9262 .
\]

*Proof.* Insert \(\#G_s\le\tfrac52\,2^{\gamma s}\) in (4.3). The first term
is at most \(\tfrac52\,2^{\gamma t-(1-\gamma)L/2}\), and
\(L\ge\gamma t-1\). The second is at most
\((\tfrac52t)^{1/2}2^{\gamma(t+L)/2}\), and \(L\le\gamma t\). \(\square\)

Hence, if (4.2) held with \(P=t^{O(1)}\) at \(L=\lfloor\gamma t\rfloor\) for
all large \(t\), the number of starts below \(X\) with no coefficient drop
through time \(1.95\log_2X\) would be at most \(X^{0.9262+o(1)}\). This is the
**collision hypothesis**. It is not proved.

*Remarks.*

1. If (4.2) is available only at \(L=\lfloor ct\rfloor\) with \(c<\gamma\),
   the same computation gives the exponent \(\gamma-(1-\gamma)c/2\).
2. Lemma 2 gives (4.2) with \(P\) of order \(k\,3^k/\#G_{t,k}\), about
   \(2^{(1-\gamma)t}\). Inserted in (4.1) this gives nothing below the
   sieve bound, for any \(L\).
3. A saving over Lemma 2 helps only if it exceeds the power \(1-\gamma\).
   A bound \(C_{t,k}(L)\le t^{O(1)}(2^t/2^L)^{\gamma-\eta}\,\#G_{t,k}\) for
   every \(k\) at \(L=\lfloor(1-\kappa)t\rfloor\) would give the exponent
   \(\gamma-\eta\kappa/2\), by (4.1), Cauchy–Schwarz over \(k\) and (1.2).
   With \(\eta=0\) it gives \(\gamma\) (Section 6). Since
   \(C_{t,k}(L)\ge(\#G_{t,k})^2/2^L\), such a bound requires
   \(\eta\le(1-\gamma)(1-\kappa)/\kappa\), and \(\eta\le\gamma\) because
   \(C_{t,k}(L)\ge\#G_{t,k}\). For \(1-\kappa\le\gamma\) the bound with
   \(\eta=(1-\gamma)(1-\kappa)/\kappa\) follows from (4.2) with
   \(P=t^{O(1)}\), and the exponent is that of Remark 1.
4. The square root in (4.1) loses a factor: the density prediction is
   \(n\,|A|/2^L\) and (4.1) with the random value gives
   \(n\,(|A|/2^L)^{1/2}\). The analogous statement for \(2r\)-fold
   coincidences would give \(n\,(|A|/2^L)^{1-1/2r}\), and exponents
   decreasing from \(0.9262\) towards \(\gamma^2\approx0.9024\).
   Only \(r=1\) is examined here.

## 5. What is observed

Unless marked otherwise, every number in this section is in the record or
follows from it by the arithmetic stated. The record comes from an
exhaustive enumeration of \(G_t\) with machine integers, class counts
checked against the exact recursion, and exact integer comparisons. Ratios
with six decimals are rounded down.

**Collision counts.** For every length from 20 to 36, every class
\(G_{t,k}\) and every \(1\le L\le64\), the verifier computes \(C_{t,k}(L)\)
exactly and compares it with the random value \(n^2/2^L+n\). For
\(2^L>4\cdot3^k\) only equal images collide, so the count is constant from
there on and the ratio for every larger \(L\) is bounded as well. The table
lists, for each length, the largest ratio over all classes with the size of
the class where it occurs, and the extreme ratios over the classes that
carry at least a tenth of the survivors.

| \(t\) | survivors | largest ratio, any class | class size | largest, classes \(\ge10\%\) | smallest, classes \(\ge10\%\) | equal-image pairs | longest survival |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 27,328 | 1.007688 | 2,595 | 1.006463 | 0.930082 | 0 | 162 |
| 21 | 46,611 | 1.016077 | 3,355 | 1.001982 | 0.946377 | 0 | 202 |
| 22 | 93,222 | 1.041587 | 187 | 1.006674 | 0.969968 | 0 | 201 |
| 23 | 168,807 | 1.062258 | 207 | 1.001924 | 0.957861 | 0 | 222 |
| 24 | 286,581 | 1.090454 | 1,472 | 1.003166 | 0.963153 | 0 | 262 |
| 25 | 573,162 | 1.230769 | 23 | 1.013082 | 0.960505 | 0 | 272 |
| 26 | 1,037,374 | 1.229166 | 24 | 1.010201 | 0.969030 | 0 | 349 |
| 27 | 1,762,293 | 1.105185 | 25 | 0.999999 | 0.973174 | 0 | 348 |
| 28 | 3,524,586 | 1.050429 | 322 | 0.999999 | 0.971329 | 0 | 366 |
| 29 | 6,385,637 | 1.038227 | 348 | 1.000159 | 0.966586 | 0 | 365 |
| 30 | 12,771,274 | 1.030057 | 375 | 1.000933 | 0.968928 | 0 | 364 |
| 31 | 23,642,078 | 1.007460 | 403 | 1.000131 | 0.977681 | 0 | 401 |
| 32 | 41,347,483 | 1.013568 | 3,968 | 1.002465 | 0.984925 | 0 | 414 |
| 33 | 82,694,966 | 1.028571 | 31 | 1.002296 | 0.991140 | 0 | 413 |
| 34 | 151,917,636 | 1.062500 | 32 | 1.001060 | 0.992426 | 10 | 512 |
| 35 | 263,841,377 | 1.047619 | 33 | 1.002366 | 0.989894 | 40 | 511 |
| 36 | 527,682,754 | 1.011450 | 558 | 1.001544 | 0.986614 | 100 | 510 |

So (4.2) holds with \(P=1.230770\) for every class of every length from
20 to 36 and every \(L\ge1\). The largest ratio is in a class of 23 words
at length 25. In the classes that carry at least a tenth of the survivors the
ratio is below \(1.013083\) (length 25), and below \(1.002466\) for
every length from 27 to 36. It is at least \(0.930082\), and at least
\(0.966586\) from length 27 on.

The deviations are small but they are not sampling noise. For the largest
class at \(t=36\) (\(k=24\), 169,991,585 words) the ratios at
\(L=4,8,\dots,40\) are
\(0.999999,\ 0.999999,\ 0.999994,\ 0.999949,\ 1.000290,\ 0.997514,\ 0.996589,\ 0.996862,\ 0.997964,\ 0.999845\). The largest is
\(1.001544\) at \(L=26\), about thirty standard deviations
of a random assignment (arithmetic from the recorded counts), and the
smallest is \(0.987885\) at \(L=30\). The random value includes
the diagonal \(n\). Without it, the collisions of distinct words in that
class are \(0.918\), \(0.175\) and \(0.002\) of \(n(n-1)/2^L\) at
\(L=32,36,40\), rounded to three decimals: as \(2^L\) approaches \(3^k\) the images collide far less
often than independent uniform residues would.

At the lengths 20 to 36, distinct words with equal images occur only at
the lengths 34, 35 and 36: there are 10, 40 and 100 ordered pairs. Every
such pair is checked at word level in a second pass over the survivor
tree. In each of them the starts differ by 4 and the words share exactly
their first two letters, no fibre has more than two words, and the
conclusion of Proposition 4 holds for every common suffix, 260 cases in
all. The bound of Lemma 2 holds for every class and every \(L\le64\), and
the Cauchy–Schwarz inequality behind (4.1) holds class by class in all
9,049 cases.

**Starts that survive beyond the horizon.** The verifier follows every
survivor of length \(t\) until its coefficient drops, which gives
\(M(t,L)\) for every \(L\). For \(t=36\):

| \(L\) | \(M(36,L)\) | \(M(36,L)\,2^L/\#G_{36+L}\) | share of \(\#G_{36}\) |
|---:|---:|---:|---:|
| 1 | 483,689,514 | 1.000000 | 0.916629 |
| 4 | 400,176,194 | 0.999997 | 0.758365 |
| 8 | 325,786,988 | 1.000000 | 0.617391 |
| 16 | 203,665,927 | 1.000018 | 0.385962 |
| 32 | 84,804,977 | 0.999959 | 0.160712 |
| 48 | 38,483,382 | 1.000391 | 0.072929 |
| 64 | 16,410,577 | 1.000532 | 0.031099 |
| 80 | 7,924,858 | 0.999744 | 0.015018 |
| 96 | 3,845,116 | 0.998918 | 0.007286 |
| 160 | 254,215 | 1.005241 | 0.000481 |
| 224 | 17,925 | 0.996605 | 0.000033 |
| 288 | 1,705 | 1.137105 | 0.000003 |
| 352 | 127 | 0.990234 |  |
| 416 | 19 | 1.753653 |  |
| 480 | 7 | 6.920639 |  |

At \(L=34\), near \(0.95t\), the count is 72,264,023 and the density
prediction \(\lfloor\#G_{70}/2^{34}\rfloor\) is 72,265,017. For the tabulated
\(L\le96\) the count is within \(0.11\) percent of the prediction, and
at \(L=160\), more than four times the horizon length further on, within
\(0.53\) percent. The rows for the other lengths are in the record. By
the finite coefficient-stopping theorem all these counts are counts of
integers with no descent.

For \(L\ge288\) the counts are small and the ratio departs from one:
\(1.137105, 0.990234, 1.753653\) and \(6.920639\) at
\(L=288, 352, 416\) and \(480\). A scratch computation that is not part of the
record shows that these starts are not independent events: the 1,705 starts
at \(L=288\) fall into 564 groups that share a trajectory while they
survive, and the 7 starts at \(L=480\) lie on a single trajectory. The
longest survivals in the table above, 414 at \(t=32\) and 510 at
\(t=36\), are the stopping times \(447=32+414+1\) and \(547=36+510+1\) of
the starts 2,788,008,987 and 12,235,060,455; the same scratch computation
confirms both by direct iteration.

**What (4.1) gives at these lengths.** The verifier evaluates the right
side of (4.1) with the exact collision counts for every \(L\) up to
\(\log_2(4\cdot3^t)+2\). The figures are sums of class-wise ceilings.

| \(t\) | \(\#G_t\) | smallest right side of (4.1) | at \(L\) | \(M(t,L)\) there | below \(\#G_t\) for |
|---:|---:|---:|---:|---:|---:|
| 20 | 27,328 | 18,532 | 9 | 12,428 | \(1\le L\le13\) |
| 24 | 286,581 | 189,871 | 11 | 128,567 | \(2\le L\le16\) |
| 28 | 3,524,586 | 2,070,836 | 15 | 1,270,748 | \(1\le L\le20\) |
| 32 | 41,347,483 | 22,840,491 | 19 | 12,732,445 | \(2\le L\le24\) |
| 36 | 527,682,754 | 262,750,387 | 23 | 132,094,330 | \(1\le L\le28\) |

At each of the seventeen lengths the smallest value is between
\(0.497\) and \(0.711\) of the survivor count, and the range of \(L\) on
which (4.1) beats the sieve bound is an interval that starts at 1 or 2.
In the tabulated rows the true count is between \(0.50\) and \(0.68\) of
the bound at the best \(L\); the gap is the square-root loss of Remark 4. For \(L\) near \(\gamma t\) the right side
exceeds the survivor count at these lengths: at \(t=36\), \(L=34\) it is
2,969,587,513. The polynomial factors outweigh the exponential gain of
Corollary 6 there.

**What the hypothesis would give at large lengths.** The right side of
(4.1) with \(C_{t,k}(L)\) replaced by the random value involves only
\(\#G_{t,k}\) and \(|A_{t,k}(L)|\), which are computed exactly at any
length. For each \(t\) the record has six values \(L=\lfloor ct/20\rfloor\),
\(c\in\{10,14,16,18,19,20\}\). The table gives, for each \(t\), the \(L\)
with the largest saving and \(L=\lfloor19t/20\rfloor\), which equals
\(\lfloor\gamma t\rfloor\) at each tabulated \(t\). Entries are base-two logarithms
truncated to two decimals; each is accurate to a sixteenth of a bit.

| \(t\) | \(L\) | \(\log_2\#G_t\) | \(\log_2\) of the bound under (4.2), \(P=1\) | saving in bits | \(\log_2\) of the density prediction |
|---:|---:|---:|---:|---:|---:|
| 64 | 44 | 54.62 | 52.87 | 1.75 | 51.50 |
| 64 | 60 | 54.62 | 56.81 | \(-\)2.18 | 50.43 |
| 128 | 102 | 114.25 | 110.75 | 3.50 | 107.93 |
| 128 | 121 | 114.25 | 115.75 | \(-\)1.50 | 106.81 |
| 256 | 204 | 234.50 | 228.18 | 6.31 | 223.06 |
| 256 | 243 | 234.50 | 234.06 | 0.43 | 220.93 |
| 512 | 460 | 476.18 | 463.06 | 13.12 | 451.87 |
| 512 | 486 | 476.18 | 470.56 | 5.62 | 450.50 |
| 1024 | 921 | 961.12 | 936.00 | 25.12 | 913.68 |
| 1024 | 972 | 961.12 | 944.12 | 17.00 | 911.12 |
| 2048 | 1843 | 1932.43 | 1883.68 | 48.75 | 1838.87 |
| 2048 | 1945 | 1932.43 | 1892.12 | 40.31 | 1833.68 |
| 4096 | 3686 | 3876.43 | 3780.93 | 95.50 | 3690.62 |
| 4096 | 3891 | 3876.43 | 3788.75 | 87.68 | 3680.31 |

At \(t=4096\) the saving is \(0.0233\,t\) bits at \(L=\lfloor0.9t\rfloor\), where
Remark 1 gives \(0.0225\,t\) up to \(O(\log t)\), and \(0.0214\,t\) at
\(L=\lfloor0.95t\rfloor\), where Corollary 6 gives \(0.0238\,t\) up to
\(O(\log t)\). At \(L=\lfloor0.95t\rfloor\) the bound is below the survivor
count only from \(t=256\) on, and at \(L=t\) it is above it at every
tabulated \(t\). These rows are conditional: they are what Theorem 5 would
give under (4.2), not bounds that have been proved.

**Structure.** At the lengths 10, 12, 14 and 16 the verifier checks Lemma
1 for every survivor, and for every ordered pair of distinct words of one
class: the fibre bound of Lemma 2, the equivalence (3.1) for every \(L\)
with \(2^L<4\cdot3^k\), and Proposition 4 with the longest common suffix.
That is 1,741,024 ordered pairs and 34,154,836 instances of (3.1). The
hypothesis \(3^n\le2^{L-1}\) of Proposition 4 holds in 4,060,068 of them,
and none of those collides, so at these lengths the proposition is
checked only in the form "no collision". Its equality case is the one
checked on the pairs with equal images at the lengths 34 to 36.

## 6. Why the hypothesis sits at the Chinese-remainder barrier

This section is heuristic. It records why elementary counting stops
exactly at the exponent \(\gamma\).

*Progressions.* By Lemma 2 the question is how many images lie in a
progression \(v+2^L\mathbf Z\) inside \([0,3^k)\). It has
\(Q=3^k/2^L\) terms. Lemma 2 allows all of them, and (4.2) asks for about
\(Q\,\#G_{t,k}/3^k\). The residue of an image modulo \(3^i\) is determined
by the last \(i\) odd steps of the word, and for typical words these
residues occupy about \(3^{\gamma i}\) classes. A progression of \(Q\) terms
with difference \(2^L\) meets every class modulo \(3^i\) equally often only
while \(3^i\le Q\). Using the three-adic information up to that point
gives at most about \(Q^{\gamma}\) images in the progression. Inserted in
(4.1), with \(|A|\approx2^{\gamma L}\) and \(\#G\approx2^{\gamma t}\),
\[
 \bigl(2^{\gamma L}\cdot2^{\gamma t}\cdot2^{\gamma(t-L)}\bigr)^{1/2}
 =2^{\gamma t},
\]
which is the sieve bound again, for every \(L\). The same happens from the
binary side. The count of integers below \(3^k\) that satisfy a three-adic
condition of depth \(i\) and a two-adic condition of depth \(L\) is the
product of the two densities only while \(3^i2^L\le3^k\), and at the limit
of that range the product is \((3^k)^{\gamma}\). A gain needs the joint
distribution of images modulo \(3^i\) and modulo \(2^L\) with
\(3^i2^L>3^k\), where the two conditions on one integer below \(3^k\) are no
longer independent. That is the content of (4.2).

*Rescaling.* By Lemma 1 the images are the survivor starts multiplied by
the real number \(3^k/2^t\), rounded up, and shifted by the integers
\(j_w<\tfrac k3\,3^k/2^t\); the shifts decide the collisions. The survivor
starts are defined by their low binary digits. The hypothesis bounds the
number of pairs whose difference \(N_w-N_{w'}\) lies at the offset
\((c_{w'}-c_w)/3^k\), which is less than \(k/3\) in size, from a multiple
of \(2^{t+L}/3^k\).

*Fourier form.* Parseval gives
\(2^LC_{t,k}(L)=\sum_{h\bmod2^L}|\sum_{w\in G_{t,k}}e(hv_w/2^L)|^2\), and
by Lemma 2 of the continuation note \(v_w\equiv-3^kj_L(w)\), where
\(j_L(w)\) is the integer formed by bits \(t\) to \(t+L-1\) of \(X_w\). So
(4.2) is a mean-square bound, over all frequencies modulo \(2^L\), for the
Fourier coefficients of the truncated points \(j_L(w)/2^L\). The
coefficients \(F_{t,k}(h;L)\) of that note are those of
\(X_w/2^{t+L}=j_L(w)/2^L+N_w/2^{t+L}\) and differ term by term by the
phase \(e(hN_w/2^{t+L})\). The conjecture stated there asks for a bound at each
frequency. The hypothesis here asks only for
the mean square, but over all frequencies, including the structured ones.
Large coefficients at a few frequencies are compatible with it.

*Digit runs.* By Proposition 3 every collision is a run of \(L\) equal
digits. For two words that differ by a local exchange the run is in
\(3^{-n}\) itself and has length of order \(t\); for large \(t\) such runs
are excluded by Ridout-type theorems, which are not used or verified here.
For pairs with long differing stretches the multiplier \(q\) is large and
no such theorem applies. Proposition 4 removes the pairs with a long common
suffix. Nothing here controls the remaining pairs.

## 7. The family of additive constants

For an odd integer \(D\) of either sign let \(T_D(n)=n/2\) for even \(n\)
and \(T_D(n)=(3n-D)/2\) for odd \(n\). So \(T_{-1}=T\) is the map of
\(3x+1\) and \(T_1\) is the map of \(3x-1\). In \(\mathbf Z_2\),
\[
 -\frac{T_D(n)}D=T\Bigl(-\frac nD\Bigr),                        \tag{7.1}
\]
and \(n\) and \(-n/D\) have the same parity. Hence the parity word of
length \(s\) of \(n\) under \(T_D\) is the parity word of \(-n/D\) under
\(T\). It depends only on \(n\bmod2^s\) and on \(D\bmod2^s\), every word of
length \(s\) occurs for exactly one residue \(n\), and \(n\) has the word
\(u\) exactly when \(n\equiv-DN_u\pmod{2^s}\). In particular, for every
\(D\) and \(s'\le s\), at most \(\#G_{s'}\) integers \(0\le n<2^{s'}\) have a
survivor word of length \(s\) under \(T_D\): the sieve bound does not
depend on \(D\). Let
\[
 M_D(t,L)=\#\{0\le n<2^t:\ \text{the parity word of length }t+L\text{ of }n
 \text{ under }T_D\text{ lies in }G_{t+L}\},
\]
so \(M_{-1}=M\). Section 4 used nothing else about \(T\): (1.3), Theorem 5
and Corollary 6 hold for \(T_D\) with the images \(T_D^t(n)\) of the least
nonnegative starts, where \(2^tT_D^t(n)=3^kn-Dc_w\) for a start with the
word \(w\).

This section shows three things. For the constants \(3^k-2^t\) and \(3^k\)
the sieve bound is attained and the analogue of (4.2) is false. Over all
constants modulo \(2^{t+L}\) the density prediction is exactly the mean.
And over the constants below \(2^{L/\gamma}\) times a power of \(t\), a
range that lies below \(2^t\) when \(L\le\gamma t-C\log t\), the mean is at
most 24 times the density prediction, and it is asymptotic to it on a
slightly longer range.

### 7.1 The constants \(3^k-2^t\)

**Proposition 7.** Let \(t\ge2\), \(3^k>2^t\), \(D=3^k-2^t\) and
\(w\in G_{t,k}\).

1. \(c_w\) is a positive integer, \(T_D^t(c_w)=c_w\), and the parity word
   of \(c_w\) under \(T_D\) is \(w\) repeated. Every prefix of that
   sequence is a coefficient survivor.
2. The points \(c_w\), \(w\in G_{t,k}\), are distinct and below
   \(\tfrac k3\,3^k\). There are at least \(\binom tk/t\) of them.
3. For \(L\le t\), two of them agree modulo \(2^L\) exactly when their
   words share the first \(L\) letters.

*Proof.* The 2-adic integer \(x=c_w/(2^t-3^k)\) is fixed by
\(\psi(y)=(2^ty-c_w)/3^k\). Now \(\psi(y)\equiv-c_w/3^k=X_w\pmod{2^t}\), and
\(X_w\) has parity word \(w\) (Lemma 1 of the continuation note). So \(x\)
has parity word \(w\), and \(T^t(x)=(3^kx+c_w)/2^t=x\). Hence the parity
sequence of \(x\) under \(T\) is \(w\) repeated, and \(c_w=-Dx\). By (7.1)
the orbit of \(c_w\) under \(T_D\) is \(-D\) times the orbit of \(x\),
which consists of the fixed points \(c_{w'}/(2^t-3^k)\) of the rotations
\(w'\) of \(w\). So the orbit consists of the positive integers \(c_{w'}\).
A prefix of length \(jt+i\) has coefficient \((3^k/2^t)^j3^{k_i}/2^i>1\).
For part 2, \(c_w\) determines \(w\): \(\tau_0\) is its 2-adic valuation,
\(\tau_1\) is that of \(c_w-3^{k-1}2^{\tau_0}\), and so on. The size is
Lemma 1, and the count is part 3 of Lemma 9 of the continuation note. For
part 3, modulo \(2^L\) only the ones at positions below \(L\) contribute,
and the same valuations recover them. \(\square\)

Take \(k=k_{\min}(t)\), so \(3^{k-1}\le2^t\), and let \(s\) be the least
exponent with \(k\,3^{k-1}\le2^s\). Then \(s\le t+\lceil\log_2t\rceil\) and
all the points lie below \(2^s\). For \(T_D\), at least
\(\binom tk/t=2^{\gamma t-O(\log t)}\) starts below \(2^s\) survive for
ever, and the sieve bound is \(\#G_s\le2^{\gamma t+O(\log t)}\). The
exponent \(\gamma\) is attained. By Corollary 6 for \(T_D\) at length
\(s\), the analogue of (4.2) at \(L=\lfloor\gamma s\rfloor\) then needs
\(P\ge2^{\gamma(1-\gamma)t-O(\log t)}\). Each of these constants is
exceptional at one scale: \(D<2^{t+1}\) is at most of the size of the
starts, and nothing is said about starts far above \(2^s\) for that
\(D\).

The mechanism is visible at length \(t\), still with \(k=k_{\min}(t)\).
The least start of the class of
\(w\) is \(c_w-2^tj_w\) with \(j_w=\lfloor c_w/2^t\rfloor<k\), and its image
after \(t\) steps is \(c_w-3^kj_w\). By part 3 the collision count of the
points \(c_w\) modulo \(2^L\) is \(\sum_pn_p^2\), where \(n_p\) is the
number of words of \(G_{t,k}\) with prefix \(p\) of length \(L\). The
prefixes are survivors, so this is at least
\(n^2/\#G_L\ge\tfrac25\,n^2\,2^{-\gamma L}\). Words with the same prefix and
the same \(j_w\) have images that agree modulo \(2^L\). So the collision
count of the class is at least
\[
 \frac1k\sum_pn_p^2\ \ge\ \frac2{5k}\,n^2\,2^{-\gamma L},
\]
against the random value \(n^2/2^L+n\).

**Certified.** For sixteen pairs \((t,k)\) the verifier checks parts 1 and 2
for every word, part 3 for every \(L\le t\), and the image of the least
start of every class. The table lists five of the cases with
\(k=k_{\min}(t)\). Here \(s\) is as above, the ratios are those of the
collision count of the class to the random value, and the last column,
computed for \(s\le22\), is the number of starts below \(2^s\) whose
coefficient stays above one for 4000 steps beyond \(s\) under \(T_D\).
Shares and ratios in this section are rounded to the nearest unit of the
last decimal.

| \(t\) | \(k\) | \(D\) | periodic points | \(2^s\) | share of \(\#G_s\) | ratio at \(L=12\) | ratio at \(L=16\) | survive 4000 steps |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 11 | 111,611 | 961 | \(2^{20}\) | 0.035 | 2.74 | 0.99 | 2,376 |
| 19 | 12 | 7,153 | 2,652 | \(2^{22}\) | 0.028 | 6.90 | 1.57 | 10,180 |
| 24 | 16 | 26,269,505 | 108,950 | \(2^{28}\) | 0.031 | 8.24 | 9.69 |  |
| 27 | 18 | 253,202,761 | 663,535 | \(2^{32}\) | 0.016 | 7.43 | 11.66 |  |
| 30 | 19 | 88,519,643 | 1,900,470 | \(2^{33}\) | 0.023 | 14.10 | 21.82 |  |

The last column exceeds the number of periodic points, because starts
that are not periodic survive as well. It is the same at 256 and at 1024
further steps. For \(t=19\), \(D=7153\), \(s=22\): 35,710, 12,229 and
10,180 starts survive 16, 64 and 256 further steps under \(T_D\). Under
\(T\) the counts are 29,097, 1,873 and 0, and the density prediction,
rounded down, gives 29,522, 2,027 and 0.

### 7.2 The constants \(3^k\)

**Proposition 8.** Let \(k\ge1\), \(D=3^k\) and \(w\in G_{s,k}\), so
\(2^s<3^k\). Then \(n=2^s+c_w\) has parity word \(w\) under \(T_D\) for
its first \(s\) steps, and \(T_D^s(n)=D=T_D(D)\). Its parity sequence is
\(w\) followed by ones, and every prefix of it is a coefficient survivor.
Distinct pairs \((s,w)\) give distinct starts, all below
\(3^k+\tfrac k3\,3^k\). With \(s_0=\lfloor k\log_23\rfloor\), at least
\(\binom{s_0}k/s_0\) of them have \(s=s_0\).

*Proof.* Put \(x=-n/D=-(2^s+c_w)/3^k\). Then \(x\equiv X_w\pmod{2^s}\), so
\(x\) has parity word \(w\), and \(T^s(x)=(3^kx+c_w)/2^s=-1\), the fixed
point of \(T\), whose parity sequence is all ones. Apply (7.1). A prefix
of \(w\) is a survivor and further ones only raise the coefficient. If
\(w1^\infty=w'1^\infty\) with \(|w'|>|w|\), then \(w'\) has more ones than
\(w\). So for a given \(k\) the sequence determines \((s,w)\), and the
sequence determines \(n\). The size is Lemma 1 for \(s\ge2\), and
\(n=3\) when \(s=1\). The count is part 3 of Lemma 9 of the continuation
note. \(\square\)

Let \(s^*\) be the least exponent with \(3^k+k\,3^{k-1}\le2^{s^*}\).
Since \(3^{k-1}<3^k/2<2^{s_0}\), \(s^*\le s_0+\log_2(k+3)+1\). All the starts lie below \(2^{s^*}\), at
least \(\binom{s_0}k/s_0\) of them survive for ever, and the exponent
\(\gamma\) is attained for the constants \(3^k\) as well. Here even the
fibre bound of Lemma 2 fails: all the starts with a given \(s\) have the
same image \(3^k\) after \(s\) steps, and the images of the least starts
of their classes are the multiples \(-3^k\lfloor c_w/2^s\rfloor\) of
\(3^k\). On multiples of \(3^k\) the map \(T_{3^k}\) is the map of
\(3x-1\): \(T_{3^k}(3^km)=3^kT_1(m)\). The starts above are points of the
backward tree of the fixed point \(3^k\) of \(T_{3^k}\). The verifier
checks the proposition for every word with
\(k\in\{2, 4, 7, 11, 12, 16, 19\}\).

| \(k\) | \(D=3^k\) | lengths \(s\) | starts \(2^s+c_w\) | \(2^{s^*}\) | share of \(\#G_{s^*}\) | survive 4000 steps | \(\#G_{s^*}\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 2,187 | 7 to 11 | 85 | \(2^{13}\) | 0.232 | 248 | 367 |
| 11 | 177,147 | 11 to 17 | 2,652 | \(2^{20}\) | 0.097 | 17,865 | 27,328 |
| 12 | 531,441 | 12 to 19 | 8,045 | \(2^{22}\) | 0.086 | 61,727 | 93,222 |
| 16 | 43,046,721 | 16 to 25 | 312,455 | \(2^{29}\) | 0.049 |  | 6,385,637 |
| 19 | 1,162,261,467 | 19 to 30 | 5,936,673 | \(2^{33}\) | 0.072 |  | 82,694,966 |

The last two columns count starts below \(2^{s^*}\). For \(k=12\), 61,727
of the 93,222 survivor classes modulo \(2^{22}\) have a least start
whose coefficient stays above one for 4000 further steps under
\(T_{3^{12}}\). That is \(0.66\) of the sieve bound.

### 7.3 Every constant modulo \(2^{t+L}\)

Let \(T_*=t+L\). A start \(a\) has the word \(u\) of length \(T_*\) under
\(T_D\) exactly when \(D\equiv-a/N_u\pmod{2^{T_*}}\), and every \(N_u\) with
\(u\in G_{T_*}\) is odd. So for each \(u\) and each odd \(a<2^t\) there is
exactly one odd constant modulo \(2^{T_*}\), and
\[
 \frac1{2^{T_*-1}}\sum_{D\ \mathrm{odd}\bmod2^{T_*}}M_D(t,L)
 =\frac{\#G_{t+L}}{2^L} .                                      \tag{7.2}
\]
The density prediction is exactly the mean over the constants. The
verifier computes \(M_D(t,L)\) for every odd \(D\) modulo \(2^{t+L}\) in four
cases. The column "independent" is \(\sum_k\#G_{t,k}\,p_k(1-p_k)\) with
\(p_k=|A_{t,k}(L)|/2^L\), the variance of a sum of independent indicators,
one for each survivor word of length \(t\). The constants are listed by
their representatives of least absolute value. Where several constants
attain the largest count, the table shows the one of least absolute
value.

| \(t\) | \(L\) | constants | mean | variance | independent | largest \(M_D\) | at \(D\) | \(3x+1\) | \(3x-1\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 8 | 131,072 | 29.277 | 12.957 | 12.920 | 56 | \(-\)34,677 | 34 | 24 |
| 10 | 12 | 2,097,152 | 22.759 | 12.348 | 12.345 | 54 | \(-\)885 | 25 | 19 |
| 12 | 12 | 8,388,608 | 69.966 | 38.404 | 38.567 | 164 | 729 | 68 | 66 |
| 14 | 10 | 8,388,608 | 279.864 | 130.352 | 130.584 | 544 | 2,187 | 279 | 272 |

The variance agrees with that of independent indicators to within one
percent in each case. The counts for \(3x+1\) and \(3x-1\) lie within
\(1.5\) standard deviations of the mean in all four cases. In the two
larger cases the largest count is at \(729=3^6\) and at \(2187=3^7\),
constants of Proposition 8. It is \(2.3\) and \(1.9\) times the mean.
Several of the other large counts occur at constants that are
two-adically close to plus or minus a power of three; the parity word of
length \(s\) depends only on \(D\) modulo \(2^s\). Examples in the last
case are \(-13085=3^9-2^{15}\) with count 530 and
\(72023=2^{17}-3^{10}\) with count 528. The excess is a bounded factor
here because \(L\) is small.
Propositions 7 and 8 concern exponents and show at large \(L\), as in the
direct counts above.

### 7.4 The mean over the constants below \(2^{L/\gamma}\)

Identity (7.2) averages over constants as large as \(2^{t+L}\). The mean
can be controlled over a much shorter range. It is at most 24 times the
density prediction (Theorem 9), and it is asymptotic to it on a slightly
longer range (Theorem 11).

**Lemma (lattice points in a box).** Let \(\Lambda\subset\mathbf Z^2\) be a
subgroup of index \(\Delta\), let \(R=I\times J\) with half-open intervals
of lengths \(X\) and \(Y\), and let \(\lambda\) be the least value of
\(\max(|n|/X,|D|/Y)\) over nonzero \((n,D)\in\Lambda\). If \(\lambda\ge1\),
then \(R\) contains at most one point of \(\Lambda\). If \(\lambda<1\), then
\(\#(\Lambda\cap R)\le4XY/\Delta+1/\lambda+1\).

*Proof.* The difference \(v\) of two distinct points of \(\Lambda\cap R\)
has \(|v_1|<X\) and \(|v_2|<Y\), which gives the first claim. Let
\(\lambda<1\) be attained at \(b\). Then \(b\) is primitive in
\(\Lambda\), and there is a basis \((b,b')\) of \(\Lambda\). Consecutive
points of a line \(p+\mathbf Zb\) differ by \(\lambda X\) in the first
coordinate or by \(\lambda Y\) in the second, so at most \(1/\lambda+1\)
of them lie in \(R\). The point \(\alpha b+mb'\) lies on the line with
\(m=\pm\det(b,\cdot)/\Delta\), and over \(R\) the form
\(\det(b,\cdot)\) varies by less than \(|b_1|Y+|b_2|X\le2\lambda XY\). So at
most \(2\lambda XY/\Delta+1\) lines meet \(R\), and
\((1/\lambda+1)(2\lambda XY/\Delta+1)\le4XY/\Delta+1/\lambda+1\).
\(\square\)

**Theorem 9.** Let \(t,L\ge1\), \(T_*=t+L\), and let \(0\le e\le t\) be an
integer with
\[
 2^{\gamma e}\,\#G_{T_*}\ge11\cdot2^{L+\gamma t}.                 \tag{7.3}
\]
Put \(A=2^{L+e}\). Then for each sign
\[
 \sum_{\substack{0<D<A\\ D\ \mathrm{odd}}}M_{\pm D}(t,L)\le12\cdot2^e\,\#G_{T_*},
\]
so the mean of \(M_D(t,L)\) over the \(A/2\) odd constants \(0<D<A\), and
over the odd constants \(-A<D<0\), is at most \(24\,\#G_{t+L}/2^L\).

*Proof.* Fix the sign \(\sigma\). By the description of words above, the
sum is \(\sum_{u\in G_{T_*}}r(u)\), where \(r(u)\) is the number of
\((n,D)\) with \(0\le n<2^t\), \(0<D<A\), \(D\) odd and
\(n+xD\equiv0\pmod{2^{T_*}}\), \(x=\sigma N_u\). Let
\(\Lambda_u=\{(n,D):n+xD\equiv0\pmod{2^{T_*}}\}\), of index \(2^{T_*}\),
and let \(\lambda_u\) be as in the lemma with \(X=2^t\), \(Y=A\). Since
\(XY/2^{T_*}=2^e\),
\[
 r(u)\le2^{e+2}+1+[\lambda_u<1]\,\lambda_u^{-1}.
\]
For \(i\ge0\) let \(B_i\) be the set of \(u\) with \(\lambda_u<2^{-i}\). For
\(u\in B_i\) there is a nonzero \((n_0,D_0)\in\Lambda_u\) with
\(|n_0|<2^{t-i}\) and \(|D_0|<A2^{-i}\). Neither coordinate vanishes,
because \(x\) is odd and \(A\le2^{T_*}\). Both are then nonzero and below
\(2^{T_*}\) in absolute value, so they have the same 2-adic valuation
\(j\). Dividing by \(2^j\) and changing the sign of the pair if necessary
gives odd \(n'\), \(D'\) with \(n'+xD'\equiv0\pmod{2^{T_*-j}}\),
\(|n'|<2^{t-i-j}\) and \(0<D'<A2^{-i-j}\). So
\(N_u\equiv-m/E\pmod{2^{T_*-j}}\) with \(m=|n'|\) and \(E=\pm D'\). That
is, the start \(m<2^{t-i-j}\) has under \(T_E\) the prefix of \(u\) of
length \(T_*-j\) as its parity word, and that prefix is a survivor. By
the sieve bound for \(T_E\) there are at most \(\#G_{t-i-j}\) such \(m\)
for each \(E\). There are at most \(2A2^{-i-j}\) values of \(E\), and
\((j,E,m)\) determines \(N_u\) modulo \(2^{T_*-j}\), hence \(u\) up to
\(2^j\) choices. With \(\#G_s\le\tfrac52\,2^{\gamma s}\),
\[
 |B_i|\le\sum_{j\ge0}2^j\cdot2A2^{-i-j}\cdot\tfrac52\,2^{\gamma(t-i-j)}
 \le K\,2^{-(1+\gamma)i},\qquad K=10.4\,A\,2^{\gamma t},
\]
because \(5/(1-2^{-\gamma})<10.4\). By (7.3),
\(K\le\#G_{T_*}2^{(1+\gamma)e}\). Using \(|B_i|\le\#G_{T_*}\) for
\(i\le e\) and the bound above for \(i>e\),
\[
 \sum_u[\lambda_u<1]\,\lambda_u^{-1}\le\sum_{i\ge0}2^{i+1}|B_i|
 \le2^{e+2}\,\#G_{T_*}+2.2\,K\,2^{-\gamma e}\le6.2\cdot2^e\,\#G_{T_*}.
\]
The first inequality holds because \(\lambda_u^{-1}\le2^{i+1}\) for the
largest \(i\) with \(u\in B_i\), and the second because
\(2\cdot2^{-\gamma}/(1-2^{-\gamma})<2.2\). Adding
\((2^{e+2}+1)\,\#G_{T_*}\le5\cdot2^e\,\#G_{T_*}\) gives the claim.
\(\square\)

For \(T_*\ge8\) and \(k=k_{\min}(T_*)\),
\(\#G_{T_*}\ge\#G_{T_*,k}\ge2^{\gamma T_*}/(4T_*^2)\). Indeed
\(\#G_{T_*,k}\ge\binom{T_*}k/T_*\) by part 3 of
Lemma 9 of the continuation note, \(\binom{T_*}k\ge2^{T_*H(k/T_*)}/(T_*+1)\),
\(k/T_*\le1/\beta+1/T_*\), and \(H'\ge-1.64\) on
\([1/\beta,1/\beta+1/8]\). The verifier checks the inequality for
\(8\le T_*\le4136\). So (7.3) holds as soon as
\[
 \gamma e\ge(1-\gamma)L+2\log_2T_*+5.5 .                         \tag{7.4}
\]
The range of constants is then \(A=2^{L/\gamma}\,T_*^{O(1)}\), which is
below \(2^t\) when \(L\le\gamma t-C\log t\).

**Corollary 10.** Under (7.3), for every \(\mu\ge1\) all but a proportion
\(1/\mu\) of the odd constants \(0<D<A\), and of the odd constants
\(-A<D<0\), satisfy \(M_D(t,L)\le24\mu\,\#G_{t+L}/2^L\). In particular,
let \(0<c<\gamma\), \(L=\lfloor ct\rfloor\), let \(e\) be the least integer
with (7.4), and \(A=2^{L+e}\). Then
\(2^{L/\gamma}\le A\le2^{ct/\gamma}t^{O(1)}\), and for all large \(t\),
\(A<2^t\) and all but a proportion \(1/t\) of the odd constants with
\(0<|D|<A\) have
\[
 M_D(t,\lfloor ct\rfloor)\le2^{(\gamma-(1-\gamma)c)t+O(\log t)} .
\]

*Proof.* Markov's inequality. For the second statement,
\(\gamma e\ge(1-\gamma)L\) gives \(L+e\ge L/\gamma\), the least \(e\) is
below \(t-L\) for large \(t\) because \(c/\gamma<1\), and one uses
\(\mu=t\) and \(\#G_{t+L}\le\tfrac52\,2^{\gamma(t+L)}\). \(\square\)

So for each large \(t\) an improvement of the sieve exponent of the kind
that Section 4 derives from the collision hypothesis holds for all but a
proportion \(1/t\) of the constants in a range that lies below \(2^t\).
The exponent \(\gamma-(1-\gamma)c\) tends to \(\gamma^2\approx0.9024\) as
\(c\to\gamma\). The exceptional set depends on \(t\): no single constant,
and no fixed set of constants, is shown to satisfy the bound for all
large \(t\). The theorem is an average. It says nothing about a
particular constant, and Propositions 7 and 8 show that particular
constants no larger than the starts fail. The proof uses the sieve bound to count the survivor
classes that are two-adically close to a fraction of small height, and
that is where the range \(2^{L/\gamma}\) comes from.


The same count with its error term gives an asymptotic formula.

**Lemma (lattice points in a box, with error).** With \(\Lambda\), \(R\) and
\(\lambda\) as in the previous lemma,
\[
 \Bigl|\#(\Lambda\cap R)-\frac{XY}\Delta\Bigr|
 \le\frac2\lambda+\frac{2\lambda XY}\Delta+1 .
\]

*Proof.* Let \(\lambda\) be attained at \(b\) and let \((b,b')\) be a basis
of \(\Lambda\). Every point of the plane is \(\alpha b+mb'\) with real
\(\alpha\), \(m\), and the points of \(\Lambda\) are those with integers
\(\alpha\), \(m\). For real \(m\) let \(\ell(m)\) be the length of the
interval of \(\alpha\) with \(\alpha b+mb'\in R\). The map
\((\alpha,m)\mapsto\alpha b+mb'\) has determinant \(\pm\Delta\), so
\(\int\ell(m)\,dm=XY/\Delta\). Since \(R\) is convex, \(\ell\) is concave on
the interval where it is positive, and \(\ell\le1/\lambda\) because
\(|b_1|=\lambda X\) or \(|b_2|=\lambda Y\). A function \(f\ge0\) that is
nondecreasing up to a point and nonincreasing after it satisfies
\(|\sum_{m\in\mathbf Z}f(m)-\int f|\le2\sup f\). So
\(|\sum_m\ell(m)-XY/\Delta|\le2/\lambda\). For an integer \(m\) whose line
meets \(R\), the number of integers \(\alpha\) with \(\alpha b+mb'\in R\)
differs from \(\ell(m)\) by at most one, and as in the previous proof at
most \(2\lambda XY/\Delta+1\) lines meet \(R\). \(\square\)

**Theorem 11.** Let \(t,L\ge1\), \(T_*=t+L\), let \(0\le e\le t\) be an
integer, \(A=2^{L+e}\) and
\[
 \rho=\frac{10.4\cdot2^{L+\gamma t}}{2^{\gamma e}\,\#G_{T_*}} .
\]
Then for each sign
\[
 \Bigl|\frac2A\sum_{\substack{0<D<A\\ D\ \mathrm{odd}}}M_{\pm D}(t,L)
 -\frac{\#G_{t+L}}{2^L}\Bigr|
 \le87\,\rho^{1/(1+\gamma)}\,\frac{\#G_{t+L}}{2^L}.
\]

*Proof.* Keep the notation of the proof of Theorem 9. The bound
\(|B_i|\le K2^{-(1+\gamma)i}\) with \(K=10.4\,A\,2^{\gamma t}\) did not use
(7.3), and \(\rho=K2^{-(1+\gamma)e}/\#G_{T_*}\). A point \((n,D)\) of
\(\Lambda_u\) has \(D\) even exactly when \(n\) is even, and then
\((n/2,D/2)\) lies in
\(\Lambda_u'=\{(n,D):n+xD\equiv0\pmod{2^{T_*-1}}\}\). Hence
\[
 r(u)=\#(\Lambda_u\cap R)-\#(\Lambda_u'\cap R'),\qquad
 R=[0,2^t)\times[0,A),\quad R'=[0,2^{t-1})\times[0,A/2).
\]
The areas divided by the indices are \(2^e\) and \(2^{e-1}\). Let
\(\lambda_u'\) be the quantity of the lemma for \(\Lambda_u'\) and \(R'\).
Then \(\lambda_u'\ge\lambda_u\), because \((n,D)\in\Lambda_u'\) gives
\((2n,2D)\in\Lambda_u\). By Minkowski's theorem
\(\lambda_u\le2^{-e/2}\) and \(\lambda_u'\le2^{(1-e)/2}\). The lemma, applied
twice, gives
\[
 |r(u)-2^{e-1}|\le\frac4{\lambda_u}+2\cdot2^{e/2}+2^{(e+1)/2}+2 .
\]
Now \(\lambda_u^{-1}\le1\) for \(u\notin B_0\) and
\(\lambda_u^{-1}\le2^{i+1}\) for \(u\in B_i\setminus B_{i+1}\), so by partial
summation
\[
 \sum_u\lambda_u^{-1}\le2\,\#G_{T_*}+\sum_{i\ge0}2^i|B_i| .
\]
Let \(i_1\ge0\) be the least integer with
\(K2^{-(1+\gamma)i_1}\le\#G_{T_*}\). With \(|B_i|\le\#G_{T_*}\) for \(i<i_1\)
and the bound with \(K\) for \(i\ge i_1\), the last sum is at most
\((1+2.08)\,2^{i_1}\,\#G_{T_*}\), so
\(\sum_u\lambda_u^{-1}\le5.08\cdot2^{i_1}\,\#G_{T_*}\). Also
\(2^{i_1}\le\max\bigl(1,\,2(K/\#G_{T_*})^{1/(1+\gamma)}\bigr)
=\max\bigl(1,\,2\rho^{1/(1+\gamma)}2^e\bigr)\). Summing over \(u\) and
dividing by \(2^{e-1}\#G_{T_*}\),
\[
 \Bigl|\frac{\sum_ur(u)}{2^{e-1}\,\#G_{T_*}}-1\Bigr|
 \le40.7\cdot2^{i_1-e}+6.9\cdot2^{-e/2}+4\cdot2^{-e}.
\]
The left side is the relative error of the statement. Finally
\(\#G_{T_*}\le\tfrac52\,2^{\gamma T_*}\) gives \(\rho>4.16\cdot2^{-\gamma e}\),
hence \(\rho^{1/(1+\gamma)}>2\cdot2^{-e/2}\), because
\(4.16^{1/(1+\gamma)}>2\) and \(\gamma/(1+\gamma)<\tfrac12\). So \(2^{-e}\)
and \(2^{-e/2}\) are below \(\tfrac12\rho^{1/(1+\gamma)}\),
\(2^{i_1-e}\le2\rho^{1/(1+\gamma)}\), and the right side is at most
\((81.4+3.45+2)\,\rho^{1/(1+\gamma)}\). \(\square\)

By the lower bound for \(\#G_{T_*}\) above,
\(\rho\le42\,T_*^2\,2^{(1-\gamma)L-\gamma e}\) for \(T_*\ge8\). So the mean
of \(M_D(t,L)\) over the odd constants below \(A\), of either sign, is
asymptotic to the density prediction as soon as
\(\gamma e-(1-\gamma)L-2\log_2T_*\to\infty\). This holds for instance when
\(A\) is the least power of two above \(2^{L/\gamma}T_*^3\), and such \(A\)
is below \(2^t\) when \(L\le\gamma t-C\log t\). On that range the density
prediction is asymptotically the mean over the constants, with a lower
bound as well as an upper bound. The constant 87 makes the statement
empty at the sizes of the record.

**Recorded.** Theorem 9 improves on the sieve bound \(\#G_t\) only when
\(24\,\#G_{t+L}<2^L\,\#G_t\). The least such \(L\) is 47 for \(t=14\), 50 for \(t=20\), 60 for \(t=36\), 73 for \(t=100\) and 88 for \(t=1000\), and at each
of them (7.3) holds with \(e=t\). These sizes are beyond exhaustive
enumeration, so the record does not test the two theorems themselves. At
the four sizes of Section 7.3 the inequality of Theorem 9 is weaker than
the sieve bound. What the verifier checks are the steps of the proofs.
For \((t,L)=\) \((8,6)\) and \((10,8)\), every survivor residue, both signs and every
\(0\le e\le t\), it checks \(\lambda_u\le2^{-e/2}\), the two inequalities
for \(r(u)\), and the bound for \(|B_i|\) for every \(i\), with rational
bounds in place of \(2^{e/2}\) and \(2^{\gamma(t-i)}\). For \(A\le2^{14}\)
it also compares \(\sum_ur(u)\) with the sum of \(M_D(t,L)\) obtained by
iterating \(T_D\) for every start. The record also contains the mean of
\(M_D(t,L)\) over the odd constants \(0<D<2^j\) and \(-2^j<D<0\) for every
\(j\), in the four cases of Section 7.3. As a fraction of the density
prediction the means are:

| \(t\) | \(L\) | map | \(j=1\) | \(j=2\) | \(j=4\) | \(j=6\) | \(j=8\) | \(j=10\) | \(j=12\) | \(j=14\) | \(j=16\) |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 8 | \(3x-D\) | 0.820 | 0.905 | 0.935 | 1.055 | 1.038 | 1.003 | 1.002 | 1.000 | 1.000 |
| 10 | 8 | \(3x+D\) | 1.161 | 1.230 | 1.178 | 1.026 | 0.997 | 0.995 | 1.002 | 1.000 | 1.000 |
| 10 | 12 | \(3x-D\) | 0.835 | 0.901 | 0.961 | 1.115 | 1.075 | 1.020 | 1.003 | 1.000 | 0.999 |
| 10 | 12 | \(3x+D\) | 1.098 | 1.252 | 1.274 | 1.037 | 1.017 | 0.998 | 1.005 | 1.000 | 1.001 |
| 12 | 12 | \(3x-D\) | 0.943 | 0.900 | 0.988 | 1.060 | 1.074 | 1.042 | 1.015 | 1.003 | 1.000 |
| 12 | 12 | \(3x+D\) | 0.972 | 1.008 | 1.058 | 1.054 | 1.031 | 1.007 | 1.002 | 1.001 | 1.001 |
| 14 | 10 | \(3x-D\) | 0.972 | 0.963 | 0.971 | 1.014 | 1.012 | 1.012 | 1.008 | 1.001 | 1.000 |
| 14 | 10 | \(3x+D\) | 0.997 | 0.997 | 0.975 | 0.997 | 1.022 | 1.008 | 0.999 | 1.000 | 1.000 |

For every \(j\ge6\) the mean over the constants below \(2^j\) is within
12 percent of the density prediction, and for every \(j\ge10\) within
5 percent. That is far earlier than the theorems need.

### 7.5 What this says about a proof

The statements of Sections 2 to 4 have analogues for \(T_D\), with
\(-Dc_w\) in place of \(c_w\). Apart from Proposition 12 below these
analogues are not checked by the verifier. For \(0<D<2^{t+1}\) prime to 3
the fibre bound of Lemma 2 is unchanged, and Proposition 3 keeps its form
with \(-Dq\) in place of \(q\). The images lie in
\((-D\tfrac k3\,3^k/2^t,\,3^k)\), so the second part of Lemma 2 and the
hypothesis of Proposition 4 change by factors of order \(k\). None of this
excludes the collisions of Section 7.1. So (4.2) does not follow from the
affine branch structure, nor from the fibre bound, Proposition 3 and the
equal-image conclusion of Proposition 4. What does not carry over is the
last part of Proposition 4: equal images force \(|N_w-N_{w'}|<m_1/3\) for
\(T\), and only \(D\,m_1/3\) for \(T_D\).

The collision counts of different constants can be compared directly. For
odd \(D\) and \(w\in G_{t,k}\) let \(n_w^D\) be the least nonnegative start
with the word \(w\) under \(T_D\), let \(v_w^D=T_D^t(n_w^D)\), and let
\(C^D_{t,k}(L)\) be the number of ordered pairs in \(G_{t,k}\) whose images
\(v^D\) agree modulo \(2^L\). So \(C^{-1}_{t,k}=C_{t,k}\).

**Proposition 12 (bounded constants).** Let \(D\) be odd, \(t\ge2\) and
\(w\in G_{t,k}\).

1. \(n_w^{-D}=2^t-n_w^D\) and \(v_w^{-D}=3^k-v_w^D\). Hence
   \(C^{-D}_{t,k}(L)=C^D_{t,k}(L)\). In particular the collision counts
   of \(3x+1\) and \(3x-1\) are equal.
2. For \(D\ge1\), \(n_w^D=2^tm_w-DN_w\) and \(v_w^D=3^km_w-Dv_w\) with
   \(m_w=\lceil DN_w/2^t\rceil\in[1,D]\).
3. \(C_{t,k}(L)/|D|\le C^D_{t,k}(L)\le|D|\,C_{t,k}(L)\) for all \(k\)
   and \(L\).

*Proof.* The class of \(w\) under \(T_D\) is \(n\equiv-DN_w\pmod{2^t}\),
and \(N_w\) is odd. So \(n_w^D\ne0\), and the classes for \(D\) and \(-D\)
are negatives of each other. With \(2^tT_D^t(n)=3^kn-Dc_w\) this gives
part 1. For part 2, \(0<DN_w/2^t<D\), the integer \(2^tm_w-DN_w\) is odd
and lies in \((0,2^t)\), and
\(3^k(2^tm_w-DN_w)-Dc_w=2^t(3^km_w-Dv_w)\) by Lemma 1. For part 3 let
\(D\ge1\). For \(1\le m\le D\) let \(f_m(u)\) be the number of
\(w\in G_{t,k}\) with \(m_w=m\) and \(v_w\equiv u\pmod{2^L}\), and
\(S_m=\sum_uf_m(u)^2\). By part 2, two words with shifts \(m\) and \(m'\)
collide under \(T_D\) exactly when
\(v_w-v_{w'}\equiv3^k(m-m')/D\pmod{2^L}\). By Cauchy–Schwarz there are
at most \((S_mS_{m'})^{1/2}\) such pairs. Hence
\(C^D\le(\sum_mS_m^{1/2})^2\le D\sum_mS_m\le D\,C\), because
\(\sum_mS_m\le\sum_u(\sum_mf_m(u))^2=C\). Two words collide under \(T\)
exactly when \(v_w^D-v_{w'}^D\equiv3^k(m-m')\pmod{2^L}\), so the same
argument with the residues of \(v^D\) gives \(C\le D\,C^D\). For
\(D\le-1\) use part 1. \(\square\)

So (4.2) for \(T\) with the constant \(P\) implies its analogue for \(T_D\)
with the constant \(|D|P\), and conversely. The hypothesis is one
statement about all bounded constants at once. It cannot separate
\(3x+1\) from \(3x-1\) or from \(3x+5\). A constant for which the analogue
fails by a factor \(F\) has \(|D|\ge F/P\). Applied to the constants
\(3^k-2^t\) of either sign, this turns the hypothesis into a Diophantine
statement.

**Proposition 13 (the constants \(2^t-3^k\)).** Let \(t\ge3\),
\(2^{t-1}<3^k<2^t\), \(D'=2^t-3^k\) and \(w'\in G_{t-1,k}\). Then \(c_{w'}\) is a positive
periodic point of \(T_{-D'}\), the map \(n\mapsto n/2,\ (3n+D')/2\), and
its parity word is \(w'0\) repeated. The least start of the class of
\(w'\) under \(T_{-D'}\) is \(c_{w'}-2^{t-1}j\) with
\(j=\lfloor c_{w'}/2^{t-1}\rfloor<k\), and its image after \(t-1\) steps
is \(2c_{w'}-3^kj\).

*Proof.* Let \(w=w'0\), a word of length \(t\) with \(k\) ones and
\(c_w=c_{w'}\). As in the proof of Proposition 7, \(x=c_w/(2^t-3^k)\) has
the parity word \(w\) repeated under \(T\), and its orbit consists of the
points \(c_{w_r}/(2^t-3^k)\) for the rotations \(w_r\) of \(w\). Here
\(x>0\). By (7.1) with \(D=-D'\), the orbit of \(D'x=c_{w'}\) under
\(T_{-D'}\) is \(D'\) times that orbit. So \(c_{w'}\) has the word \(w'\)
for \(t-1\) steps, the next step is even and returns to \(c_{w'}\), and
\(T_{-D'}^{t-1}(c_{w'})=2c_{w'}\). Starts in one class modulo
\(2^{t-1}\) have images that differ by multiples of \(3^k\), which gives
the image of the least start. Finally
\(c_{w'}<\tfrac k3\,3^k<\tfrac{2k}3\,2^{t-1}\). \(\square\)

These periodic points are not survivors: the coefficient falls by the
factor \(3^k/2^t<1\) in each period. Their collisions are those of
Section 7.1.

**Corollary 14.** Let \(t\ge9\) and \(k\ge1\) with \(|3^k-2^t|<2^{t-1}\).
Put \(t_0=t\) if \(3^k>2^t\) and \(t_0=t-1\) otherwise, so that
\(k=k_{\min}(t_0)\). Let \(n=\#G_{t_0,k}\) and
\(L=\lfloor\log_2n\rfloor\). If (4.2) holds for \(T\) in this one class
at this one modulus, that is
\(C_{t_0,k}(L)\le P\,(n^2/2^L+n)\), then
\[
 |3^k-2^t|\ \ge\ \frac{2^{\gamma(1-\gamma)t}}{6\,t^{1.11}\,P},
 \qquad\gamma(1-\gamma)>0.0475 .
\]

*Proof.* If \(3^k>2^t\) then \(3^{k-1}<2^{t-1}\), and otherwise
\(2^{t-1}<3^k\) and \(3^{k-1}<2^{t-1}\); so \(k=k_{\min}(t_0)\). Let
\(D=3^k-2^t\). In both cases the least starts of the class \(G_{t_0,k}\)
under \(T_D\) have the images \(\epsilon c_w-3^kj_w\) with
\(\epsilon\in\{1,2\}\) and integers \(0\le j_w<k\), by Section 7.1 and
Proposition 13. Words of the class with the same first \(L\) letters have
\(c_w\equiv c_{w'}\pmod{2^L}\), because only the ones at positions below
\(L\) contribute modulo \(2^L\); here \(L\le t_0\). So two words with the
same \(j_w\) and the same first \(L\) letters have images that agree
modulo \(2^L\). There are at most \(k\) values of \(j_w\) and at most
\(\#G_L\le\tfrac52\,2^{\gamma L}\) prefixes, so by Cauchy–Schwarz
\[
 C^D_{t_0,k}(L)\ \ge\ \frac{n^2}{k\,\#G_L}\ \ge\ \frac{2n^2}{5k\,2^{\gamma L}} .
\]
By Proposition 12 and the hypothesis,
\(C^D_{t_0,k}(L)\le|D|\,P\,(n^2/2^L+n)\). Since \(2^L\le n<2^{L+1}\),
this gives \(|D|\,P\ge(n/2)^{1-\gamma}/(5k)\). Finally
\(n\ge2^{\gamma t_0}/(4t_0^2)\ge2^{\gamma t}/(8t^2)\) by the bound for the
lowest class in Section 7.4, which needs \(t_0\ge8\); \(k\le t\); and
\(5\cdot16^{1-\gamma}\,t^{1+2(1-\gamma)}\le6\,t^{1.11}\). \(\square\)

The collision hypothesis of Section 4 is stated at the modulus
\(2^{L'}\) with \(L'=\lfloor\gamma t_0\rfloor\), not at \(2^L\). It implies
the hypothesis of the corollary with a larger constant. Indeed
\(n\le\binom{t_0}k\le2^{\gamma t_0}\) gives \(L\le L'\). A class of
residues modulo \(2^L\) splits into \(2^{L'-L}\) classes modulo
\(2^{L'}\), so \(C_{t_0,k}(L)\le2^{L'-L}\,C_{t_0,k}(L')\) by
Cauchy–Schwarz, and \(2^{L'-L}<2^{\gamma t_0+1}/n\le8t_0^2\). So (4.2) at
\((t_0,L')\) with the constant \(P\) gives the hypothesis of
Corollary 14 with \(8t^2P\), and hence
\[
 |3^k-2^t|\ \ge\ \frac{2^{\gamma(1-\gamma)t}}{48\,t^{3.11}\,P} .
\]

So the collision hypothesis with \(P=t^{O(1)}\), in the lowest class
alone, implies that no power of three is closer to \(2^t\) than
\(2^{0.0475t}/t^{O(1)}\). That inequality is true, and more is known. Since
\(|3^k-2^t|\ge2^k\,\|(3/2)^k\|\), lower bounds for the distance
\(\|(3/2)^k\|\) to the nearest integer apply. The proofs known to the
author of this note use Diophantine approximation: linear forms in
logarithms, Padé approximation (Rhin's measure, and the bounds for
\(\|(3/2)^k\|\) of Beukers, Dubickas, Habsieger and Zudilin), or the
ineffective theorem of Ridout. The third referee pass confirmed one item
from its source, the abstract of Zudilin's paper of 2007:
\(\|(3/2)^k\|>0.5803^k\) for all large \(k\), which gives
\(|3^k-2^t|>1.16^k\). The other attributions are recalled and not
checked. No elementary proof of an exponential lower bound is known to
the author or was found by the referee. A proof of the hypothesis for
\(3x+1\) would therefore yield a lower bound for \(|3^k-2^t|\) that is
exponential in \(t\), by an argument of a different kind. This is an
implication. It is not evidence against the hypothesis. It makes one
part of the heuristic of Section 6 precise. By Proposition 12 the
constants \(3^k-2^t\) can differ from the constant \(1\) here only through
their size. By Lemma 1 the
image under \(T\) is the rescaled start up to fewer than \(k/3\) units of
the factor \(3^k/2^t\), and under \(T_D\) that margin is \(|D|\) times
larger. The sign of \(D\) does not matter for the collisions, by part 1
of Proposition 12. It matters for the survivors. For \(D=3^k-2^t>0\) the
map \(T_{-D}\), which is \(n\mapsto n/2,\ (3n+D)/2\), has the collision
counts of Section 7.1, but each of its positive periodic orbits has
\(3^{k'}<2^{t'}\) over a period and contains no survivor of all lengths.
Cycles with these denominators are classical
(Lagarias, *The set of rational cycles for the 3x+1 problem*, 1990;
recalled, not re-read).

The verifier checks parts 1 and 2 by direct iteration, and part 3 for
every class and every \(1\le L\le t+8\), for every survivor word of the
lengths 12 and 16 and fifteen constants \(D\) for each length, up to 111,611,
among them \(3^{k_{\min}(t)}-2^t\). The largest ratio \(C^D/C\) that occurs is
\(46.20\), at \(D=2,187\). It checks Proposition 13 for every word
for the pairs \((t,k)=\) \((8,5)\), \((13,8)\), \((16,10)\), \((21,13)\) and \((27,17)\). In both families it checks the
inequality \(k\,\#G_L\,C^D_{t_0,k}(L)\ge n^2\) of the last proof at
\(L=\lfloor\log_2n\rfloor\). Among the listed pairs the collision count
of the class at that \(L\) is up to \(22.0\) times the random value for
the constants \(3^k-2^t\) (at \((t,k)=(30,19)\)) and up to \(21.0\)
times for the constants \(2^t-3^k\) (at \((27,17)\)). The listed pairs
with \(|3^k-2^t|<2^{t-1}\), the instances of Corollary 14, are
\((8,5)\), \((9,6)\), \((11,7)\), \((13,8)\), \((14,9)\), \((16,10)\), \((17,11)\), \((19,12)\), \((21,13)\), \((22,14)\), \((25,16)\), \((27,17)\), \((28,18)\) and \((30,19)\).

Taken together: the density prediction is the exact mean over all
constants modulo \(2^{t+L}\), it is asymptotically the mean over the
constants below \(2^{L/\gamma}\) times a power of \(t\), it fails for
explicit constants no larger than the starts, and for the constant of the
conjecture it is observed and not proved. The collision hypothesis itself
is the same statement for every bounded constant, and it implies an
exponential lower bound for \(|3^k-2^t|\).

## 8. Review of the continuation note

The memory of the previous session records that no referee result existed
for [SURVIVOR-BINARY-CONTINUATION.md](SURVIVOR-BINARY-CONTINUATION.md). In
this session its Sections 2 to 9 were re-derived line by line by the
authoring model, which is not an independent human review. Rechecked:
Lemmas 1 to 5, including the reciprocity identity and the forced-word
identity; Proposition 6 and the angle estimate; Proposition 8; Lemma 9,
including the rotation argument for \(\#G_{s,k}\ge\binom sk/s\) and the
ratio bound; every step of Theorem 10, including the count of suffix sets,
the tail estimate \(40T^3(3/5)^{J+1}\le1\), the multiplicity \(2(J+1)\) and
the distinctness of \(h3^{-k'}\) modulo \(2^{\ell+L}\); and Corollary 11,
including the Fourier tail \(\sum_{h>H,\ h\ \mathrm{odd}}h^{-3}\le1/(2H^2)\)
and the constants \(12\), \(2\) and \(T^{-2}\). No error was found.
Proposition 7 was not re-derived; it is covered by the finite check of that
note. One remark: the proof of Theorem 10 also works on any window of
lengths \([t_0,t_0+W)\) with \(\ell=\lceil\log_2W\rceil+2\) and \(J\) of
order \(\log t_0\), so the mean square over a window is small as soon as
\(W\) exceeds a power of \(\log t_0\). That variant is not written out.

## 9. Limits, stated plainly

- The collision hypothesis is observed, not proved. The evidence stops at
  length 36 and says nothing about larger lengths. Its analogue is false
  for the constants of Propositions 7 and 8.
- Theorems 9 and 11 and Corollary 10 are averages over the additive
  constant. They say nothing about any particular constant, and so
  nothing about \(3x+1\). Theorem 9 improves on the sieve bound only when
  \(24\,\#G_{t+L}<2^L\,\#G_t\), which needs \(L\ge47\) at \(t=14\) and
  \(L\ge88\) at \(t=1000\). Nothing can be enumerated at those sizes.
- Corollary 14 is an implication from the unproved hypothesis. It proves
  nothing about \(3^k-2^t\), and the bound it would give is far weaker
  than what is known.
- Even the full hypothesis would only lower an exponent, from about
  \(0.9500\) to about \(0.9262\), for the number of starts below \(X\) whose
  coefficient stays above one. It would not show that this number is zero.
- For \(t+L\le19456\) coefficient survival is the same as no descent. For
  larger \(t+L\) the two differ by at most the quantity \(K_{t+L}\) of the
  [coefficient-stopping note](COEFFICIENT-STOPPING.md), by its written
  comparison (11) to (14), not by its finite theorem.
- Even the density prediction for every \(L\) would not prove Collatz. It
  predicts fewer than one survivor below \(2^t\) only for \(L\) beyond
  about \(19t\), and a prediction of an average is not an exclusion.
- Nothing here separates \(3x+1\) from \(3x-1\). The definitions and
  proofs of Sections 2 to 4 carry over with sign changes.
- The results concern counts of starts. No individual trajectory is
  controlled, and no cycle or divergent trajectory is excluded.

## 10. Reproduction

```sh
cargo run --release --locked --bin verify-survivor-collision-criterion
```

The run takes about one minute on sixteen cores and needs about six
gigabytes of memory. It writes
`results/survivor-collision-criterion/finite-checks.json` and
`verification.json`. The output contains integers and strings only and is
deterministic apart from the timestamp. `--quick PATH` is a smoke test on
a reduced grid and never writes the record; `--checks-only PATH` runs the
full grid without the manifest. There is no Python in this milestone.
