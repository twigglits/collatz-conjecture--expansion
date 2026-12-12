# An all-period exclusion for the independent cycle masks

**Written result, 12 December 2026.** Let a nontrivial primitive positive
integer Collatz cycle have \(k\) odd states, total halving count \(N\),
odd minimum \(m\) and odd maximum \(M\). Write
\[
 2^{h_i}x_{i+1}=3x_i+1,\qquad H_i=\sum_{s<i}h_s,\qquad
 S=\max_{0\le i<k}(iN/k-H_i)-\min_{0\le i<k}(iN/k-H_i).
\]
Then
\[
 \boxed{S>177/125=1.416,\qquad 250M>667m.}                 \tag{1}
\]
In particular no such cycle has a word obtained by **any** set of
independent \(21\to12\) edits of its mechanical halving word. This includes
the unbounded periods left over in [the explicit logarithm note](EXPLICIT-LOG-GAP.md).
The argument leaves cycles of larger span and nonperiodic orbits open.

The signed differences, the order argument and the information comparison
come from [Baton Relay, *Collatz cycles of small discrepancy span*,
§§2.1–2.4](https://rstation.ai/problems/collatz/papers/259).
That manuscript claims the stronger bound \(S>1.435618\) using a companion
logarithm estimate and further certificates. Here is a derivation with
this repository's exponent \(21/5\), its existing finite cover, and
single-column entropy estimates. The proof below is independent of the
numerical claims and software in that manuscript.

## 1. Integer ranks and a geometric progression

Write \(\gamma=\log_2 3\), \(t=\log_2 k\),
\(\lambda=N\ln2-k\ln3\). Multiplication around the cycle gives
\[
 0<\lambda=\sum_i\ln(1+1/(3x_i))<k/(3m),\qquad
 \gamma<N/k<2.
\]
Use the small-period input described in
[Mask Resonance §5](MASK-RESONANCE.md#5-closing-the-smaller-range-with-an-external-published-result).
It gives \(m>2^{40}\), \(N\ge17{,}087{,}915\), hence \(t>23\).
The conclusions for \(N\ge 2^{21}\) up to the first assertion of (1)
only require \(t>20\) and \(m>1\).

For now assume \(S\le 1+\beta\), where \(0\le\beta<1\). Subtract the
minimum of the integers \(iN-kH_i\) and write the results as
\(j_i+k a_i\), \(0\le j_i<k\). Thus \(a_i\in\{0,1\}\), with \(a_i=0\)
unless \(j_i\le\beta k\). Set
\[
 Y_i=2^{1-a_i}x_i,\quad b(j)=\lfloor(j+N)/k\rfloor,\quad
 j_{i+1}=(j_i+N)\bmod k .
\]
Then \(b(j_i)=h_i+a_{i+1}-a_i\) and
\[
 2^{b(j_i)}Y_{i+1}=3Y_i+2-a_i.                             \tag{2}
\]
The \(Y_i\) are distinct because their odd parts are distinct. Within
each rank the map strictly preserves order, since \(3Y+2-a\) does and
the divisor is fixed. After \(k/\gcd(k,N)\) steps it permutes each
rank in increasing order, hence fixes every point. Primitivity gives
\(\gcd(k,N)=1\). Use rank as argument from now on, writing \(Y(j),a(j)\).

Put \(f(j)=2^{j/k}\), \(Z(j)=Y(j)/f(j)\), \(X=\max Z(j)\) and
\(u=3\cdot2^{-N/k}\). In orbit order
\[
 Z(j_{i+1})=uZ(j_i)+u(2-a_i)/(3f(j_i)).
\]
By applying the recurrence at a maximum and minimum, every
\((1-u)Z(j)\) lies in \([u/6,2u/3]\). Consecutive \(Z\)'s differ by
at most \(1/2\). A shortest arc to the maximum takes at most \(k/2\)
edges in either direction. Thus
\[
 |Y(j)-X f(j)|\le k/2,\quad Y(j)<2X,\quad
 k/2\le X\le\frac{2}{3(e^{\lambda/k}-1)}\le\frac{2k}{3\lambda}.
                                                               \tag{3}
\]
The lower bound uses the \(k\) distinct positive integers \(Y(j)\).

## 2. What the last \(L\) steps determine

Partition ranks by all the clocks and eligibility indicators
\[
 b((j-sN)\bmod k),\quad [(j-sN)\bmod k\le\beta k],\qquad 1\le s\le L.
\]
This can be done with at most \(2L+1\) consecutive intervals. The first
set of breaks is at \(sN\bmod k\), \(0\le s\le L\), because the clock
changes at rank \(2k-N\). The second adds at most \(L\) translates
of \(\lfloor\beta k\rfloor+1\). Rank zero is already a break.

In one interval, the \(L\) past bits \(a\) determine \(Y(j)\) modulo
\(3^L\) by (2), as every power of two is invertible there. More generally,
for an integer linear combination of endpoints in that interval, the
same linear combination of bits at each past time suffices. Indeed, the
clocks at a given time are common, so the combined recurrence has forcing
twice the sum of the coefficients minus the combined bit. Its initial
value disappears modulo \(3^L\) after \(L\) steps.

All entropies below are in bits. For a uniform rank the expected number
of eligible times is at most \(L(\beta+1/k)\), since every backward
rotation permutes the ranks. If \(3^L\ge2X\), the interval label and the
eligible bits determine the rank, giving
\[
 t\le\log_2(2L+1)+L(\beta+1/k).                            \tag{4}
\]

## 3. Reusing the finite cover for the wider span hypothesis

Take \(\beta=52/125\), so \(1+\beta=177/125\). We use
\(\eta=21/80\), with \(\beta/\gamma<\eta\) by \(2^{832}<3^{525}\).
For \(2^{21}\le N\le10^{4000}\) the
[extended cover](EXPLICIT-LOG-GAP.md#8-excluding-the-no-halving-11-mask-family)
supplies a window \(d\) with
\[
 (d+4)2^{\lfloor\eta(d+1)\rfloor+3}<N,\qquad
 \frac{\ln2}{\ln3}-\frac{k}{N}>\frac4{2^d}.
\]
The second inequality follows from the row's Farey bracket, independently
of any cycle catalog. Consequently \(\lambda>4N\ln3/2^d\), so
\(2X<2^d/3\) by (3). Take \(L=\lfloor d/\gamma\rfloor\), for which
\(3^L>2X\). The first inequality gives \(d<4(t+1)\) since \(N<2k\).
In particular \(L/k<1/4\) for \(t>20\). Now (4) gives
\[
 \begin{aligned}
 \log_2 N
 &<1+\log_2(2d+1)+\eta d+1/4\\
 &<\log_2(d+4)+2+\eta(d+1)\\
 &\le\log_2(d+4)+3+\lfloor\eta(d+1)\rfloor ,
 \end{aligned}
\]
a contradiction. This step extends the use of the old arithmetic
certificate beyond the original independent edits.

## 4. The unbounded range

Now \(N>10^{4000}\) and \(t>13000\).
Since \(3^7>2^{11}\), we have \(11k<7N\). The
[explicit logarithm theorem](EXPLICIT-LOG-GAP.md) gives
\(\lambda>N^{-21/5}\). Set \(p=\log_2 X/t\) and
\(L=\lceil\log_3(64X)\rceil\). By (3),
\[
 X<16k^{26/5},\qquad p<5.2+4/t,\qquad
 L<4t,\qquad L(\beta+1/k)<\eta p t+3.                       \tag{5}
\]
Here \(L\le(pt+6)/\gamma+1\). Equations (4) and (5) force
\(p>3.6\), since \(\log_2(9t)+3<0.055t\) for \(t\ge13000\).

We combine three ranks for \(p\le4.4\) and four for \(p>4.4\).
Write \(r=3\) or \(4\) respectively. The point is to encode successive
ranks at scales \(X,X/k,X/k^2,X/k^3\) using small signed sums of
integer endpoints. The bits that determine the sum in (2) are shared.

### 4.1 The random variables

Choose an interval \(C\) of §2 with probability \(w/k\), where \(w=|C|\).
Set \(D=1024\). If \(w<2^{24}\), set the encoded integer \(V=0\).
Otherwise draw \(J_0,\ldots,J_{r-1}\) independently and uniformly from
the first \(w-3D\) ranks of \(C\). Write \(T\) for translation of the
argument by one. Use the following polynomials, omitting \(P_3\) for
\(r=3\):
\[
 \begin{aligned}
 P_0(T)&=1,\\
 P_1(T)&=T^a-T^b,\\
 P_2(T)&=(T^a-T^b)(T^c-T^d),\\
 P_3(T)&=(T^a-T^b)(T^b-T^c)(T^c-T^a).
 \end{aligned}
\]
Each pair in the first and second differences and the triple in the
third are fresh independent draws, ordered without replacement within
each pair or triple, from \(0,\ldots,D-1\). Denote all shifts by \(R\).
They are independent of the ranks. Define
\[
 V=\sum_{i=0}^{r-1}(P_i(T)Y)(J_i).
\]
All translated ranks lie in \(C\). The sums of absolute coefficients are
at most \(1,2,4,6\) respectively, the last by cancellation of the two
middle monomials. Hence \(|V|<26X\), so its residue modulo \(3^L\)
determines \(V\).

### 4.2 Recovering ranks from \(V\)

Fix a large cell and the shifts. For \(A_i=P_i(2^{1/k})\), the mean
value theorem and distinctness within the draws give
\[
 (2k)^{-i}\le |A_i|\le(D/k)^i,\qquad
 \left|V-X\sum_{i<r} A_i f(J_i)\right|\le 13k/2.          \tag{6}
\]
Indeed the derivative of \(f\) over \([0,D]\) is between \(1/(2k)\)
and \(1/k\). The error uses (3) separately at every translated rank.

Compare two tuples with the same \(V\) and the same coordinates before
\(i\). Since \(1\le f<2\), for \(i<r-1\),
\[
 \frac{X|J_i-J'_i|}{(2k)^{i+1}}
 \le 2X(D/k)^{i+1}+13k .
\]
Here the later coefficients sum in absolute value to at most
\(2(D/k)^{i+1}\). We have \(p\ge r\), so \(k^{i+2}\le X\).
The number of possibilities for \(J_i\) is at most
\(1+2(2D)^{i+1}+13\cdot2^{i+1}\le4(2D)^{i+1}\).
At \(i=r-1\) the tail is absent, leaving at most
\(1+13\cdot2^r k^{r+1}/X\le256\max(1,k^{r+1}/X)\) choices.
Multiplying these successive list sizes costs at most
\(80+\max(0,r+1-p)t\) bits, since \(13+24+35+8=80\).

Under the cell law, \(\mathbb E\log_2 w=t-H(C)\ge t-\log_2(2L+1)\).
Discarding small cells costs at most \(24(2L+1)2^{24}/k<1/2\) bits
per rank. Replacing \(w\) by \(w-3D\) in large cells costs less than
another half bit. Subtracting the list bound from the input entropy
therefore gives
\[
 H(V\mid C,R)\ge\min(r,p-1)t-4\log_2(9t)-84.             \tag{7}
\]

### 4.3 Pricing the same integer by the combined bits

Fix a large cell and one eligible past time \(s\). Put
\(d_s(j)=a((j-sN)\bmod k)\). The mark sent at
that time is \(W=\sum_{i<r}(P_i(T)d_s)(J_i)\). Its higher differences
have mean zero under the shifts by exchanging the first two labels
in the corresponding draw. They are independent between levels.
For \(v=2d_s-1\) on \(C\), extended by zero on the rest of the integers,
the first level contributes \(1/4\) to \(\mathbb E(W-1/2)^2\). For
each higher level Parseval on the integers bounds its contribution by
\[
 \frac{w}{4(w-3D)}\sup_{|z|=1}\mathbb E|P_i(z)|^2.
\]
Indeed the sum of squares over possible starting ranks is at most
the sum over all integers, and \(\sum v^2=w\).

The three suprema are at most
\[
 v_1=\frac{2D}{D-1},\qquad v_2=v_1^2,\qquad
 v_3=\frac{6D^2}{(D-1)(D-2)} .
\]
For two independent draws with replacement the mean squared difference
is \(2-2|\mathbb E z^a|^2\le2\), and a tie contributes zero. For three
draws with replacement the product is, up to sign, the determinant
with rows \((1,z^a,z^{2a})\) and likewise for \(b,c\). Expanding both
determinants shows the mean square is \(3!\) times the determinant
of the one-row Gram matrix \(\mathbb E[\overline{u}^{\,T}u]\),
\(u=(1,z^a,z^{2a})\). This is at most \(6\) by the unit diagonal and
Hadamard's inequality. Conditioning on distinct draws gives \(v_3\).

Consequently the variance is at most \(1.76\) for \(r=3\) and \(3.26\)
for \(r=4\), by substituting \(w\ge2^{24}\) into
\((1+\tfrac{w}{w-3D}\sum_{1\le i<r} v_i)/4\).
An integer variable of variance \(\sigma^2\) has entropy at most
\(\tfrac12\log_2(2\pi e(\sigma^2+1/12))\), by adding independent
uniform noise on a unit interval and using the Gaussian entropy bound.
Thus a mark costs at most \(h_3=2.5\) or \(h_4=2.92\) bits.
These are bounds **averaged over the shifts**. Keeping the shifts as
side information can only reduce the conditional entropy.

By §2, given the interval and shifts, the eligible marks together
determine \(V\). Subadditivity and (5) give
\[
 H(V\mid C,R)\le h_r L(\beta+1/k)<h_r(\eta pt+3).          \tag{8}
\]

### 4.4 Contradiction

For \(3.6\le p\le4.4\),
\(\min(3,p-1)-2.5\eta p\ge0.1125\). For \(4.4\le p\le5.2+4/t\),
\(\min(4,p-1)-2.92\eta p\ge0.0142-4/t\).
Both follow by checking the endpoints of a concave piecewise linear
function. Equations (7) and (8) would imply
\[
 0.0142t < 4\log_2(9t)+97 .
\]
At \(t=13000\) the left side is \(184.6\) and the right side is
less than \(165\). The difference increases thereafter. This proves
the span assertion of (1).

## 5. Consequences for the words and the actual odd values

For an independent mask, the unedited cumulative counts can be written
as \(\lfloor i N/k\rfloor\) after choosing the mechanical cut. An edit
subtracts one only at a selected midpoint. If the cut itself is edited,
an additive constant restores \(H_0=0\) without changing the range.
A midpoint is eligible only if the next base exponent is one, which
requires \(\{iN/k\}<2-N/k\). Thus the range of the discrepancies is
at most \(1+(2-N/k)<1.416\). This excludes the entire family.

For the second assertion of (1), suppose \(M/m\le667/250\).
Odd spacing gives \(k\le m\), hence \(\lambda<1/3\). Over any forward
arc the logarithm of the actual growth differs from the discrepancy
increment times \(\ln2\) by the arc's positive correction minus the
arc length times \(\lambda/k\). The correction and the linear term each
lie in \([0,\lambda]\). It follows that
\[
 2^S\le (M/m)e^\lambda.                                   \tag{9}
\]
Apply the rank argument twice with successively better bounds.

* First \(S<1.916\), since \(\log_2(667/250)<1.416\) and
  \(\ln2>2/3\). If \(\lambda\ge1/16\), then \(2X<32k\) by (3).
  Take \(L=\lceil\log_3(32k)\rceil\le0.82t\).
  For \(t\ge23\), \(\log_2(2L+1)<0.24t\), so (4) with
  \(\beta=0.916\) gives \(t<(0.24+0.92\cdot0.82)t<t\).
* Thus \(\lambda<1/16\), and (9) gives \(S<1.51\).
  If \(\lambda\ge1/8192\), then \(2X<2^{14}k\). Now
  \(L=\lceil\log_3(2^{14}k)\rceil\le1.1t\) and
  \(\log_2(2L+1)<0.26t\). With \(\beta=0.51\), (4) gives
  \(t<(0.26+0.52\cdot1.1)t<t\).

The two logarithm comparisons hold at \(t=23\) and the linear bounds
increase faster thereafter. Finally \(e^\lambda<8192/8191\), and
\((667\cdot8192)^{125}<2^{177}(250\cdot8191)^{125}\). This contradicts
the span result by (9).

## Evidence and dependencies

The rank, entropy, logarithm and cycle arguments above are written.
[MaskStencilBounds.lean](../lean/MaskStencilBounds.lean) checks the
integer residue transfer for combined columns and the numerical
comparisons described there. Run it with Lean 4.33.1 from the project root.
The earlier [finite Farey cover](../lean/MaskResonanceExtended.lean)
uses native evaluation. The underlying real logarithm enclosure and
the large-period estimate retain the written and external inputs of
[Explicit Log Gap](EXPLICIT-LOG-GAP.md). The published small-period
input includes a convergence computation. The result has no implication
for excluding all wider cycles or all divergent orbits.
