# A three-block bound for long stopping times

**Written argument, 2026-12-12.** This uses the \(p\)-adic subspace
theorem. The implied constant and the threshold are ineffective. Core Lean
checks arithmetic and a polynomial form of the two-point inequality.
A Rust program tests the block construction and the bound on the weighted
sums over finite ranges. Neither program checks the asymptotic proof.
No independent review or priority claim is made. The Collatz conjecture
remains open.

Use the shortcut map \(T\) with odd branch \((3x+1)/2\). Write
\(J_i(x)\) for the number of odd inputs before time \(i\), starting at
time zero. Put
\[
 \beta=\log_2 3,\qquad \alpha=1/\beta,\qquad
 \gamma=H_2(\alpha)=0.9499555\ldots.
\]

**Theorem.** Let \(I\) be any interval of \(X\) consecutive positive
integers, \(X\ge2\). Set \(L=\lceil(\log_2 X)/2\rceil\). Then
\[
 \#\{x\in I:T^i x\ge x\ \text{for all }1\le i\le 3L\}
                    \ll X^{15/16}.                            \tag{1}
\]
The implied constant is absolute. The same conclusion holds with the test
\(3^{J_i(x)}\ge 2^i\) on every prefix. Thus (1) bounds in particular the
number that **never** drop below their start. The statement about never
dropping is the same for the ordinary Collatz map since the intermediate
value \(3x+1\) increases an odd input.

In the notation of [the continuation note](SURVIVOR-BINARY-CONTINUATION.md),
\[
             M(2L,L)\ll 2^{15L/8}.
\]
The bound with the exponent \(\gamma\) from the single residue window
would have \(2\gamma L\) in the exponent. No collision hypothesis from
[the second-moment criterion](SURVIVOR-COLLISION-CRITERION.md) is needed.
For related work, [Hiroyuki Nashida's preprint and formalization,
revision 7](https://github.com/harappa/collatz-terras-bound-improvement/blob/master/README.md)
report a strict improvement via a bilinear estimate and a height bound
using Bugeaud. The proof below uses a different bilinear inequality,
with carries read from low to high, and an ineffective separation bound.
It does not use the result of that preprint.

## 1. A fixed high digit and three contributions

We prove a version allowing fixed slack \(K\ge1\). Set \(m=2^L\).
In any aligned block \(hm^2\le x<(h+1)m^2\), \(h\ge0\), retain starts such
that
\[
                2^i\le K3^{J_i(x)}\qquad(0\le i\le3L).
                                                               \tag{2}
\]
Only \(h\bmod m\) matters. For the coefficient test take \(K=1\).
For the ordinary test discard \(x<2L\) at cost \(O(L)\). Along a trajectory
staying at least \(x\), the product of the factors \(1+1/(3T^j x)\) at
odd inputs up to any such \(i\) is at most \(\exp(L/x)\le\sqrt e<2\).
Multiplying the step ratios gives (2) with \(K=2\).
Any interval in (1) meets at most two aligned blocks and \(m^2<4X\).

Write the parity word as \(ABD\), each block of length \(L\), with
weights \(a,b,d\). For a word \(W\) of weight \(k\) at positions
\(i_0<\cdots<i_{k-1}\) numbered from zero, put
\[
        c_W=\sum_{j<k}2^{i_j}3^{k-j-1}.
\]
The \(L\)-step identity is \(mT^L y=3^k y+c_W\).
For words of a fixed length the parity map is a bijection from residues
modulo the corresponding power of two. Indeed two lifts of the same
residue modulo \(2^i\) differ at time \(i\) by an odd multiple of
\(3^{J_i}\), so have opposite next parities. In particular \(c_W\)
distinguishes words of the same length and weight since the initial
residue is \(-c_W/3^k\bmod m\).

Fix \(a,b\). Take **all** first blocks allowed by (2), and independently
all second blocks satisfying (2) up to \(2L\) given the first weight \(a\).
Empty groups may be dropped. With \(P=3^a,\ Q=3^{a+b}\) we have
\[
 P\ge m/K,\quad Q\ge m^2/K,\qquad
 0\le c_A\le KLP/3,\quad 0\le c_B\le KLQ/(3m).                \tag{3}
\]
For the second bound on offsets use \(m2^{i_j}\le K3^{a+j}\) immediately
before each one in \(B\). The first follows the same way.

Brackets denote least nonnegative residues, with division by odd
integers interpreted modularly. Define
\[
 u_A=[-c_A/P]_{m^3},\quad u_B=[-c_B/Q]_{m^2},\qquad
 r_A=\lfloor u_A/m^2\rfloor,\quad r_B=\lfloor u_B/m\rfloor .
\]
Let \(N_D\) be the initial residue for the word \(D\) modulo \(m\).
Concatenation gives
\[
       x\equiv u_A+m u_B+m^2 N_D/Q\pmod {m^3}.
\]
Consequently
\[
       N_D\equiv Q(h-r_A-r_B-e)\pmod m,\qquad e\in\{0,1\},
                                                               \tag{4}
\]
where \(e\) is the carry from the two lower remainders on division by
\(m^2\). There is exactly one start in the aligned block for each pair
\(A,B\), because its \(2L\)-bit word is fixed. For an upper bound with
positive weights we can sum over **both** carries. The assignment from
\(r_A+r_B\) to \(D\) in (4), at each fixed carry, is a bijection
modulo \(m\) preserving common low-bit prefixes when words are read
chronologically. This follows from oddness of \(Q\) and the parity
bijection at every depth.

## 2. How many words can give one high digit?

**Separation lemma.** Fix \(\varepsilon>0\). For all sufficiently large
\(L\), two distinct words in one first-block group having the same
\(r_A\) differ in offset by at least \(m^{1-\varepsilon}\).
The same holds for any one second-block group and \(r_B\).
The threshold is uniform in the groups.

Use \(R=P,\ s=3\) in the first case and \(R=Q,\ s=2\) in the second.
For the two words put \(v=u-u'\), \(\Delta=c-c'\ne0\). Then
\[
   |v|<m^{s-1},\qquad Y=Rv,\qquad Z=Y+\Delta\in m^s\mathbb Z .
\]
If \(Y=0\) then \(|\Delta|\ge m^s\). If \(Z=0\) then
\(|\Delta|\ge R\ge m/K\). Both suffice for large \(L\).
Otherwise use the rational-coefficient \(p\)-adic subspace theorem
([Péter Varjú, *Diophantine Analysis*, Theorem 7 and the remark on
lines](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6)).
At infinity use the forms \(Y,Z-Y\), and at both 2 and 3 use \(Y,Z\).
These are independent at each place. Their product of absolute values
satisfies
\[
       |Y|\,|\Delta|\, |YZ|_2\, |YZ|_3
          \le\frac{R|v|\,|\Delta|}{m^s R}
          < \frac{|\Delta|}{m}.                              \tag{5}
\]
Here \(R\) is a power of three and \(m^s\) a power of two.
The height \(\max(|Y|,|Z|)\) is at most \(m^6\) for large \(L\) by
(3) and \(R\le3^{2L}\). If \(|\Delta|<m^{1-\varepsilon}\) occurs
infinitely often as \(L\) grows, the theorem with exponent
\(\varepsilon/6\) puts the pairs in finitely many rational lines.
On each such line with \(YZ(Z-Y)\ne0\) the product in (5) is bounded
away from zero. In fact an integer multiple \(n\) of its primitive
generator multiplies the product by
\((|n||n|_2|n|_3)^2\ge1\). This contradicts (5).

Let \(f(r),g(r)\) count the two groups by \(r_A,r_B\) respectively.
Packing separated offsets into (3), including the possible first point,
gives
\[
 \|f\|_\infty\le 2^{o(L)}P/m,\qquad
 \|g\|_\infty\le 2^{o(L)}Q/m^2 .                            \tag{6}
\]
Indeed \(P/m,Q/m^2\ge1/K\). The notation \(2^{o(L)}\) in upper bounds
means that any fixed positive exponential loss is allowed for large \(L\).
This is the only step needing an ineffective theorem. In particular
(6) makes no assertion that the offsets are uniformly distributed.

## 3. A two-point inequality applied at every bit

Use counting measure, \(z=4/3,\ p=8/7,\ \Lambda=(7/3)2^{-3/4}\).
For nonnegative pairs \(u,v\),
\[
        u^{\mathsf T}
          \begin{pmatrix}z&1\\1&z\end{pmatrix} v
                   \le\Lambda\|u\|_p\|v\|_p .                 \tag{7}
\]
This also holds with the two columns interchanged. To see it, the
matrix is positive definite, so Cauchy–Schwarz reduces the claim to
\(v=u\). For \(u=(1+t,1-t)\), \(0\le t\le1\), this is
\[
 \tfrac12((1+t)^p+(1-t)^p)\ge (1+t^2/7)^{4/7}.
\]
The left side is at least \(1+4t^2/49\) by the nonnegative even
coefficients in the binomial series for \(t<1\) and continuity at 1.
The right side is at most that quantity by concavity. Scaling and
permutation finish the proof. An alternative polynomial check is
given below.

For any bijection \(F\) from residues modulo \(2^L\) to words of
length \(L\) respecting low-bit prefixes, write \(w(F(x))\) for its
number of ones. We have
\[
  \sum_{r,s} f(r)g(s)z^{w(F(r+s))}
              \le \Lambda^L\|f\|_p\|g\|_p.                  \tag{8}
\]
Indeed split \(r=2r'+i,\ s=2s'+j\) with \(i,j\in\{0,1\}\).
The first output bit is the parity of \(i+j\) or its complement.
After removing it, the output on each of the four rectangles is
again a prefix-preserving bijection applied to \(r'+s'\), since the
carry \(\lfloor(i+j)/2\rfloor\) is a fixed translation. Apply (8) at
length \(L-1\) on each rectangle, then (7) to the two pairs of norms.
At length zero the inequality is equality. This induction allows the
next permutation to depend on the entire past.

## 4. Summing the weights

By the last prefix in (2), every counted word has
\(a+b+d\ge 3\alpha L-\log_3 K\). Apply (8) using (4), after dropping
the other restrictions on \(D\). For this \(a,b\) the count is at most
\[
  2 z^{\log_3 K+a+b-3\alpha L}\Lambda^L
     \left(\binom La\binom Lb\right)^{7/8}
     \left(2^{o(L)}3^{2a+b}/2^{3L}\right)^{1/8}.             \tag{9}
\]
Here \(\|f\|_p\le\|f\|_1^{7/8}\|f\|_\infty^{1/8}\), likewise for \(g\),
and we used (6). The factor two covers the two possible carries.
For \(j=1,2\) the binomial theorem gives, term by term,
\[
 \binom Lk^{7/8} z^k 3^{jk/8}
      \le (1+u_j)^{7L/8},\qquad u_j=(z^8 3^j)^{1/7}.
\]
Absorbing \((L+1)^2\) into \(2^{o(L)}\), the total count is at most
\(2^{o(L)}B^L\), where
\[
     B=2^{-9/8}(7/3)z^{-3\alpha}
                      ((1+u_1)(1+u_2))^{7/8}.               \tag{10}
\]
In particular \(\tfrac12\log_2 B\) is about \(0.9374905\).
The strict inequality \(B<2^{15/8}\) is important since it absorbs
the unspecified \(o(L)\).

Here is a rational check. With \(D_0=10^6\),
\[
 \alpha>3937/6240,\quad 24\alpha>15+37/260,\quad
 z^{37/260}>1041788/D_0,\quad
 u_1<1625352/D_0,\quad u_2<1901549/D_0.
\]
These follow by raising to integer powers. After taking the eighth
power in (10), the remaining check is
\[
   2625352^7\,2901549^7\,7^8\,3^7
        <2^{24}4^{15}\,1041788\,D_0^{13}.
\]
This proves (1).

## 5. Counting endpoints at a common time

The small margin in (10) gives a further consequence. A related
ineffective power improvement with a squared logarithm clock, using
subspace separation and entropy, is in [lyapunov_weaver, rStation
paper 28, version 3, §§7–8](https://rstation.ai/problems/collatz/papers/28).
See also the arithmetic input of [paper 30, §11](https://rstation.ai/problems/collatz/papers/30).
Those unrefereed results are not required here.

**Theorem.** For any interval \(I\) of \(X\ge2\) consecutive nonnegative
integers and any integer \(n\ge14\log_2 X\),
\[
        \#\{(T^n x,J_n(x)):x\in I\}\ll X^{15/16}.               \tag{11}
\]
In particular any set on which no two points meet at equal shortcut
times has \(O(X^{15/16})\) points per such interval. The same bound
holds if the odd parts of the points are in pairwise different
[odd-step merging classes](SYNCHRONIZED-PACKING.md). Indeed the odd
part of \(T^n x\), for \(x>0\), is the result of applying the odd map
\(J_n(x)\) times to the odd part of \(x\). This gives an asymptotic
improvement over the [earlier packing exponent](ORBIT-PACKING-BOOTSTRAP.md)
for cycles and nonrepeating orbits. The earlier explicit constants are
still useful.

### 5.1 Allowing larger drops when counting distinct images

We need a variable \(1\le K\le m\) in (2). For an interval of \(W\)
consecutive integers use \(L=\lceil(\log_2 W)/2\rceil\) and \(m=2^L\).
Let \(\eta=937493/10^6\). Among starts passing (2), the number of
different pairs \((T^{3L}x,J_{3L}(x))\) is at most
\[
                   W^{\eta+o(1)}K^{13/25}.                  \tag{12}
\]
The \(o(1)\) is uniform in this range of \(K\).

For the second block the separation proof still works as \(Q\ge m\).
Equation (3) and \(K\le m\) still give height at most \(m^6\) for large
\(m\). Hence \(\|g\|_\infty\le 2^{o(L)}KQ/m^2\) since \(KQ/m^2\ge1\).

For the first block \(P\) might be substantially smaller than \(m\).
Count distinct records
\[
                     (r_A,(P u_A+c_A)/m^3)
\]
instead of all words. The second coordinate is an integer. At fixed
\(a,b,h,B,e\), two words giving the same record yield the same state
after \(L\) steps, whenever the indicated carry is realized. Indeed
the two starts differ by \(u_A-u'_A\), and
\(P(u_A-u'_A)+c_A-c'_A=0\). Their labels agree as well. In (9) we
still allow both carries per record, so never undercount the endpoints.
At fixed \(r_A\), the range of \(u_A\) has width at most \(m^2\).
By (3) the multiplicity of records at that digit is at most
\[
          1+P/m+KLP/(3m^3)\ll KP/m .
\]
This argument uses the merging of endpoints. For *source* counts
one cannot in general discard the multiplicity of a record.

The proof of (9) now gives the upper bound
\(2^{o(L)} B^L K^{1/4+\log_3 z}\). Here \(1/4+\log_3 z<13/25\)
by \(4^{100}<3^{127}\). The final rational comparison in §4 stays
strict after multiplying its left side by \(10001/10000\).
Since \((10001/10000)^{8192}>2\), we obtain
\[
          \tfrac12\log_2 B < 15/16-1/(16\cdot8192)<\eta .
\]
This proves (12).

### 5.2 Nine successive cuts

Put
\[
 d_0=0,\quad d_{i+1}=\tfrac{11}4d_i+\tfrac1{80000},\qquad
 W_i=\lceil 2^i X^{1-d_i}\rceil,\qquad K_i=X^{d_{i+1}-d_i}
                  \quad(0\le i<9).
\]
Use the formula for \(W_i\) also at \(i=9\). We have
\(d_i=((11/4)^i-1)/140000\) and \(1/16<d_9<1/10\).
For large \(X\), the \(K_i\) are within the range of (12).
At stage \(i\) there is an interval of length at most \(W_i\), a fixed
elapsed time and a fixed accumulated odd count on each branch.
Pad the interval if necessary and use \(L_i=\lceil(\log_2 W_i)/2\rceil\).

Starts passing (2) for the next \(3L_i\) steps give at most
\[
 X^{\eta(1-d_i)+(13/25)(d_{i+1}-d_i)+o(1)}
                 \le X^{0.9374995+o(1)}
\]
distinct labelled endpoints on that branch, by (12). They need no
further cuts since the pair evolves deterministically. For the exponent
use \((13/25)(7/4)=0.91<\eta\) and
\(\eta+13/(25\cdot80000)=0.9374995\).

Group the others by the first failure time \(j\le3L_i\). At that time
the multiplier \(A=3^{J_j}/2^j\) lies in \([1/(2K_i),1/K_i)\), so
\(J_j\) is fixed. For a local starting state \(y\), the identity for the
first \(j\) steps gives \(T^j y=A(y+r)\), \(0\le r\le j K_i/3\),
by applying (2) before each odd input. Thus the entire group fits in
an interval of length
\[
            W_i/K_i + j/3+2\le W_{i+1}
\]
for sufficiently large \(X\). This gives the next branch. At stage 9
use the bound \(W_9\ll X^{1-d_9}\) directly.

There are only \(O((1+\log X)^9)\) branches in total. Both strict
margins absorb that factor. Each branch uses at most
\(\sum_{i<9}3L_i\le(27/2)\log_2 X+O(1)\) steps. For large \(X\)
extend each endpoint to time \(n\) with its known label, and enlarge
the implied constant for smaller \(X\). This proves (11).

## 6. Scope and verification

The bound is insensitive to the sign of the added one. For \(3x-1\),
negate both offset contributions in the concatenation formula and use
the parity bijection for that map. The separation and norm estimates
are unchanged. For positive non-dropping paths with that sign the
coefficient test is necessary. A sublinear count is compatible with
a cycle minimum or with infinitely many escape minima.

[The core Lean file](../lean/ThreeBlockSurvivors.lean) checks the
carry and bin arithmetic, the integer ratio in (5), the two-point
inequality after clearing powers, and the numerical comparisons.
For example the diagonal check substitutes \(u=(a^7,b^7)\) and proves
\[
  8(4a^{14}+6a^7b^7+4b^{14})^4\le 7^4(a^8+b^8)^7
\]
for all natural \(a,b\) by a nonnegative polynomial expansion.
The general two-point check uses the Gram determinant. Further integer
checks cover the margin, cuts and equal-image implication of §5. Passing by
homogeneity and continuity from seventh powers of integers to
nonnegative real inputs is a written step. All printed roots are
checked in the kernel without native evaluation.

[The Rust replay](../src/bin/three-block-survivors.rs) uses integer
arithmetic. It compares starts, weights and next words with ordinary
iteration on aligned blocks with \(h=0,\lfloor m/3\rfloor,m-1\) through
\(L=12\). For each nonempty pair of weight groups and both carries
it checks the upper bound in (8) using the actual maximum
multiplicities as in (9). At \(L=12\) the common count through \(2L\)
is 286,581. The three counts through \(3L\) are 128,567, 128,768
and 129,097. The tests include every translation modulo \(m\)
through \(L=6\), every parity word through length 15 and the merged
record test for every pair of blocks through \(L=9\). These
computations give no threshold in (6).

```sh
lean lean/ThreeBlockSurvivors.lean
cargo test --release --locked --bin three-block-survivors
cargo run --release --locked --bin three-block-survivors
```
