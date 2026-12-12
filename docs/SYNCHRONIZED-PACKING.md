# One reciprocal bound over all odd-step merging classes

**Written result, 12 December 2026.** Write \(T\) for the shortcut map
and \(Sx=(3x+1)/2^{h(x)}\) for its acceleration from one odd integer to
the next. Let \(P\) be the positive odd integers whose orbits never
reach 1. Put
\[
 x\sim y\quad\Longleftrightarrow\quad
 S^j x=S^j y\text{ for some }j\ge0 .
\]
The two exponents must be the **same**. For each equivalence class
\(A\) in \(P\), let \(m_A=\min A\). Then
\[
 \boxed{\displaystyle\sum_{A\in P/{\sim}}\frac1{m_A}<\frac14.}       \tag{1}
\]
The only external numerical input is
[Bařina's verification below \(F=2^{71}\)](https://pcbarina.fit.vutbr.cz/).
There is no hypothesis on the density of predecessors.

This sums over all additional cycles, all their incoming branches and
all escaping components together, taking **one minimum per class**.
It bounds the sum of reciprocals of any selection of odd vertices in
\(P\) from distinct classes. In particular this works for one entire
escaping orbit and simultaneously one lap of every additional cycle.
It gives no upper bound on the total number of classes.

The quotient is important. A large collection of integers that all
merge after the same number of odd steps contributes just one term.
For comparison, the [project packing argument](ORBIT-PACKING-BOOTSTRAP.md)
uses an injective forward map on a set of integers. Earlier work on
single paths includes [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1).
The product comparison in the tail argument of
[mathmatthew, paper 217](https://rstation.ai/problems/collatz/papers/217)
motivated §1. That paper gives a sharper numerical gap bound for the
union of cycles alone. Neither of these estimates is used to prove (1).

## 1. A cost inequality for the least representatives

If two points meet at some common time they stay together. This gives
transitivity by taking the larger of two meeting times. The induced map
\(A\mapsto SA\) is injective, since a meeting after applying \(S\)
is a meeting one step later for the original pair.

Take the finite list \(E_X=\{m_A:m_A<X\}\) and let \(N(X)=|E_X|\).
The \(S^k x\) for \(x\in E_X\) lie in distinct classes. Replace each
by the minimum of its class. Any new entries outside \(E_X\) are at
least \(X\), so the product cannot be smaller than that of \(E_X\).
Consequently
\[
 \prod_{x\in E_X} S^k x\ \ge\prod_{x\in E_X} x.
\]
Write \(H_k(x)=\sum_{0\le j<k}h(S^jx)\). On \(P\), every iterate
exceeds or equals \(F\). Thus \(2^{H_k(x)}S^kx\le (3+2^{-14})^k x\).
Use \((3\cdot2^{14}+1)^{200}<2^{317+14\cdot200}\), multiply over
the list and cancel to obtain
\[
 200\sum_{x\in E_X} H_k(x)\le317 k N(X).                       \tag{2}
\]
The [kernel proof](../lean/SynchronizedPacking.lean) uses integer
products, including the case of the empty list.

For \(2^{L-1}<X\le2^L\) choose \(k\) as follows:
\[
 k=k_L=
 \begin{cases}
 L-33,&72\le L\le74,\\
 \lfloor(200L-420)/317\rfloor,&L\ge75 .
 \end{cases}
\]
Then \(L-317k/200>0\). Equation (2) implies
\[
 (L-317k/200)N(X)
 \le\sum_{x\in E_X}(L-H_k(x))_+
 =\sum_{i=1}^L \#\{x\in E_X:H_k(x)< i\}.                     \tag{3}
\]
Since the first shortcut input is odd, the event on the right is
exactly that at least \(k+1\) of the first \(i\) shortcut inputs are
odd. The extra one is the input at time \(H_k(x)\).

## 2. A short prefix that a least representative can use

Each parity word of length \(d\) beginning in one has \(j\ge1\) ones.
Write their positions as \(0=i_1<i_2<\dots<i_j<d\). A path to
endpoint \(y=T^d x\) obeys
\[
 2^d y=3^j x+C,\qquad C=\sum_{a=1}^j 3^{j-a}2^{i_a}.
\]
The path is possible from a positive odd start precisely when
\(y\equiv C2^{-d}\pmod{3^j}\) for the endpoints used below. In fact
one may reverse the word, multiplying by 2 at a zero and using
\((2y-1)/3\) at a one. The congruence gives each division by three
in turn. An integral inverse odd step is odd and positive, and a
reversed even step is positive and even. The odd part of \(y\) is
\(S^j x\), even if the last run of divisions was unfinished.

Fix \(d=16\). If the same pair \((j,C2^{-d}\bmod3^j)\) is possible
at a shorter length \(d'\ge1\) beginning in one, the endpoint \(y\)
also comes from that shorter word. Its start \(x'\) is strictly smaller.
Indeed \(C<2^{d-1}3^j\) by summing the geometric coefficients, while
\(y\ge F>3^{16}\). Hence
\[
 3^j x'=2^{d'}y-C'<2^{d-1}y<2^d y-C=3^j x .
\]
The two starts have the same \(S^j\) image. This contradicts
minimality. If several words first attain the pair at length 16, only
the one with the largest \(C\) can be used, independent of the endpoint.
Ties in \(C\) would give the same starting value and hence the same
word. The necessary prefix count at each weight is therefore bounded
by the number of pairs first attained at 16.

Indexed by \(j=0,\ldots,16\), these numbers are
\[
 (0,0,0,0,0,0,3,142,878,2122,2543,1907,991,364,91,15,1).
\]
The [native Lean calculation](../lean/SynchronizedPackingReplay.lean)
reads the bits from right to left, forms \(C\), and divides by 2
modulo \(3^j\) repeatedly. The [Rust calculation](../src/bin/synchronized-packing.rs)
instead iterates all odd starts below \(2^d\) for \(1\le d\le16\).
The parity words run through all words starting in one. To see this,
the two lifts of a residue differing by \(2^d\) have \(d\)-step images
differing by \(3^j\), hence opposite next bits.
The endpoints in this enumeration are less than \(3^j\) by the
following identity, valid for every prefix of length \(i\) and weight \(j\):
\[
 \left\lfloor T^i x/3^j\right\rfloor=\left\lfloor x/2^i\right\rfloor .
                                                               \tag{4}
\]
Indeed \(T(2a)=a\), \(T(2a+1)=3a+2\), and successive integer
divisions by 2 and 3 commute.

## 3. Counting and integrating

For a fixed \(L\), start a row \(b_{16,j}\) at the displayed counts.
Use \(b_{i,j}=b_{i-1,j}+b_{i-1,j-1}\) with zeros outside the preceding
row. For \(72\le L<84\), after each update set \(b_{i,j}=0\) if
\[
 2^{L-i}3^j\le F.
\]
By (4) any such prefix from \(x<2^L\) would have \(T^i x<F\).
For larger \(L\) simply omit this test. Let
\(B_{i,k}=\sum_{j\ge k+1}b_{i,j}\) and use zero for \(i\le16\),
where \(k+1>16\). This bounds the number of eligible parity prefixes.
Each such word occupies one residue modulo \(2^i\), so its contribution
to (3) is at most \(\lceil X/2^i\rceil\).

Integrate (3) against \(dX/X^2\) on the octave. The integral of
\(\lceil X/2^i\rceil\) is \(2^{-i}p_{L-i}\), where \(p_0=1\) and for
\(d\ge1\)
\[
 p_d=\sum_{a=2^{d-1}}^{2^d-1}\frac1a .
\]
This follows by integration on unit intervals after scaling by \(2^i\).
Pairing \(1/(2a)+1/(2a+1)<1/a\) proves monotonicity. Exact upper
bounds for \(100p_d\) are \(c_d=100,100,84,76,73\) for \(d=0,1,2,3,4\)
and \(c_d=73\) thereafter. Thus the octave contributes at most
\[
 \int_{2^{L-1}}^{2^L} N(X)\frac{dX}{X^2}
 \le
 \frac{2\sum_{i=17}^L c_{L-i}2^{L-i} B_{i,k}}
 {(200L-317k)2^L}.                                         \tag{5}
\]
Round each right side upwards to a multiple of \(10^{-12}\). Both
finite calculations give the following integer numerators.

| \(L\) | Sum in units of \(10^{-12}\) |
|---|---:|
| 72 through 83 | 80,520,349,261 |
| 84 through 420 | 167,381,867,785 |
| Total | 247,902,217,046 |

## 4. Tail and conclusion

For \(L\ge421\) drop all prefix and floor restrictions. Give each
one weight \(17/10\) in the sum over binary words. Then
\[
 2^{-i}B_{i,k}
 \le (27/20)^i(17/10)^{-k-1}.
\]
Use \(p_d\le1\), \(L-317k/200\ge21/10\), \(k+1\ge0.63L-2\)
and \((27/20)/(17/10)^{0.63}<967/1000\).
Summing the geometric progression in \(i\), the left side of (5)
is at most
\[
 \frac{27}{7}\frac{10}{21}\left(\frac{17}{10}\right)^2
 (967/1000)^L < 6(967/1000)^L .
\]
The sum from \(L=421\) is below \(1/5000\). There are no representatives
below \(F\). Integrating each indicator \(1_{m_A<X}\) gives
\(\sum_A 1/m_A=\int_F^\infty N(X)\,dX/X^2<249/1000+1/5000<1/4\).

## 5. What an escaping component would look like

For odd \(x\) on an escaping orbit put
\[
 K(x)=x\prod_{i\ge0}\left(1+\frac1{3S^ix}\right).
\]
No two odd iterates are in the same class, since a meeting at a fixed
lag would make the orbit eventually periodic. Equation (1) gives
\[
 x<K(x)<e^{1/12}x<(12/11)x,\qquad
 K(Sx)=3K(x)/2^{h(x)}.                                     \tag{6}
\]
This real normalization is the one in
[paper 168](https://rstation.ai/problems/collatz/papers/168), with a
bound from (1). For numbers in the same class \(K(x)/K(y)\) is a
power of 2, by following them equally far to their common point.
Consequently the smallest odd number in any class minimizes \(K\)
there as well. A strictly larger value of \(K\) would be larger by
a factor of at least 2, contradicting (6).

Every odd unit \(y\) (here \(3\nmid y\)) has a positive odd unit
predecessor \((2^q y-1)/3\) with \(1\le q\le4\). Take the least
positive exponent giving integrality, 1 or 2. If the result is
divisible by 3, increasing the exponent by two replaces that result
\(z\) by \(4z+1\). Denote the least admissible unit exponent by \(q(y)\).
Within an escaping component, the classes that contain units therefore
form a two-sided sequence \(A_b\), \(b\in\mathbb Z\), with \(SA_b=A_{b+1}\)
on the quotient. Forward images are units, inverse unit steps exist,
and the induced map is injective. A repeated class would force a cycle.

Let \(u_b\) be the smallest odd unit in \(A_b\) and \(K_b=K(u_b)\).
These also minimize \(K\) among the units of their class. There is
an integer \(D_b\) with
\[
 \boxed{\quad K_{b+1}=3K_b/2^{D_b},\qquad
 h(u_b)\le D_b\le q(u_{b+1})\le4.\quad}                     \tag{7}
\]
Indeed \(S u_b\) belongs to the next class, so its \(K\) is the
minimum times a nonnegative integral power of 2. This gives the first
inequality. Apply the same minimality in \(A_b\) to the least unit
predecessor of \(u_{b+1}\) for the other one. Both tails satisfy
\(u_b\to\infty\) as \(|b|\to\infty\), and \(\sum_b 1/u_b<1/4\).
More strongly (1) bounds the sum over the sequences for all escaping
components at once.

If \(h(u_b)=q(u_{b+1})\), the two representatives are consecutive
on a trajectory, since \(S u_b\ge u_{b+1}\) and
\(u_b\le (2^{q(u_{b+1})}u_{b+1}-1)/3\). In general they need not be
the same pair of states as those witnessing the class transition.
In particular (7) bounds the changes of the minima. It gives no
universal bound of four on the valuations of an escaping trajectory.

One can track the least odd \(m_b\) as well, allowing multiples of
three. Write \(K(u_b)=2^{E_b}K(m_b)\). Since \(m_b\) or \(4m_b+1\)
is a unit, and the latter has the same successor with two extra
halvings, \(0\le E_b\le2\). The least odd inverse exponent of
\(u_{b+1}\) is either 1 or 2. As in (7) we obtain
\[
 K(u_{b+1})=3K(m_b)/2^{F_b},\qquad
 1\le h(m_b)\le F_b\le2 .
\]
Thus the changes between consecutive least odd representatives also
use exponents at most four, namely \(F_b+E_{b+1}\). If
\(h(m_b)=2\), then \(S m_b=u_{b+1}\) by comparison with the least
odd predecessor of \(u_{b+1}\).

The [extremal predecessor note](EXTREMAL-PREDECESSORS.md) considers
a different choice in each unit class, maximizing \(K(x)/x\). Its
representatives admit a precise alternative between an actual step
and a jump. The same comparison is available on cycles.

Finally extend \(K(2x)=2K(x)\) on escaping integers. Set \(f=1/K\)
there and \(f=0\) on all eventually periodic points. This is a
square-summable nonnegative solution of
\[
 f(2n)=f(n)/2,\qquad f(3n+1)=f(n)/3\quad(n\text{ odd in the second law}).
\]
Conversely every solution vanishes on a cycle because \(2^N\ne3^k\)
for positive lap counts, and hence vanishes on every point entering
a cycle. Thus ruling out nonzero solutions would rule out escape.
Additional cycles would still require a separate argument.

## Reproduction

Run from the repository root with Lean 4.33.1.

```sh
lean lean/SynchronizedPacking.lean
lean lean/SynchronizedPackingReplay.lean
cargo run --release --locked --bin synchronized-packing
cargo test --release --locked --bin synchronized-packing
```

The first file checks the abstract product and cost argument in the
kernel, together with tail constants. The second checks the two finite
calculations by native evaluation and the small harmonic comparisons
in the kernel. The Rust binary uses exact integers and prints to stdout.
The parity-word interpretation, integration, infinite bounds and
consequences for actual Collatz orbits are written arguments.
