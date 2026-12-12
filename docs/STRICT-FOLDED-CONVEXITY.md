# Strict convexity of folded cycles

**Written result, 12 December 2026.** Let a nontrivial primitive positive
integer cycle have odd values \(x_i\), least and greatest odd values
\(m,M\), and \(k\) odd steps with \(2^{h_i}x_{i+1}=3x_i+1\).
Write \(H_i=\sum_{u<i}h_u\), \(N=H_k\), and \(S\) for the range of
\(iN/k-H_i\) over a period. Then
\[
 \boxed{1\le k\le 2^{16000}\quad\Longrightarrow\quad
           M>4m,\qquad S>2.}                                      \tag{1}
\]
This uses an external convergence computation below \(2^{71}\), a
finite integer certificate and the written arguments below. The bound
is on the **number of odd steps**, with no upper bound on the values.
Wider cycles and divergent orbits remain open.

At **every** period the conditions \(M<4m\) and \(S\le2\) are equivalent
for such a cycle. Either would require strict convexity of an integer
list described below, \(4m\ge3k^2-k\), and
\[
 m \ \ge\ k^{1+\gamma/h-o(1)},\qquad
 \gamma=\log_2 3,\qquad
 h=(2-\gamma)\frac{5\gamma}{3}+(2\gamma-3)\frac32,\qquad
 1+\gamma/h>2.1729.                                             \tag{2}
\]
These necessary conditions use no external finite convergence result.
In particular, arbitrarily long cycles in this range would force
upper rational approximations to \(\gamma\) with exponent at least
\(1+\gamma/h\), since \(0<N/k-\gamma<1/(3m\ln2)\).

## 1. The two layers and the rotation

First suppose \(M<4m\). Multiply each \(x_i<2m\) by 2 and leave the
others unchanged. This gives \(Y\in[2m,4m)\) with multiplier \(c=2\)
for even \(Y\), \(c=1\) for odd \(Y\). Every even \(Y\) equals 2
modulo 4. Distinct odd parts give distinct \(Y\)'s. Sort them, using
ranks \(0\le j<k\), so \(Y_0=2m,\ c_0=2\). In this note the indices
of \(Y,c\) refer to **sorted ranks**.

Follow [the folded rotation argument](FOLDED-CYCLES.md#2-the-successor-ranks-form-a-rotation).
The numerator \(3Y+c\) increases strictly and its maximum is less
than twice its minimum. Its ratio to the next folded value is a power
of two strictly between \(3/2\) and 6. Division by 2 applies to the
initial ranks with \(3Y+c<8m\), division by 4 to the rest. Each group
maps in order, the second group before the first. The sum of the
exponents is \(N\) by cancellation of the multipliers over the cycle.
Thus with \(p=N-k\) the map is the single rotation \(Rj=(j+p)\bmod k\)
and
\[
 b_j=1+\lfloor(j+p)/k\rfloor,\qquad
 2^{b_j}Y_{Rj}=3Y_j+c_j.                                       \tag{3}
\]
For \(a_j=1-\log_2 c_j\), the exponent on the actual odd edge is
\(b_j+a_j-a_{Rj}\). Starting at rank zero the discrepancy at a visit
to rank \(j\) is \(j/k+a_j\), so \(S<2\). A cyclic change of start
translates the discrepancies by a constant.

Conversely suppose \(S\le2\). Subtract the minimum of \(iN-kH_i\)
and write the resulting integers as \(j_i+ka_i\) with
\(0\le j_i<k\) and \(0\le a_i\le2\). The ranks now advance by \(p\)
modulo \(k\) by construction. Use \(U_i=2^{2-a_i}x_i\).
The edge equation has the form (3) with \(U_i\) and \(2^{2-a_i}\).
Within one rank the common denominator maps the order of \(U_i\)
strictly to the next rank. Indeed the numerator difference for two
ordered values is at least \(3-3=0\), and equality would give identical
successors, impossible on a primitive cycle. After \(k/\gcd(k,N)\)
steps the permutation within a rank is increasing and therefore the
identity. This forces \(\gcd(k,N)=1\). The value \(a_i=2\) would now
duplicate rank zero at the two extremes. Hence \(a_i\le1\), and dividing
\(U_i\) and its multiplier by 2 gives the integer equation (3).

Extend the rank list by \(Y_{k+j}=2Y_j,\ c_{k+j}=2c_j\), repeating
the rule as needed. Equation (3) becomes
\[
                    2Y_{j+p}=3Y_j+c_j.                        \tag{4}
\]
In the converse direction the entries have yet to be ordered. At least
one gap \(Y_{j+1}-Y_j\) is positive since they sum to \(Y_0>0\). A
positive gap stays positive under (4), because \(c_{j+1}-c_j\ge-1\)
on the base ranks, including the seam where \(c_k=4\). By the single
rotation all gaps are positive. Rank zero carries \(c_0=2\), so
\(m=Y_0/2\) and \(M<2Y_0=4m\). This proves the equivalence.

For clarity, \(0<p<k-1\) in the nontrivial case. The odd states are
prime to 3 and cannot contain 1 or 5, so \(m\ge7\). Taking products
gives
\[
 \gamma<N/k\le\log_2(3+1/7)<5/3.
\]
The inequalities \(3/2<N/k<5/3\) exclude \(k=1,2\) and give the
claim for \(k\ge3\).

## 2. The two exceptional second differences

Set
\[
 g_j=Y_{j+1}-Y_j,\qquad d_j=g_{j+1}-g_j.
\]
Both sequences double after a shift by \(k\). Differencing (4) gives
on the base ranks
\[
 \begin{split}
 2^{b_j}g_{Rj}&=3g_j+c_{j+1}-c_j,\\
 2^{b_j}d_{Rj}&=3d_j+c_{j+2}-2c_{j+1}+c_j.                 \tag{5}
 \end{split}
\]
We prove \(d_j>0\) for all \(j\).

For \(j\le k-3\) the last forcing in (5) has absolute value at most
2. A strict sign persists. If \(d_j=0\), the three \(Y\)'s are equally
spaced. An even spacing gives identical multipliers. With odd spacing
the endpoints must be odd, since two even endpoints would be 2 modulo
4 and differ by twice an odd number. The middle is then even and the
forcing is \(-2\). Thus a nonpositive \(d\) cannot become positive
here. Also \(d_{Rj}=0\) implies \(d_j=0\) and all three multipliers
coincide, so the gap equation is homogeneous.

Write \(A=k-2,\ B=k-1\). The forcing at \(B\) equals
\(2c_1-8+c_B\in[-5,-2]\). At \(A\) it equals
\(4-2c_B+c_A\in[1,4]\). Consequently the only possible transition
from a nonpositive \(d\) to a positive one starts at \(A\) with
\(d_A=0\). Even \(d_A=-1\) gives a right side at most 1, too small for
a positive left side. Since \(\sum_{j<k}d_j=g_0>0\), failure of strict
positivity anywhere on the single rotation would force \(d_A=0\).

Suppose then \(d_A=0\). Trace this zero backwards until reaching \(B\)
as source. All intervening sources are ordinary, so their second
differences vanish and their gap equations are homogeneous. The
equation at \(B\) must have right side zero. The only possibility is
\(d_B=1,\ c_B=1,\ c_1=2\). Thus its first-difference forcing is
\(4-1=3\). If \(D\) is the number of steps from \(B\) to \(A\), and
\(t\) their total clock, then
\[
        2^t g_A=3^D(g_B+1),\qquad g_A=g_B.                  \tag{6}
\]
The first step has clock 2 and \(D>1\) because \(p\ne k-1\), so
\(t\ge3\). Equation (6) gives \(3^D\mid g_B\) and
\((2^t-3^D)g_B=3^D\). Positivity forces \(2^t=3^D+1\), impossible
modulo 8. This proves
\[
                  g_0<g_1<\cdots<g_{k-1}<2g_0.              \tag{7}
\]
In particular \(g_0\ge k\). Summing \(g_j\ge g_0+j\) gives
\(2m\ge kg_0+k(k-1)/2\). This implies \(4m\ge3k^2-k\) and
\(g_0\le 2m/k\).

## 3. A finite count of possible gaps

Use any positive integer \(L\). Partition the ranks into at most \(L+1\)
consecutive cells on which the past \(L\) clocks are constant. The cuts
are at \(sp\bmod k\) for \(0\le s\le L\). Indeed, a backward step wraps
exactly when its starting rank lies below \(p\). Pulling this interval
back through \(s-1\) such steps gives the two cuts at \((s-1)p,sp\)
modulo \(k\).

For any two ranks in one cell, subtract (3) along those past steps.
The sequence of differences of the two multipliers determines the
current difference of the two \(Y\)'s modulo \(3^L\), since 2 is
invertible and the initial difference disappears. This is the residue
argument of [the signed stencil proof](FULL-MASK-EXCLUSION.md#2-what-the-last-l-steps-determine).

If \(b=1\), a multiplier 2 must be followed by 2, since
\((3(2x)+2)/2=3x+1\) is even. Hence the only possible ordered pairs of
multipliers across this step are
\[
                         (1,1),\ (1,2),\ (2,2).
\]
Taking differences of two pairs gives **seven** possibilities, including
zero. Clock 1 never occurs twice in succession because \(p/k>1/2\).
Among the first \(L-1\) of the \(L\) past positions in forward order
there are at least \(\lfloor (L-1)(2-N/k)\rfloor\) occurrences, by
summing the mechanical clocks. Each can be paired with its successor.

For (1) we use the published positive-integer convergence range
[below \(2^{71}\)](https://pcbarina.fit.vutbr.cz/), so \(m\ge2^{71}\).
In particular \(N/k\le\log_2(3+2^{-18})<485/306\), checked by
raising to the power 306. Thus there are at least \(r\) disjoint pairs
where
\[
 r=\lfloor 127(L-1)/306\rfloor,\qquad K_L=7^r3^{L-2r}.
\]
Within a cell at most \(K_L\) residues of its internal gaps are possible.

If the extreme internal gaps of one cell differ by \(w\), at most
\(K_L(1+w/3^L)\) distinct gaps are possible there. Ignore cells with
no internal gaps. The gap ranges of different cells are disjoint and
ordered by (7), and their widths sum to less than \(g_0\). At most
\(L+1\) gaps, including the seam, are external to the cells. All \(k\)
gaps are distinct. We conclude
\[
       k\le L+1+K_L\left(L+1+\frac{2m}{k3^L}\right).        \tag{8}
\]
Using one common bound for the full width in every cell would lose
an unnecessary factor of order \(L\) in the last term.

## 4. The checked interval of odd periods

Use \(P=32768,\ n=16384,\ Q=2^P\), and
\[
 A_v=\sum_{j=0}^{n-1}
 \left\lfloor\frac{2Q}{(2j+1)v^{2j+1}}\right\rfloor,\qquad
 A_3<Q\ln2<A_3+n+1,\quad A_2<Q\ln3<A_2+n+1.
\]
The [integral remainder proof](MASK-RESONANCE.md#3-an-explicit-rational-enclosure-of-the-logarithm-ratio)
applies verbatim with these parameters. The integer remainder
comparisons are checked in both replays.

A row has a start \(s\ge1\) and positive \(a,b,c,d\) with
\[
  bc=ad+1,\qquad \Delta=bA_3-a(A_2+n+1)>0,\qquad
  cA_2-d(A_3+n+1)>0 .
\]
In particular \(a/b<\ln2/\ln3<c/d\). For \(s\le k<a+c\) we have
\(N/k>\gamma>d/c\). The determinant condition forces \(N/k\ge b/a\),
since a fraction strictly between \(d/c\) and \(b/a\) has denominator
at least \(a+c\). This is the reciprocal form of the
[Farey comparison](../lean/MaskResonance.lean). Therefore
\[
 \frac{k\Delta}{aQ}
 < N\ln2-k\ln3
 =\sum_{i<k}\ln(1+1/(3x_i))<\frac{k}{3m},
 \qquad m<\frac{aQ}{3\Delta}.                              \tag{9}
\]
Accept a row if \(aQ\le3\Delta\,2^{71}\), or if some \(L\ge1\)
passes the following test with \(R=3\Delta s3^L\).
\[
             (L+1)R + K_L((L+1)R+2aQ)<sR.                  \tag{10}
\]
The first alternative contradicts the convergence range. The second
contradicts (8) by (9) and \(k\ge s\).

Start at \(s=1\), using \(1/2,1/1\) as the initial endpoints.
After each row set the next start to \(a+c\). The next bracket is
proposed by adding multiples of one column to the other. Only the
displayed checks on each individual row, and coverage through the
final endpoint, are needed. The kernel proves extraction of a valid
row for every \(1\le k\le2^{16000}\) from a successful checker return.
The concrete return is checked by native evaluation.

The Rust replay finds 54 rows using the convergence range alone and
16,925 using (10). The largest \(L\) used is 10,666. On the closest
row the ratio of the left side of (10) to the right side rounds
up to 937,997 parts per million, at \(s=137528045312,\ L=18\).
Rust minimizes this ratio over its proposed short windows. Lean
takes the first successful short window. The methods need not
select the same \(L\).

This proves (1), since the odd \(M\) cannot equal \(4m\).

## 5. The exponent at arbitrary periods

It suffices to consider \(k\to\infty,\ m<k^3\), since (2) is
immediate above that range. Then \(m\gg k^2\) by §2 and
\(N/k=\gamma+O(1/m)\). Write \(t=\log_2 k,\ D=\lceil t\rceil\) and
\[
                     L=\left\lceil\log_3(8Dm/k)\right\rceil.
\]
Use the same partition by the past \(L\) clocks, without the finite
convergence input. Choose \(J\) uniformly over ranks for which
\(J,\ldots,J+D-1\) belong to one cell. The omitted set has size
\(O(DL)=o(k)\). Choose independent \(A,B\) uniform on
\(0,\ldots,D-1\), independent of \(J\), and set
\[
                         G=Y_{J+A}-Y_{J+B}.
\]
For fixed \(A\ne B\) this is strictly monotone in \(J\), by summing
(7). Thus \(H(G)\ge H(G\mid A,B)\ge(1-1/D)(t-o(1))\) bits.
Also \(|G|<2Dg_0\le4Dm/k\), so the cell and the \(L\) differences of
past multipliers determine \(G\) exactly.

For a fixed cell, pair every clock 1 with its following position inside
the word. There are \((2-\gamma)L+O(1)\) pairs and
\((2\gamma-3)L+O(1)\) singleton positions. At a pair, conditional
on \(J\), the two copies are independent draws from the same
distribution on at most three possible pair values. At a singleton
there are at most two values. Thus the difference is zero with
probability at least \(1/q\) for \(q=3,2\), respectively, by
Cauchy–Schwarz. This lower bound persists after averaging over \(J\)
in the cell. At most \(q(q-1)\) nonzero symbols remain.

The entropy of such a difference is at most
\[
 H_2(1/q)+(1-1/q)\log_2(q(q-1))=(2-1/q)\log_2 q ,
\]
where \(H_2\) is binary entropy. Indeed uniform distribution of the
remaining mass maximizes its contribution, and the resulting bound
decreases for zero mass at least \(1/q\). The costs are therefore
\(5\gamma/3\) per pair and \(3/2\) per singleton. By subadditivity,
\[
          t-O(1)\le H(G)\le \log_2(L+1)+hL+O(1).
\]
Substituting \(L=(\log_2 m-t)/\gamma+O(\log t)\) gives (2), in fact
with a loss \(O(\log\log k)\) in \(\log_2 m\). The numerical comparison
uses \(1054/665<\gamma<485/306\).

## 6. Evidence and limits

* [StrictFoldedConvexity.lean](../lean/StrictFoldedConvexity.lean)
  proves (7) and the quadratic size bounds for an integer list with
  the stated multiplier classes, scaling rule, recurrence, positive
  gaps and single rotation. It also checks the numerical inputs for
  (2). All nine printed roots use only standard kernel axioms.
* [FoldedGapCover.lean](../lean/FoldedGapCover.lean) proves the
  checker extraction and reciprocal Farey lemma in the kernel.
  Its concrete certificate uses native evaluation.
* [folded-gap-cover.rs](../src/bin/folded-gap-cover.rs) replays the
  integer arithmetic, computing the floors by successive small
  divisions. Its four tests include the full cover.
* The cycle-to-list reduction, count (8), logarithm bounds, use of
  the external floor in (1), and entropy argument are written. There
  is no independent review of the proof here. The result gives no
  exclusion at all periods for the entire range \(M<4m\).

Reproduce from the project root with Lean 4.33.1 and the locked Rust
dependencies.

    lean lean/StrictFoldedConvexity.lean
    cover_dir=$(mktemp -d)
    lean -o "$cover_dir/MaskResonance.olean" lean/MaskResonance.lean
    LEAN_PATH="$cover_dir" lean lean/FoldedGapCover.lean
    cargo run --release --locked --bin folded-gap-cover
    cargo test --release --locked --bin folded-gap-cover
