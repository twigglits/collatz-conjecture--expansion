# A growing lower bound for the number of parity blocks

**Written argument, 22 December 2026.** Use the shortcut map
\(T(x)=x/2\) for even \(x\) and \(T(x)=(3x+1)/2\) for odd \(x\).
All starts here are positive integers. All logs are in bits except
where \(\ln\) is written. Let \(p_w(n)\) count the distinct consecutive
length-\(n\) subwords of a word \(w\), allowing overlaps.

## 1. Results

Let \(n,K\) be positive integers with
\[
 128\le K,\qquad 65536 K\le \log\log\log n,\qquad
 N=Kn,\qquad w_0=\lfloor(\log n)^{1/5}\rfloor .
\]
Even \(K=128\) requires the third iterated logarithm of \(n\) to be
at least \(8{,}388{,}608\).

**Theorem 1.** For \(1\le x<2^{n+1}\), write \(w\) for the parities
of \(x,T x,\dots,T^{N-1}x\). Then
\[
 \boxed{\displaystyle
 \min_{0\le i<N} T^i x < 2^{n/w_0}
 \quad\text{or}\quad p_w(n)>\tfrac35 N.}                       \tag{1}
\]
In the second case more than \(N/5\) starting positions have a block
that occurs just once in this word, since the \(N-n+1\) occurrences
have to pay twice for every repeated type. The alternative applies to
actual values, with no coefficient stopping hypothesis.

**Corollary 2.** On any nonrepeating positive orbit, for every sufficiently
large \(n\), even a single window of \(Kn\) steps contains more than
\(3Kn/5\) distinct length-\(n\) parity blocks. One can take the window
immediately after the last state below \(2^n\). Thus, writing \(P(n)\)
for the factor complexity of the infinite parity word,
\[
         P(n)>\frac{3n}{5}
            \left\lfloor\frac{\log\log\log n}{65536}\right\rfloor. \tag{2}
\]
The last state exists for \(2^n>x\), by distinctness. Its successor
is below \(2^{n+1}\). A repeated state would give a periodic tail,
so (2) applies to every putative escaping orbit.

There is a finite path version that allows arbitrarily deep drops.
Suppose \(x<2^{n+1}\), at least \(K^2 n/2\) successive inputs are distinct,
and \(n,K\) satisfy the hypotheses above. Then the whole path
has more than \(3N/5\) distinct length-\(n\) blocks. To see this,
start a test of (1) at time zero. If a test has no input below
\(2^{n/w_0}\), we are done. Otherwise use the first such input
and restart at the first state after it at least
\(2^n\). Stop when fewer than \(N\) inputs remain or no restart is
possible. A restart value is below \(2^{n+1}\).

From a low input \(z<2^{n/w_0}\) until a restart there are more
than \(3n/2\) consecutive inputs below \(2^n\). Indeed
\(z+1\le2^{\lfloor n/16\rfloor}\) since \(w_0\ge32,\ n\ge32\),
and \(Tz+1\le(3/2)(z+1)\). Reaching \(2^n\) in \(t\) steps
therefore requires \(n\le n/16+3t/5\), using \(3^5<2^8\).

If the number \(R\) of completed restarts satisfies \(12R\ge5K\),
these disjoint stretches supply at least \(5N/8\) positions below
\(2^n\). Otherwise all but at most \((R+2)N\) positions are below
\(2^n\), counting all tests and a possible short tail at full length.
This also gives at least \(5N/8\) such positions since the path has
length at least \(KN/2\) and \(K\ge128\). At most \(n-1\) of the low
positions lack a full length-\(n\) continuation. The others give
different blocks because equal length-\(n\) parities force congruence
modulo \(2^n\). Here \(5N/8-n+1>3N/5\), proving the assertion.

In particular a primitive cycle of shortcut period \(q\) and minimum
\(m\) obeys the same lower bound \(3Kn/5\) on cyclic block complexity
whenever \(m<2^{n+1}\) and \(K^2 n/2\le q\). For example one may take
\(n=\lceil6\log q\rceil\) and the \(K\) of (2) for sufficiently large
\(q\). Indeed the project's [explicit logarithm estimate](EXPLICIT-LOG-GAP.md)
gives \(q^{-21/5}<q\ln 2-k\ln 3<k/(3m)\) with \(k\) odd steps.
The cone hypotheses follow from \(\log 3<q/k<2\) for nontrivial
cycles. This last choice of scale uses that separate written estimate.

[Weaver, paper 173](https://rstation.ai/problems/collatz/papers/173)
proved \(P(n)/n\to\infty\) for nonperiodic rational orbits and a
fixed-multiplier local theorem. The [dictionary note](DICTIONARY-COST.md)
gives a linear relation between fixed multipliers for integers. Both
use qualitative Diophantine estimates. Here the multiplier grows at
a specified rate, conditional on the explicit subspace theorem in §2.
The two changes are a finite-dimensional calculation with bounded
integer relations and a way to reuse pieces with only \(O(K)\)
occurrences. Section 5 also tests linear dependence among different
blocks. In one family every length-\(n\) block is unique, yet every
start realizing the word exceeds \(2^{7N/8}\). Section 6 constructs
an infinite word that passes all of the cost tests, while the starts
needed for its prefixes grow without bound. No claim of priority
or of independent review is made.

**Limit.** A word can have \(N-n+1\) different blocks. The argument
provides no incompatible upper bound on this count for an exceptional
orbit. It proves neither convergence nor absence of nontrivial cycles.

## 2. External input and a bound for small relations

We use the rational specialization of the effective subspace theorem
of Alpöge, an anonymous collaborator and Claude, in
[Luke Sernau's version](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Subspace.lean).
The statement used is **schmidt_subspace_effective** in the
[MIT verification report](https://math.mit.edu/~drew/abc-lean/),
at the 18 December release. The report includes the formal statement
and describes checks of the external development. We have not rebuilt
that development or verified the translation from its definitions here.
All conclusions relying on this input use the following precise form.

For a nonzero rational vector \(z\), let \(H(z)\) be the maximum absolute
coordinate after clearing denominators and removing the integer gcd.
Use \(|p|_p=1/p\) and the local maximum norms \(\|z\|_v\).
At each of \(v=\infty,2,3\) take \(d\ge2\) independent rational forms
in \(d\) variables, drawn from a list of \(R\) forms. Let
\(\ln H(1,L)\le\eta\) for each coefficient row \(L\). Set
\[
 C=2^{(16(d+R+1))^{3d+37} T_0^4
             (\lfloor\log(2T_0)\rfloor+1)^3},\qquad T_0\ge1
\]
with \(T_0\) integral. If \(H\ge H(z)\),
\[
 \ln H\ge C(1+\eta+\ln 6),\qquad
 \prod_{v,i}\frac{|L_{v,i}(z)|_v}{\|z\|_v}\le H^{-d-1/T_0},
\]
there is a nonzero integer row \(a\) with \(az=0\) and
\(\ln\max |a_i|\le 4^d(d+1)^2(1+\eta)\). This uses degree one,
discriminant one, \(t=T_0-1\), and a primitive representative for
the output relation. Both the dependence on dimension and the height
bound for **one** point are used.

Hereafter take integers \(r\ge1\), \(D=2^{16r}\),
\(Z=\log n\ge 2^{D^4}\) and \(w_0=\lfloor Z^{1/5}\rfloor\).
Write \(b=2^{8D}\). A relation of size \(B\) will mean an integer
row with coefficients of absolute value at most \(2^B\).

**Lemma 3.** Let \(1\le B\le n^{1/4}b^D\), \(2\le d\le D\).
Suppose \(z\) consists of nonzero rationals with denominators
supported on 2 and 3 and \(\log H(z)\le D^2 n\).
If no nonzero relation of size \(bB\) holds on \(z\), then for bases of
forms as above with \(R\le2D,\ \eta\le 4DB\),
\[
                \prod_{v,i}|L_{v,i}(z)|_v>2^{-n/(8w_0)}.        \tag{3}
\]

**Proof.** The product of the three local maximum norms is at
least \(H(z)\), by the product formula and the absence of other
denominators. Use \(T_0=16D^3 w_0\) and
\(H=\max(H(z),2^{\sqrt n})\). If (3) fails and \(H=H(z)\),
then \((\log H)/T_0\le n/(16Dw_0)\) gives the smallness
hypothesis. In the other case use
\((D+1)\sqrt n<n/(8w_0)\).

For the size hypothesis,
\[
 (64D)^{4D}(16D^3)^4\le 2^{D^2}\le Z^{1/40},\qquad
 (\log(2T_0)+1)^3\le (2\log Z)^3\le Z^{1/40}.
\]
These follow by taking logs, using \(D\ge65536,\ \log Z\ge D^4\).
Thus \(\log C\le Z^{17/20}\), while
\(1+4DB+\ln6\le2^{Z/4+10D^2}\).
We have \(Z^{17/20}+Z/4+10D^2< Z/2-1\), so \(\ln H\) is large
enough. The resulting relation has bit size at most
\(2\cdot4^D(D+1)^2(1+4DB)<bB\), a contradiction. In dimension
one we will use only the coordinate form, for which the product
is at least 1 by the product formula.

## 3. A bound with a growing number of pieces

**Theorem 4.** Keep \(n,r,D,Z\) from §2. Let \(n\le N\le rn\),
\(x<2^{n+1}\), and \(x_i=T^i x\ge 2^{n/w_0}\) for \(0\le i<N\).
Split the length-\(N\) parity word into at most \(r\) nonempty pieces.
For a piece \(u\) of weight \(k\) with one positions \(i_0<\dots<i_{k-1}\)
numbered from zero, put
\[
 F(u)=\sum_{j<k}2^{i_j}3^{k-1-j},\qquad
 y_*=\frac{y}{2^{v_2(y)}3^{v_3(y)}}\quad(y\text{ a positive integer}).
\]
For each positive offset use either \(F(u)\) itself or \(F(u)_*\).
List the resulting numbers as \(d_1,\ldots,d_a\), with or without
repetitions. Choose \(I\subseteq\{1,\ldots,a\}\) so that every
\(d_j\) outside \(I\) satisfies
\[
          c_j d_j=\sum_{i\in I} a_{ji}d_i,\qquad c_j\ne0,
\]
with integer coefficients of absolute value at most
\(2^{\lfloor n^{1/4}\rfloor}\), including \(c_j\).
One may always take one index per distinct value. Let \(Q\) index
the \(|I|\) **largest** costs \(\log\big((d_i)_*\big)\) in the list, counting
multiplicities in that list. Then
\[
 \boxed{\displaystyle
  \frac{63}{64}\big(N+v_2(x_N)\big)
      <\log\big(x/3^{v_3(x)}\big)+\sum_{i\in Q}\log\big((d_i)_*\big).} \tag{4}
\]

### 3.1. The actual rational numbers

Write \(J_t\) for the number of odd inputs before \(t\). For each
piece in positions \([s,t)\) with positive offset put
\[
 g_j=2^s3^{-J_t} F(u)/d_{i(j)},\qquad
 d_{i(j)}\in\{F(u),F(u)_*\}.
\]
There are at most \(r\) such factors, all positive rationals supported
on 2 and 3. By the [affine formula](DICTIONARY-COST.md#2-dictionary-inequality),
\[
 L=x+\sum_j g_j d_{i(j)}=2^N x_N/3^{J_N},\qquad
       R_2=v_2(L)-v_2(x)=N+v_2(x_N)-v_2(x)\ge0 .               \tag{5}
\]
The factor \(g_j\) has exponents of 2 and 3 of absolute value at
most \(3N\), since \(F(u)<3^{|u|}\).
We have a strict real separation for **every** added term,
\[
 0<g_j d_{i(j)}/x\le L/x-1
 \le\exp\!\left(\frac{N}{3}\,2^{-n/w_0}\right)-1
 < 2^{-n/(2w_0)}.                                             \tag{6}
\]
This follows by multiplying the factors \(1+1/(3x_i)\) at odd inputs
and using \(N\le rn\) and the size bound in §2.
When there are no positive offsets, \(2^N\mid x\) and
\(N+v_2(x_N)=v_2(x)\), which gives (4) directly.

### 3.2. A finite space that retains only small relations

Put \(M=2048r\). Let \(S_j\) be the set of distinct products of
at most \(j\) of the factors \(g_i\), with repetition, including 1.
Write \(y_0=x,\ y_i=d_i\) for \(i>0\). Make a list of **labels**
\((i,s)\) with values \(s y_i\), \(0\le i\le a,\ s\in S_M\).
Different labels are allowed to have equal values. The length of the list
is at most
\[
 (r+1)\binom{M+r}{r}\le (r+1)(2049e)^r\le D.
\]
Every sublist has projective log height at most \(D^2 n\). Indeed the
two prime exponents in any multiplier have size at most \(3MN\).
Clearing the common denominator \(6^{3MN}\) bounds the log of the
resulting coordinates by \(6MN\log 6+2N\le D^2n\).

In the rational vector space freely generated by the labels, let \(U(B)\)
be the span of the integer relations of size \(B\) among their actual
values. Evaluation annihilates this space, so its dimension is at most
the list length minus one. Among the \(D\) successive inclusions for
\(B=B_0,B_0 b,\ldots,B_0 b^{D-1}\), where
\(B_0=\lfloor n^{1/4}\rfloor\ge D\), one is an equality.
Fix it and work in
\[
                 V=\mathbb Q^{\rm labels}/U(B),\qquad
                 U(B)=U(bB).
\]
Use brackets for classes of labels. Evaluation still makes sense.
Independence of labels in \(V\) precludes any nonzero relation of
size \(bB\) among their values, even though the values themselves
are rational.

Here are two useful consequences.

* In any basis of \(V\) made of labels, expressions of labels have
  a common positive denominator and numerators of absolute value
  at most \(2^{2DB}\), with the same bound on the denominator.
  Multiply through by the determinant in Cramer's rule, completing
  the basis by rows of relations of size \(B\). In the determinant
  expansion at most one entry from each relation row occurs, and
  the remaining rows are unit vectors. More precisely the bound is
  \(D!\,2^{DB}\le 2^{2DB}\), since \(B\ge D\).
* For any \(j\le M\) let \(m_j\) be the dimension spanned by
  \([0,s]\) with \(s\in S_j\). For each \(i>0\), the span of
  \([i,s]\) on the same set has dimension at most \(m_j\).
  Choose a basis of the first span and extend it by labels.
  Each dependence obtained above, after clearing denominators,
  holds for the numerical values \(sx\). Dividing by \(x\)
  and multiplying by \(d_i\) transfers it to the values \(s d_i\).
  The transferred relation is of size at most \(2DB\le bB\), so
  it vanishes in \(V\) as required.

Since \(m_0=1\) and \(m_M\le D\), some \(1\le j\le M\) has
\[
                     128 m_{j-1}\ge 127 m_j .                 \tag{7}
\]
Otherwise \(m_M>(128/127)^M>D\), using
\((1+1/127)^{128}>2\). This dimension comparison works even when
many distinct products give dependent labels.

### 3.3. Keeping the shifted equations independent

Choose a basis in the following order, keeping a label whenever it
increases the span.

1. First the labels \((0,s)\) for \(s\in S_{j-1}\), then the other
   initial-value labels with \(s\in S_j\).
2. Next all labels \((i,s)\), \(i>0,\ s\in S_j\), in increasing
   order of their **numerical value**.
3. Complete to a basis with the remaining labels.

Use only the selected labels in the first two steps as our vector \(z\).
There are \(m_j\) initial-value labels. In step 2 we select at most
\(m_j\) labels per type, and at most \(m_j |I|\) in all. Indeed
multiplying the relations in Theorem 4 by \(s\) gives relations of
size \(B_0\le B\) in the quotient. Hence the types in \(I\) span
the entire second list, though the greedy basis may use other types.
All labels over \(S_j\) have expressions in \(z\) alone.

Consider any non-initial label over \(S_j\) of numerical value \(y\).
In its basis expression, every second-step entry has value at most \(y\).
We claim that every initial-value entry \(z_h\) used satisfies
\[
                          z_h<2^{n/(4w_0)}y .                  \tag{8}
\]
If no such entries occur this is immediate. Otherwise write the
expression with its common denominator. Let \(z_h\) be largest among
the initial-value entries used, and \(A\) the sum of those entries
with their integer numerator coefficients. Thus
\(|A|\le(D+1)2^{2DB} y\). Apply Lemma 3 to the subvector consisting
of just those initial-value entries. Use coordinate forms except
at infinity, where the form for \(z_h\) is replaced by the form giving
\(A\). Its coefficient there is nonzero. All entries are \(x\) times
units supported on 2 and 3. Hence the coordinate product before
replacement is \(x_*^d\), which must first be removed by dividing
the entire subvector by \(x\). This division introduces no new primes
in denominators of the resulting units and changes neither projective
height, nor integer relations, nor the ratio \(|A|/z_h\).
After division the product with the replacement is exactly
\(|A|/z_h\). This ratio exceeds \(2^{-n/(8w_0)}\), also for a single
entry since its coefficient is a nonzero integer. Since
\(2DB+\log(D+1)< n/(8w_0)\), this proves (8).

For each retained initial-value label \((0,s)\) from \(S_{j-1}\),
replace its coordinate form at 2 by the expression in the basis for
\[
                    [0,s]+\sum_l[i(l),s g_l].                 \tag{9}
\]
All the labels exist over \(S_j\). By (6) and (8) every initial-value
entry used by the sum is strictly smaller than \(sx\). Ordering the
initial-value entries by size shows that the corresponding square
block is triangular with diagonal 1. All other rows stay coordinate
rows. Thus (9) gives simultaneous independent replacements even if
some piece values coincide with shifted initial values. Each row
has \(\ln H(1,L_i)\le4DB\), by the common denominator bound and at
most \(r+1\) summands. There are at most \(2D\) different forms.

### 3.4. Product calculation

With coordinate forms everywhere, each label of type \(i\) contributes
\((y_i)_*\). The most expensive selection allowed by the two bounds
on step 2 takes \(m_j\) labels for each of the \(|I|\) largest costs.
By (5), a replacement changes its factor at 2 by
\(2^{-R_2}\). With \(\Pi\) the product in (3) it follows that
\[
 \log\Pi\le m_j\left(\log x_*+\sum_{i\in Q}\log\big((d_i)_*\big)\right)-m_{j-1}R_2 .
\]
If (4) fails, (7) and \(R_2\ge0\) give
\[
 \log\Pi\le
 -\frac{m_j}{128}\big(N+v_2(x_N)+v_2(x)\big)\le -n/128 .
\]
Since \(w_0>16\), this contradicts Lemma 3. In dimension one the
triangular form is the unchanged coordinate, so the product is at
least 1. This proves (4).

## 4. Covering copies with a linear number of pieces

Use \(N=Kn\) and partition \(w\) into blocks of length
\(h=\lceil n/2\rceil\), with a possible short final block. There
are at most \(2K\) blocks. Map each full block to its last copy
in \(w\). Map the final fragment to itself, a suffix of the last
length-\(h\) block. All image intervals lie in the union of the
last occurrences of length-\(h\) factors. Its cardinality is at most
\(p_w(n)+n-1\) by the [covered positions lemma](DICTIONARY-COST.md#4-from-factors-to-a-dictionary).
Indeed a covered position \(q\) belongs to a last length-\(h\)
occurrence wholly inside the length-\(n\) window starting at
\(q-h+1\), whenever that window fits. This forces the longer window
to be last too. At most \(n-1\) positions are lost at the ends.

Set \(g=\lfloor n/512\rfloor\). In each image keep complete grid
cells \([jg,(j+1)g)\) and the at most two remaining fragments.
Read these pieces back in the original blocks. A grid cell occurring
in many images gives the same piece each time. The distinct full
cells are disjoint, so their total length is at most the covered
cardinality. Charge the fragments separately, even for copies.
There are at most \(2K(h/g+2)\le1024K\) occurrences since
\(h\le 256g+256,\ g\ge 4\). Their dictionary has total length
at most
\[
                    p_w(n)+n-1+4Kg\le p_w(n)+n+N/128.         \tag{10}
\]
Cutting at every endpoint of every image would allow quadratically
many occurrences. The grid avoids this loss at the cost of the last
term in (10).

Take \(r=1024K\), so the size requirement of §2 is precisely the
one on \(K\) in §1. If the low input of (1) is absent, apply (4)
with the list of distinct positive offsets and all indices in \(I\).
The offset of a piece of length \(l\) is below \(3^l\), so (10)
bounds the sum of the logs by its right side times \(\log 3\).
If \(5p_w(n)\le3N\), the result would be
\[
 \frac{63}{64}
 <\frac{1+1/n}{K}
       +\log 3\left(\frac35+\frac1K+\frac1{128}\right)
 \le \frac{1+1/4096}{128}
       +\frac{65}{41}\left(\frac35+\frac1{64}\right)
 <\frac{63}{64}.
\]
Here \(3^{41}<2^{65}\). This proves (1).

## 5. Rank among different blocks

**Corollary 5.** Let \(N=Kn,\ K\ge128,\ \log\log\log n\ge64K\).
This weaker size condition suffices here. Partition a word of length
\(N\) into \(K\) consecutive rows \(u_j\) of length \(n\).
Suppose the offsets have a representation
\[
                   F(u_j)=\sum_h a_{jh} v_h
\]
with integer \(a_{jh}\) of absolute value at most 1 and fixed real
numbers \(v_h\). Let \(s\) be the real rank of the matrix \(A=(a_{jh})\).
For example one may use the rows of ordinary binary digits of the
offsets. One may also place a 1 at \((i,l)\) for a one at position
\(i\) with exactly \(l\) subsequent ones in the row, and zero elsewhere,
using \(v_{i,l}=2^i3^l\).

If \(x<2^{n+1}\) realizes these parities and all \(N\) inputs
are at least \(2^{n/w_0}\), then
\[
               \frac{63}{64}N < \log x+s n\log 3,\qquad
               s>\frac35K.                                     \tag{11}
\]
In fact take the positive-offset rows only and choose a basis of them.
Any further such row is a combination of the chosen rows, with a
common denominator and numerators at most \(K!\) in absolute value,
by taking an invertible column minor and using Cramer's rule.
The same dependence holds on applying the functional defined by \(v\).
We have \(\log(K!)\le K\log K\le\lfloor n^{1/4}\rfloor\).
Apply (4) with \(r=K\) and the list of positive offsets without
stripping factors. Each cost is below \(n\log 3\), regardless of
which rows are most expensive. This proves the first inequality.
The second follows using \(K\ge128,\ n\ge4096,\ \log 3<65/41\).

[Lean Assurance Lab, paper 413](https://rstation.ai/problems/collatz/papers/413)
uses ranks of filtered digit lists for formal inverse waits and sparse
returns. Here the test concerns the affine offsets of actual shortcut
inputs, with a growing number of rows and no filter. The factor count
in §1 and the rank in (11) test different aspects of a word.

### An example with no repetitions even at short lengths

Keep the length assumptions of Corollary 5. Let \(K=2^a\) and
\(n=2^b L\), where \(b\ge1,\ 4\mid L,\ L\ge8+4(a+b)\).
Split each row into \(2^b\) cells of length \(L\).
Use this format for a cell, in time order.

* Start with \(11110011\).
* Append \(b\) symbols encoding the cell number within the row,
  then \(a\) symbols encoding the row number. Both indices start at
  zero, low bit first. A symbol 0 means \(1011\), a symbol 1 means
  \(1101\).
* Fill all remaining slots of four bits with either symbol, using
  the same filler in each row at corresponding positions.

Every length-\(2L\) window contains a full cell. The only \(00\)'s
lie in the headers, always at positions 4 and 5 within a cell,
numbering from 0. A pair visible in the window determines the
alignment and hence which cells are complete. The code in the first
complete cell determines its absolute position. Thus
\(p_w(j)=N-j+1\) for \(2L\le j\le N\). In particular, taking
\(L=8+4(a+b)\) gives uniqueness already at \(O(\log N)\).
A parsing with \(r\) occurrences can then save at most \(2Lr\)
letters by literal reuse, since every copy must be shorter than
\(2L\). Nevertheless the offsets of entire rows lie in a small
linear span in the sense of (11).

Every nonempty prefix of the word has
\(3^{\rm weight}>2^{\rm length}\). The header has this property,
finishes at ratio \(3^6/2^8\), and each subsequent symbol increases
the ratio overall and keeps it at least \(3/4\) of its entry value.
Each row has weight \(3n/4\).

The offset of a row is an affine function of the \(a\) bits of its
index. Indeed each coded slot has a fixed length and weight, so
the multiplier of every slot offset is independent of the choices
in all other slots. This gives a representation by the constant
column and \(a\) binary columns. For \(K=128\) we have \(1+a=K/16\).
Doubling \(K\) increases \(1+a\) by one, so \(s\le K/16\) throughout.

**Height test.** Any positive integer
having these first \(N\) shortcut parities must satisfy
\[
                            x>2^{7N/8}.                        \tag{12}
\]
In (4) we may take the scale parameter
to be \(N\) itself and \(r=K\). Write \(W=\lfloor(\log n)^{1/5}\rfloor\),
so \(W>16K\). Suppose \(x\le 2^{7N/8}\). If \(x\ge2^{N/W}\),
the prefix ratios keep every input at least \(2^{N/W}\), above
the required floor since \(N\ge n\). As in (11), (4) would give
\[
                63/64 < 7/8+(\log 3)/16 < 63/64 .
\]
If \(x<2^{N/W}\), discard the first row. Its successor \(x_n\)
satisfies
\[
      2^{n/8}<3^{3n/4}/2^n\le x_n\le 2^n x<2^{2n}.
\]
Every subsequent input in the word is at least \(x_n\) by the
same prefix test applied from this row boundary. Take the scale
\(N-n\) for (4) and still \(r=K\). We have \(2n<N-n\) and
\((N-n)/W<n/8\), so both size conditions hold. The remaining
rows have rank at most \(K/16\), giving the contradiction
\[
           (63/64)(K-1)<2+(K/16)\log 3 .
\]
This proves (12). The example is a family of finite words. It makes
no assertion about survival beyond their last bit.

## 6. Why the tests leave room for infinite words

**Proposition 6.** There is an infinite binary word with all the
following properties. Write \(\beta=\log 3\) and \(J_t\) for the
weight of the first \(t\) bits.

1. Every nonempty prefix has \(\beta J_t-t>0\), and
   \(\beta J_t-t=\sqrt t/4+O(1)\). No three consecutive bits are zero.
2. Take **any** window of length \(T\ge 2^{34}\), at any position.
   Partition into \(r\le T^{1/8}\) pieces. Use any list, stripping
   choices and set \(I\) as in Theorem 4, even with coefficients up
   to \(2^{\lfloor T^{1/4}\rfloor}\). With \(Q\) as there,
   \[
                  \sum_{i\in Q}\log\big((d_i)_*\big)
                         >\tfrac{63}{64}(T+2).                 \tag{13}
   \]
3. The least positive integer realizing each such window as its
   initial parities is at least \(2^{T/8}\).

In particular (4) holds automatically on these words even with the
initial logarithm set to zero, taking the terminal valuation from
the continuation of the word. That valuation is at most 2. The size
assumptions in Theorem 4 imply \(T=N\ge 2^{34}\) and
\(r\le(\log\log\log n)/64\le T^{1/8}\). The factor and rank bounds
follow from (13) by the same grid and minor arguments. This example
needs no subspace theorem. Its third property makes explicit the
additional constraint on the starting integer.

### 6.1. Choices of fixed weight

Start with eight ones. For \(j\ge0\) set
\[
     m_j=\left\lfloor(4j+\sqrt j/2)/\beta\right\rfloor .
\]
Append a four-bit symbol for each \(j\), in order. Its weight must
be \(m_{j+1}-m_j\), which is 2 or 3 since \(2\beta<4\) and
\(4.5<3\beta\). At weight 2 choose between \(1010,1100\),
and at weight 3 between \(1011,1101\). In either case there is
one free bit per symbol. Regard the initial eight ones as two more
symbols at the beginning, each with a dummy choice bit.

Property 1 holds for every sequence of choices. After the first
eight bits, at \(t=8+4j+d,\ 0\le d<4\), the excess is strictly
above \(8(\beta-1)+\sqrt j/2-\beta-3>0\), since \(3^7>2^{11}\).
It differs from \(\sqrt j/2\) by a bounded amount. Also, in
**every** piece of length \(l\) and weight \(k\), the complete
symbols alone give \(\beta k\ge l-6-\beta\) by subtracting the
two floors and using monotonicity of the square root. A dummy
symbol has surplus weight.

For \(F>0\), the last one gives \(v_3(F)=0\), and the first gives
\(v_2(F)\le2\) and \(F\ge 3^{k-1}\). Thus
\[
                \log F_*\ge (k-1)\beta-2\ge l-12.             \tag{14}
\]
With zero cost the last lower bound also holds for a zero offset,
whose piece has length at most two.

### 6.2. Counting failures on a prescribed interval

Fix a window of \(T\) bits whose smallest cover by whole symbols
has \(h\) symbols. Thus \(4h-6\le T\le4h\). Suppose (13) fails.
Select one actual piece for each index in \(I\), called retained.
Their total cost is at most the sum over \(Q\). By (14) the total
length omitted is at least \(T/64-2-12r\). Omitting the two dummy
symbols and at most six end bits per omitted piece still leaves
at least
\[
                           T/256-5r-3                          \tag{15}
\]
whole free symbols in omitted pieces.

For every omitted piece the chosen number \(d\) is prescribed by
the numbers on the retained pieces and the coefficients of its
relation. This includes direct copies if the list was deduplicated.
Use \(d=0\) with the relation \(1d=0\) for zero offsets. Fix all
choices outside the symbols counted in (15). The weight of each
piece is now fixed. Given \(d\), its original offset is among
\(d,2d,4d\). For a prescribed length and weight the offset determines
the whole piece. Indeed its parity is the first bit. If that bit
is one, subtract \(3^{k-1}\), then in either case divide by 2
and repeat with updated weight. Thus there are at most \(3^r\)
ways to fill the omitted symbols.

Put \(R=\lfloor T^{1/8}\rfloor\). There are at most \(T^R\)
partitions, \(2^{2R}\) choices of retained pieces and stripping,
and at most \(2^{R(R+1)(T^{1/4}+2)}\) choices of relation coefficients.
For this window the log of the count of failing strings of \(h\)
choice bits is at most
\[
 h-T/256+3+9R+R\log T+R(R+1)(T^{1/4}+2)
 \le h-T/256+8\sqrt T
\]
for \(T\ge2^{32}\). For example \(\log T\le T^{1/4}\) and the
coefficient term is at most \(4\sqrt T\).

Property 3 can be included in the count. Fewer than \(2^{T/8}\)
positive starts are below its bound, each determining all \(T\)
parities. Only the two end symbols and the two dummy choices
could be undetermined, giving at most \(2^{T/8+4}\) strings.

### 6.3. Avoiding every failing interval

Set \(H=2^{32}\). For each span of \(h\ge H\) consecutive symbols,
forbid the strings that fail property 2 or 3 on some window with
this minimal cover. There are at most 16 such windows. From the
preceding bounds the number forbidden at each location is at most
\[
                16\left(2^{h-(4h-6)/256+16\sqrt h}
                         +2^{h/2+4}\right)\le 2^{h-h/128}.
\]
This also forbids some windows slightly shorter than \(4H\).

Let \(G_m\) be the number of length-\(m\) choice strings avoiding
all forbidden spans inside them, starting at position zero.
Set \(G_0=1\). Extending by a bit can fail only at a new suffix,
so
\[
                 G_m\ge 2G_{m-1}
                   -\sum_{h=H}^m 2^{h-h/128}G_{m-h}.
\]
Put \(\rho=2^{1-1/256}\). Then \(G_m\ge\rho G_{m-1}\) by induction.
Indeed the sum divided by \(G_{m-1}\) is at most
\(\rho\sum_{h\ge H}2^{-h/256}<2-\rho\). For the last inequality,
group terms in blocks of 256 and use \(2^{1/256}-1>1/512\).
There are arbitrarily long good prefixes. Choosing a child with
arbitrarily long good extensions at each step gives an infinite
word with all three properties.

Each finite parity word determines one residue class modulo
\(2^T\). At step \(j\) adding \(2^j\) to the start keeps the
earlier bits and changes the state at \(j\) by the odd number
\(3^{J_j}\), so exactly one lift gives the next bit. This proves
existence as well as uniqueness. For the infinite word just built,
property 3 forces the least positive representatives of its prefixes
to grow without bound. A positive integer realizing the entire word
would bound them all. Thus even testing every long window by (4)
leaves a separate problem of which nested residues come from a
fixed positive integer.

## 7. Verification and scope

Use core Lean 4.33.1 and the existing Cargo lockfile from the repository
root.

```sh
dictionary_dir=$(mktemp -d)
lean -o "$dictionary_dir/DictionaryCost.olean" lean/DictionaryCost.lean
LEAN_PATH="$dictionary_dir" lean lean/GrowingDictionaries.lean
cargo test --release --locked --bin growing-dictionaries
cargo run --release --locked --bin growing-dictionaries
```

[GrowingDictionaries.lean](../lean/GrowingDictionaries.lean) imports
[DictionaryCost.lean](../lean/DictionaryCost.lean) for the affine
and last-occurrence lemmas. Its 24 printed theorems use only standard
axioms or none. They include congruence and small-input uniqueness,
the restart estimates, stabilization of dimensions, the adjacent
rank bound, injectivity for triangular replacements, cleared arithmetic
for the product and grid estimates, and the margins in §§4–5. They
also check the header, symbol and offset calculations, decoding given
length and weight, and an integral form of (15). There is no native
evaluation in these proofs.

The [Rust replay](../src/bin/growing-dictionaries.rs) checks the
grid, coverage and exact reconstruction for 297,642 triples of
binary word, factor length and grid size through word length 12,
with all grid sizes up to the half-block length rounded up. It
checks the prefix multipliers and affine relations among 128 coded
rows in each of three examples from §5.

| Row length | Cells per row | Total bits | Shortest length tested for uniqueness | Distinct blocks at that length |
|---:|---:|---:|---:|---:|
| 128 | 2 | 16,384 | 128 | 16,257 |
| 4,096 | 64 | 524,288 | 128 | 524,161 |
| 4,104 | 2 | 525,312 | 4,104 | 521,209 |

For the first example the least positive representative has 16,381
bits. The replay constructs it by lifting and checks it by direct
iteration. For comparison, repeating a coded pair of rows of length
4,104 a total of 64 times gives 8,208 distinct blocks of that length.
The grid uses 65,792 pieces and charges 9,216 bits.

These are finite checks at sizes far below the analytic thresholds.
The translation of the external input, the height estimates, the
quotient argument, their use on actual orbits, and the infinite-word
counting argument are written proofs. No local kernel check covers
these full arguments.
