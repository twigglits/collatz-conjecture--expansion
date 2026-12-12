# Four blocks of odd iterates in a fixed range

**Written result, 12 December 2026.** Put \(C=81/16=5.0625\). There
are absolute \(m_0,\delta>0\) such that every segment of \(n\) distinct
consecutive odd Collatz iterates satisfies
\[
 x_i\ge m\ge m_0,\quad n\ge m^{199/400}
 \quad\Longrightarrow\quad
               \#\{i:x_i>Cm\}\ge\delta n.                     \tag{1}
\]
Here \(199/400=0.4975\). In particular a nontrivial primitive cycle of
minimum \(m\) and \(k\) odd steps with \(k\ge m^{199/400}\) must spend
a positive fraction of its odd steps above \(5.0625m\), for large \(m\).
For a segment entirely in \([m,4m]\) the upper bound on the length
improves to \(m^{0.434}\) for sufficiently large \(m\).

The threshold is ineffective because of the \(p\)-adic subspace theorem.
No finite convergence computation is used. These results allow shorter
excursions, cycles outside the stated range and unbounded paths.

Section 7 gives numerical lower bounds on the fractions above
\(3m\) and \(3.116m\) for shorter segments, and an application to
cycles using an additional external logarithm estimate.

## 1. Counting starts

We prove a local estimate. Let \(X\to\infty\) be integral, \(m\ge X\),
and take **any** interval of \(X\) consecutive integers. Put
\[
 L=\lceil(\log_3 X)/3\rceil,\qquad N=4L,\qquad
 \gamma=\log_2 3.
\]
Count odd starts in the interval such that \(x_0\in[m,Cm]\),
all \(x_i\ge m\) through \(i=N\), and at most \(o(N)\) of these
\(N+1\) values exceed \(Cm\). Along any sequence with such an exceptional
budget the count is at most
\[
                        X^{0.4974+o(1)}.                    \tag{2}
\]
For \(C=4\) the same proof gives \(X^{0.4335+o(1)}\).
Each start contributes one word. The argument does not assume the
word fits a cycle, or that the values are distinct.

To see why this suffices, if (1) fails take a sequence with \(m\to\infty\)
and exceptional proportion tending to zero. Use \(X=\lfloor m\rfloor\).
Consider all \(n-N\) possible starts of overlapping windows. Their mean
exceptional proportion tends to zero by double counting, since \(N=o(n)\).
All but \(o(n)\) windows then have exceptional proportion tending uniformly
to zero, by Markov's inequality with a threshold tending slowly to zero.
We can omit the \(o(n)\) exceptional starts as well. Distinctness gives
\((1-o(1))n\) different admissible starts in \([m,Cm]\), covered by a
bounded number of intervals of length \(X\). This contradicts (2).
The same argument gives the stated bound in the narrower range.

The method uses the high digits and separation estimate of
[Survivor Energy, §§2–3](SURVIVOR-ENERGY.md#2-cutting-the-word-and-retaining-all-carries).
Here four signed offsets can be counted **in base three** from the
allowed heights in one rotation. This gives a smaller energy than a
bound from unrestricted parity bits.

## 2. Folding and the clocks

Set
\[
 a_i=\lfloor\log_2(x_i/m)\rfloor,\quad
 c_i=2^{2-a_i},\quad Y_i=c_i x_i,\quad v_i=\log_2(Y_i/(4m)).
\]
As in [Narrow Trajectories, §1](NARROW-TRAJECTORIES.md#1-a-sequence-of-putative-counterexamples),
\[
 \begin{split}
 2^{b_i}Y_{i+1}&=3Y_i+c_i,\qquad b_i=h_i+a_{i+1}-a_i\in\{1,2\},\\
 v_{i+1}&=v_i+\gamma+\log_2(1+1/(3x_i))-b_i,\qquad
 c_i\le 2^{b_i-1}c_{i+1}.
 \end{split}                                                \tag{3}
\]
In particular \(a_{i+1}\le a_i+1\) and with
\(B_j=\sum_{i<j}b_i\), \(B_j-B_i=\gamma(j-i)+O(1)\) uniformly for
\(0\le i\le j\le N\). A nonexceptional multiplier belongs to
\(\{1,2,4\}\). A 1 requires \(v_i\le\log_2(C/4)\).

Let \(u_i=\{v_0+i\gamma\}\) be the unperturbed phase. The true phase
is within \(O(N/m)\) in circular distance. Define
\[
        p=2-\gamma,\qquad s=2\gamma-3,\qquad d=p-2s.
\]
Thus \(0<d<s,\ 1-2p=s,\ \log_2(81/64)=2s\). Away from the cuts
\(0,p,2s\) the ideal clock is 1 on \([0,p)\), 2 elsewhere, and
a 1 as multiplier requires \(u_i<2s\). For \(C=4\) the cut for a
multiplier 1 is at 0 and all ordinary multipliers away from that
cut are 2 or 4.

We may fix the ideal layout, the actual clocks, the exceptional positions
and their multipliers, and the starting and terminal heights, at a total
cost \(2^{o(N)}\) counting choices. The details are as follows.

* The \(O(N)\) translates of the finitely many cuts in the ideal rotation
  split \(v_0\) into \(O(N)\) intervals and points. Include also any
  endpoints used in §3. Irrational rotation visits a shrinking
  neighbourhood of these cuts at most \(o(N)\) times, uniformly in
  the initial phase. For example, in each fixed block of \(J\) steps
  the \(J\) points have a positive minimum circular separation, so for
  large \(X\) each such neighbourhood meets at most one point per block.
  Let \(J\to\infty\). Mark these uncertain positions as well.
* Choosing \(o(N)\) marked or exceptional places costs \(2^{o(N)}\)
  by the binomial bound. Their actual clocks cost one bit each. On
  any run of \(r\) exceptional places the preceding height is at
  most 2 since the start is ordinary. Encode the nonnegative integers
  \(a_i+1-a_{i+1}\) leading into and through the run. Their sum is at
  most \(r+2\) by telescoping, so unary coding costs \(O(r)\) bits.
  This also gives \(e=\max(0,a_N-2)=o(N)\). Nonexceptional, uncertain
  heights cost at most two bits each.
* We will partition the four length-\(L\) blocks into groups of bounded
  length. Freeze every multiplier in any group containing a mark or
  exception and in the bounded end fragments. This still costs
  \(2^{o(N)}\). All other digits will be free subject only to their
  local restrictions. Dropping constraints between groups enlarges
  the count.

## 3. The two groups

Partition the ideal clock sequence into pairs \((1,2)\) and single
2's. Every 1 is followed by a 2. The paired 2's occur on
\([1-p,1)\), so singleton 2's occur on \([p,1-p)=[p,p+s)\).
A singleton at phase \(p+q\) has \(0\le q<s\). Its next phase is
\(q\), and each pair advances the phase of its first member by \(s\).
Thus the two following pairs start at \(q,q+s\), both below \(2s\).
A third pair occurs exactly when \(q<d\) and then starts at \(q+2s\).
The next singleton has parameter \(q-d\bmod s\). These facts also
follow from \(2s<p<3s\).

For \(C=81/16\), group the singleton with all its following pairs up
to the next singleton. Call the seven-position group \(A\) and the
five-position group \(B\). Both start with clocks \(2,1,2,1,2\).
For their first five multipliers \((a,b,c,f,g)\) allow
\[
 \begin{gathered}
 a,c,g\in\{2,4\},\quad b,f\in\{1,2,4\},\\
                 a\le2b,\quad b\le c,\quad c\le2f,\quad f\le g .
 \end{gathered}                                             \tag{4}
\]
There are 30 choices. In \(A\) append an ordinary pair chosen from
\((2,2),(2,4),(4,4)\). In fact neither second position of a pair,
nor a singleton, nor the start of the third pair is eligible for
multiplier 1. These rules follow from (3). Uniform equidistribution of
irrational rotation gives \(sL+o(L)\) groups and \(dL+o(L)\) letters
\(A\) in a block of length \(L\). Uniformity in the starting phase
follows by summing each nonconstant exponential as a geometric series
and approximating interval indicators from above and below.

Place successive groups in windows of 48, discarding only bounded
fragments at the block ends. Freeze an entire window if a constituent
group was marked. Thus the number of frozen positions remains \(o(N)\).
Each window belongs to a finite list of 49 words. Indeed \(A\) occurs
at normalized phase in \([0,\rho)\) under rotation by \(-\rho\), where
\[
 \rho=d/s,\qquad 23/52<\rho<50/113 .
\]
The bracket follows from \(1054/665<\gamma<485/306\). The cuts of
a length-48 word are \(\{j\rho\}\), \(0\le j\le48\). Their ordering
is the same at \(50/113\), since no multiple of order 1 through 48
crosses an integer in the bracket. The half-open convention gives the
word immediately to the right of each cut. Consequently take for each
\(j=0,\ldots,48\) the word with \(A\) at positions
\[
              [50(j-i)]_{113}<50,\qquad 0\le i<48,         \tag{5}
\]
where brackets denote least residues.

## 4. The signed count for a window

The raw offset of a word of multipliers with its clocks is
\[
            F(w)=\sum_{i=0}^{l-1} 3^{l-1-i}2^{B_i}c_i,      \tag{6}
\]
with \(B_0=0\) local to the word. For example, the five-position
part of (4) has offset \(81a+108b+72c+96f+64g\), total clock 8.
The last ordinary pair of \(A\) contributes one of \(10,14,20\) as
its own offset and has clock 3.

For a window of \(l\) positions let \(E\) count ordered quadruples
with \(F_1+F_2-F_3-F_4\equiv0\bmod 3^l\). The same count with **any**
prescribed target is at most \(E\), by Cauchy–Schwarz on the array
of pair-sum frequencies modulo \(3^l\) and its translate.

**Finite calculation.** For every word in (5) with \(a\) groups \(A\),
\[
                          E<2^{585}15^a .                  \tag{7}
\]
Read a window from right to left with an integer carry. Begin at 0
with count 1. After reading a suffix of length \(h\), the carry \(u\)
means the signed offset of that suffix equals \(3^h u\). Prepend a
piece of length \(l'\), total clock \(b'\), and signed offset \(D\).
Use the transition
\[
                    u\longmapsto (D+2^{b'}u)/3^{l'}
\]
only when the result is integral, multiplying by the multiplicity of
\(D\). This is exactly (6) for concatenation. A suffix failing its
divisibility test could never be repaired on the left, because earlier
terms are divisible by \(3^h\) and the suffix coefficient is a power
of 2. Sum over **all** final carries. Lean evaluates (7) using the
five-position piece and an optional ordinary pair. Rust computes the
signed histogram from pairs of sums of entire groups. The largest
ratio to the bound in (7) rounds up to 965,470 parts per million,
at cut 9.

For a full length-\(L\) block, omit all frozen terms from (6), regarding
their contribution separately. Write \(F\) for the remaining integer
offset and retain the actual clock positions. For any prescribed
integer \(\Delta\), the number of ordered quadruples satisfying
\(F_1+F_2-F_3-F_4=\Delta\) is at most
\[
        2^{(\theta+o(1))L},\qquad
        \theta=\frac{585}{48}s+d\log_2 15.                 \tag{8}
\]
Indeed work from right to left. Once all terms on the right are fixed,
a window of \(l\) positions faces one prescribed residue modulo \(3^l\)
after removing the common power of 3 from earlier terms and inverting
its power of 2. If divisibility fails there are no choices. Thus (7)
multiplies across windows, by the group frequencies in §3. Frozen
places have only one choice.

For \(C=4\), use the individual singleton and pair pieces instead of
48-group windows. A singleton has two choices distinct modulo 3, so
the corresponding quadruple count is 6. For a pair the offsets
\(10,14,20\) have pair sums with distinct unordered types modulo 9,
so the count is 15. There are \(pL+o(L)\) pairs and \(sL+o(L)\)
singletons. In this case use
\[
                       \theta=p\log_2 15+s\log_2 6.        \tag{9}
\]

## 5. Projecting onto the high binary digits

Use the four consecutive blocks of length \(L\) after the choices
in §2. The terminal value \(2^eY_N\) is integral and every
\(2^{B_i}c_i\) is an integer, since \(a_i=a_0+B_i-\sum_{j<i}h_j\)
and \(a_0\le2\). Therefore
\[
 A=B_N-e=4\gamma L-o(L)+O(1),\qquad
 Y_0\equiv-\sum_{i<N}2^{B_i}c_i/3^{i+1}\pmod{2^A}.          \tag{10}
\]
Here division by odd integers takes place in the residue ring. An
individual frozen term may have a dyadic multiplier, but its power of
2 has already cleared the denominator in (10).

Set \(K=\lceil\log_2(4X)\rceil+8,\ M=2^{A-K}=2^{\gamma L+o(L)}\).
For large \(X\) we have \(B_{3L}\le K<A\). For a block
\(j=0,1,2,3\), use its variable offset \(F\) from §4 and put
\[
 P=3^{(j+1)L},\qquad R=2^{A-B_{jL}},\qquad
 u=[-F/P]_R,\qquad r=\lfloor u/(R/M)\rfloor.                \tag{11}
\]
Here \(R/M\) is an integer power of 2, possibly 1. The variable
contribution in (10) is \(2^{B_{jL}}u\), so \(r\) is its high
digit above the low \(K\) bits. The frozen terms give one fixed
residue. The sum of the four high digits modulo \(M\) must belong
to a set of bounded size. Indeed \(Y_0=c_0x_0\) lies in an interval
of width at most \(4X<2^K\), so its high digit has at most two
values, and at most four units of carry come from the five low
remainders. Also a given quadruple of block words determines at most
one start, by (10) and the width bound.

Let \(f_j(r)\) count the block choices giving digit \(r\).
We claim that the number of quadruples from one block with
\(r_1+r_2=r_3+r_4\bmod M\) is at most \(2^{(\theta+o(1))L}\).
Write \(\Delta=F_1+F_2-F_3-F_4\). Cancellation of the high digits
leaves a signed difference \(v\) of the low remainders with
\[
           |v|<4R/M,\qquad \Delta+Pv\equiv0\pmod R.
\]
There are \(2^{o(L)}\) possible \(\Delta\)'s. To spell out the
separation step, \(F=O(L3^L)\) by (3), since a multiplier retained
in \(F\) is at most 4 and the clock sum on every subinterval is
\(\gamma\) times its length plus \(O(1)\). For two tuples with
different \(\Delta,\Delta'\), put
\(U=P(v-v')\) and \(V=U+\Delta-\Delta'\).
If \(U=0\) or \(V=0\), the nonzero difference has absolute value at
least \(\min(P,R)\ge 2^{\gamma L-o(L)}\). Otherwise
\[
 |U|\,|V-U|\,|UV|_2\,|UV|_3
                     \le 8|\Delta-\Delta'|/M.               \tag{12}
\]
Indeed \(P\mid U,\ R\mid V\) and these are powers of 3 and 2.
All heights are at most \(2^{O(L)}\). The
[\(p\)-adic subspace theorem](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6)
applied to the two forms \(U,V-U\) at infinity and \(U,V\) at 2 and 3
therefore excludes \(|\Delta-\Delta'|\le 2^{(\gamma-\varepsilon)L}\)
for every fixed \(\varepsilon>0\) and all sufficiently large \(L\).
As in [Three-Block Survivors, §2](THREE-BLOCK-SURVIVORS.md#2-how-many-words-can-give-one-high-digit),
the finitely many exceptional lines cause no problem. On each line
with \(UV(V-U)\ne0\), scaling a primitive integer point multiplies
the left side by at least 1. This proves the separation assertion
and hence the subexponential number of possible targets. Applying (8)
at each target proves the claim.

## 6. Combining the four blocks

All logarithms of counts are in bits. Define
\(\widehat f_j(\xi)=\sum_{r\bmod M} f_j(r)e^{2\pi i r\xi/M}\).
By orthogonality and the preceding claim,
\[
                 \frac1M\sum_\xi|\widehat f_j(\xi)|^4
                         \le2^{(\theta+o(1))L}.
\]
For any prescribed sum of the four high digits, Fourier inversion and
Hölder bound its count by the product of the four fourth roots. Thus
the start count is at most \(2^{(\theta+o(1))L}\), including the
bounded number of carries and all the choices of cost \(2^{o(N)}\).
Since \(\log_2 X=3\gamma L+O(1)\), the exponent is at most
\(\theta/(3\gamma)+o(1)\). From (8) this ratio is below
\(2487/5000=0.4974\). From (9) it is below \(867/2000=0.4335\).
The comparisons use \(1054/665<\gamma<485/306\), and respectively
\(15^{100}<2^{391}\) and \(15^{1000}<2^{3907}\).
This proves (2) and hence (1).

## 7. Explicit fractions of visits above smaller bands

The same argument with a fixed positive allowance for exceptions gives
the following two bounds for distinct consecutive odd iterates at least
\(m\), for all sufficiently large \(m\).

| Minimum segment length \(n\) | Number of visits required |
|---|---|
| \(m^{333/1000}\) | More than \(n/900\) above \(3m\) |
| \(m^{3333/10000}\) | More than \(n/1050000\) above \(779m/250=3.116m\) |

Here the fractions and length exponents are explicit. The size
threshold for \(m\) remains ineffective.

**Local estimate.** Fix \(2\le C\le4\), let \(\beta=\log_2(C/2)\),
\(b=\gamma-1\), and set
\[
 \theta(C)=\min(\beta,b)\log_2 6+(\beta-b)_+\log_2(5/2).
\]
Keep \(X,L,N=4L\) as in §1. Require both endpoints \(x_0,x_N\)
to be at most \(Cm\), all values to be at least \(m\), and at most
\(\rho N\) exceptions above \(Cm\) for fixed \(0<\rho<1/2\).
In any interval of \(X\) starts their number is at most
\[
 X^{\,[\theta(C)+4(H_2(\rho)+4\rho)]/(3\gamma)+o(1)},       \tag{13}
\]
where \(H_2\) is binary entropy. When only \(o(N)\) exceptions are
allowed, the exponent is \(\theta(C)/(3\gamma)+o(1)\).

To see this, now group the clocks only as pairs and singletons.
At ordinary positions outside the phase uncertainty of §2, the lower
layer gives multiplier 4. Multiplier 2 is allowed only at phases below
\(\beta\). For \(C=4\) treat any occurrence of the endpoint \(4m\)
as a phase uncertainty at zero. Each singleton with a choice contributes
6 to the fourth moment as in §4. In a pair the two phases are \(z,z+b\)
with \(0\le z<1-b\).

* When only the first position has a choice the offsets are \(14,20\).
  Their three unordered pair sums are distinct modulo 9, so the
  fourth moment costs 6.
* When both do, the options are \(10,14,20\) as in §4, costing 15.
  There is no pair with only the second position eligible.

Charging 6 for each first choice, and an extra factor \(15/6\) for
each second choice, gives the exponent \(\theta(C)L+o(L)\) per
block. Indeed the union of first positions and singletons is the
phase interval \([0,b)\). The second positions occupy \([b,1)\).
Freezing a group only lowers the charge. The bounded end fragments
and uncertain boundary positions still cost \(o(N)\) bits.

Specify the exception flags at cost at most \(NH_2(\rho)+o(N)\)
bits. In every exceptional run of length \(r\), the previous height
is at most 1. Code each drop \(a_i+1-a_{i+1}\) on entry to a
flagged position by that many ones and a zero. The total length is at
most \(2r+1\le 3r\). Freeze the ordinary partners of flagged
positions at cost at most one bit per flag, apart from the already
counted uncertain positions. Decode these partners before the
exceptional heights. If the preceding ordinary position of a run
is in a different group, it may still be variable. For that run
use the initial drop from the *upper bound* 1 in place of the
actual preceding height. It remains nonnegative and the same length
bound holds by telescoping. Thus \(4\rho N\) bits suffice beyond
the flag count. Since both endpoints are ordinary, \(e=0\) in (10).
All contributions at flagged indices are fixed and enter the one
fixed residue there. The four applications of (12) and Hölder now
give (13).

**Constants and averaging.** The first row of the table takes
\(\rho=1/896\) and the second takes \(\rho=2^{-20}\).
The inequality \(H_2(\rho)\le \rho\log_2(e/\rho)\), with \(e\)
here the base of natural logarithms and \(\log_2 e<3/2\), gives
\[
 H_2(\rho)+4\rho \le 31/1792,\quad 51/2097152
\]
respectively. Use
\(\log_2(779/750)<219/4000,\ \log_2(5/2)<661/500\)
and the bounds on \(\gamma\) from §6. The two limiting exponents
in (13) are strictly below \(333/1000,\ 3333/10000\), respectively.

Take \(X=\lfloor m\rfloor\). If a segment of \(n\) odd states in a
row of the table had at most \(n/D\) exceptions for the indicated
\(D\), consider all \(n-N\) windows of \(N+1\) states. At most \(2n/D\)
windows have a flagged endpoint. Counting flags over the first \(N\)
positions of each window excludes at most \(n/(\rho D)\) more windows
with too many flags. In each row \(D>2+1/\rho\), so a fixed positive
fraction of the \(n\) starting positions remains for large \(m\).
Their values are distinct, covered by a bounded number of intervals
of length \(X\). This contradicts (13) and proves the table.

**Application using an additional external theorem.** With
[G. V. Chudnovsky, arXiv:2611.30820, Corollary 1.2](https://arxiv.org/html/2611.30820v1#S1),
both frequency conclusions hold on every sufficiently long primitive
positive cycle. Indeed for \(k\) odd steps and \(H\) halvings the
cycle identity gives \(H\le 2k\) and
\[
          0<H\ln 2-k\ln 3<k/(3m).
\]
The two independent rational bases 2 and 3 in that corollary give a
lower bound \(\gg k^{-2-1/10000}\). Hence \(m\ll k^{3.0001}\), and
\(3.0001\cdot 0.3333<1\). Both required lengths are reached for
large \(k\). The minimum must tend to infinity along distinct
primitive cycles, since each minimum determines at most one cycle.
In particular only finitely many such cycles could have all odd
values below \(3.116m\). This finiteness statement uses the external
preprint as a theorem. Its proof and Lean supplement have not been
verified here. The table for segments uses no result from that
preprint.

The ineffective threshold cannot be combined with the finite bound
[through \(2^{16000}\) odd steps](STRICT-FOLDED-CONVEXITY.md) to infer
an all-period exclusion. There is no comparison between the two
cutoffs.

## 8. Scope of verification

[FourBlockTrajectories.lean](../lean/FourBlockTrajectories.lean)
checks the carry identity, the phase and cut inequalities, the size of
the five-position list and the numerical comparisons in the kernel.
These include the per-group counts, unary length estimate and
numerical margins of §7.
The bound (7) is a native finite check. The reduction to those 49 cases
and the analytic and trajectory arguments are written. The subspace
theorem is external. The
[Rust replay](../src/bin/four-block-trajectories.rs) also compares
the carry calculation for one and two groups with direct histograms.
There is no claim of independent review of the proof.

    lean lean/FourBlockTrajectories.lean
    cargo run --release --locked --bin four-block-trajectories
    cargo test --release --locked --bin four-block-trajectories
