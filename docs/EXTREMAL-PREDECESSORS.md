# Choosing the largest correction in each merging class

**Written reduction, 12 December 2026.** Write \(Sx=(3x+1)/2^{h(x)}\)
for the next odd state and \(H_j(x)=\sum_{i<j}h(S^ix)\). A unit in
this note is a positive odd integer prime to three. Call a unit \(x\)
optimal if for **every** \(j\ge1\) and every unit \(w\),
\[
 S^j x=S^j w\quad\Longrightarrow\quad
 \frac{x}{2^{H_j(x)}}\le \frac{w}{2^{H_j(w)}}.                 \tag{1}
\]
The comparison has no size restriction on \(w\).

* Every class of units meeting after a common number of odd steps
  contains exactly one optimal unit. Consequently the positive integer
  Collatz conjecture is equivalent to **1 being the only optimal unit**.
* Let \(x\) be optimal and \(z\) the optimal unit in the class of
  \(Sx\). Always \(h(x)\le4\). Either \(z=Sx\) or
  \[
       z=3\cdot 2^d x+c,\qquad d\ge1,\quad 0<c<2^d,\quad
       \gcd(c,6)=1.                                         \tag{2}
  \]
  In particular a switch of representatives increases the value by
  a factor greater than six. In the other direction the decrease is
  at most a factor \(16/3\).
* A test at one given depth is finite. The first three odd steps of
  any optimal unit use the least allowed unit exponent when read
  backwards. At depth four a change of branch becomes possible in
  the finite test.

The existence statement matters. Uniqueness alone would allow a
class in which every unit could be improved. The reduction permits
switches and unrestricted runs of actual increasing steps. It leaves
the conjecture open.

## 1. The finite optimization

Given a terminal unit \(y\), let
\[
 Z_n(y)=\max_{S^n x=y,\ x\ {\rm unit}}
 \left(y-\frac{3^n x}{2^{H_n(x)}}\right).
\]
At a fixed terminal the expression in parentheses is the additive
correction in the forward affine formula. Maximizing it minimizes
the left side of (1). The same comparison at a later common meeting
has the same sign because the extra halvings are shared. In particular
if two units satisfy (1) in the same class, their ratios are equal
at a meeting. Their odd parts give equality of the two units.

Let \(Q(y)\) consist of the positive \(e\) for which
\(p_e(y)=(2^e y-1)/3\) is a unit. Write \(q(y)=\min Q(y)\).
Integrality requires a specified parity of \(e\). If the first
integral choice, 1 or 2, gives a multiple of three, the next choice
replaces it by four times that number plus one. Thus \(q(y)\le4\).
Reading the last step first gives
\[
 Z_0(y)=0,\qquad Z_n(y)=
 \max_{e\in Q(y)}
 \frac{1+3Z_{n-1}(p_e(y))}{2^e}.                            \tag{3}
\]
Inductively \(0\le Z_n\le(3/2)^n-1\). The candidate \(q(y)\) gives
at least \(2^{-q(y)}\), so one need only test
\[
       2^{e-q(y)}\le 3(3/2)^{n-1}-2 .                        \tag{4}
\]
This proves finite attainment at every depth. There is no tie because
an odd start and its total halving count are determined by their ratio.
The score depends only on \(y\bmod 3^{n+1}\) by (3), since membership
in \(Q(y)\) uses \(y\bmod9\) and taking a predecessor loses one ternary
digit. Each unit residue has an odd positive representative.

At depths one and two, (4) forces \(e=q(y)\). At depth three
\[
 \frac{19}{256}\le Z_2\le\frac54 .
\]
The lower bound uses \(q\le4\) twice. After multiplication by
\(2^{q(y)}\), the greedy candidate has score at least \(313/256\).
Any other scores at most \((1+3\cdot5/4)/4=304/256\).
Thus the winner at depth three takes the least unit predecessor
exponent at each of its three reverse steps. Applying this to
\(y=S^3 x\) proves the assertion about the first three steps.

## 2. The amount of packing needed for existence

Only finiteness of the reciprocal sum in
[synchronized packing](SYNCHRONIZED-PACKING.md) is needed here.
The following short variant removes the external computation from
this reduction. Let \(P\) be all positive odd starts never reaching
1, including multiples of three. Let \(m_A\) be the least odd start
in a common-time merging class \(A\) of \(P\). Then
\[
                       \sum_A 1/m_A<\infty.                 \tag{5}
\]

Indeed on the finite list \(E=\{m_A:m_A<2^L\}\) the images under
\(S^k\) all lie in distinct classes. Replacing by the class minima
cannot decrease the product below the product of the original list,
since any new entry is at least \(2^L\). All iterates are at least
3. Use \(3+1/x\le10/3<2^{7/4}\) in the product comparison of
[§1 of that note](SYNCHRONIZED-PACKING.md#1-a-cost-inequality-for-the-least-representatives).
It yields \(\sum_{x\in E}H_k(x)\le(7/4)k|E|\).
Take \(k=\lfloor14L/25\rfloor\). At least \(|E|/50\) starts have
\(H_k(x)<L\). Their first \(L\) shortcut input parities have more
than \(14L/25\) ones, including the input at time \(H_k(x)\).
Each length-\(L\) word occurs at most once below \(2^L\), by the
parity bijection. Weight each one by \(5/4\) to get
\[
 |E|\le50\left(\frac{9/4}{(5/4)^{14/25}}\right)^L .
\]
The base is less than two by \(9^{25}4^{14}<8^{25}5^{14}\).
Summing on the dyadic intervals proves (5).

## 3. An optimum in every class

For units \(x,w\) in the same class, we can compare (1) at any
common meeting. For \(j\) such steps put
\[
 P_j(x)=\prod_{i<j}\left(1+\frac1{3S^i x}\right),\qquad
 \frac{x}{2^{H_j(x)}}=\frac{S^j x}{3^j P_j(x)} .
\]
Thus the larger product wins.

**The class of 1.** If a unit reaches 1, compare it with 1 at that
time. Every factor is at most \(4/3\), strictly smaller at the first
step for any start other than 1. So 1 wins.

**Another cycle.** The class has a unique cyclic member \(a\).
Let \(M\) be the largest odd value of this cycle. If \(x\) first
enters the cycle at time \(j\), it enters at \(S^j a\). Its
preperiod may repeat classes but the \(j\) inputs are distinct
integers. Their reciprocal sum is at
most \(1+\ln j\) for \(j\ge1\). Hence
\[
 P_j(x)\le e^{1/3} j^{1/3},\qquad
 P_j(a)\ge(1+1/(3M))^j .
\]
Only a bounded set of entry times can improve on \(a\). At each of
those times (3) gives a maximum, allowing all units reaching the
same terminal then. The best of these finitely many winners and
\(a\), compared after a common number of steps, wins the whole class.

**Escape.** In this case the successive classes \(A_i\) are all
distinct, since a repeated class implies eventual periodicity.
The product \(P_\infty(x)\) converges, uniformly for \(x\in A_0\),
by the bound \(\sum_{i\ge j}1/(3m_{A_i})\) on the log of its tail
and (5). Its comparison is exactly (1) because the factors cancel
after a common meeting.

Take a sequence of units in \(A_0\) approaching the supremum of this
product. By successive subsequences and a diagonal choice we may
assume that for every fixed \(i\) the \(i\)-th iterates are eventually
constant or tend to infinity. They cannot all tend to infinity,
since uniform convergence would give supremum 1 and every initial
factor exceeds 1. Let \(j\) be the first constant position and \(y\)
its eventual value. Then the supremum equals \(P_\infty(y)\).
If \(j>0\), every sufficiently late start of the sequence already has
product **strictly greater** than \(P_\infty(y)\) by its first \(j\)
factors. Thus \(j=0\) and the supremum is attained.

Every positive integer either reaches 1 or produces a nonconverging
unit by dividing out powers of two and applying \(S\) once. This proves
the claimed equivalence, with no assumption about the existence or
number of exceptional components.

## 4. Two possible moves

Let \(x,z\) be optimal with \(S^j(Sx)=S^j z\). Write
\(a=H_{j+1}(x)\), \(b=H_j(z)\). Then
\[
             3x\,2^b < z\,2^a \le (3x+1)2^b.               \tag{6}
\]
For the first inequality take any unit predecessor \(w\) of \(z\)
with \(2^e z=3w+1\). Optimality gives \(x2^{e+b}\le w2^a\).
Multiply by three and use \(3w<2^e z\). The second inequality
compares \(z\) with \(Sx\) by (1).

If \(a\ge b\), integrality forces \(2^{a-b}z=3x+1\). Since \(z\)
is odd, \(a-b=h(x)\) and \(z=Sx\). If \(a<b\), take \(d=b-a\).
Then \(0<z-3\cdot2^d x\le2^d\), and this difference is odd and prime
to three. This proves (2). The comparisons also apply to two winners
for the same finite terminal at depths \(j+1,j\).

There is a restriction on the frequency of switches. On a cycle of
classes with \(k\) positions and \(H\) actual halvings per lap,
\[
              \sum_{\rm actual}h(x)-\sum_{\rm switches}d=H.
                                                               \tag{7}
\]
To see this, follow each pair of representatives to a common
terminal sufficiently far around the cycle. The signed changes
\(a-b\) add by cancellation of intervening costs. The initial
representative returned after \(k\) positions contributes the extra
cost of exactly one lap after it has entered the cycle. In particular
if \(s\) positions switch then \(H\le4(k-s)-s\), so
\(s/k<(4-\log_2 3)/5\) since \(H/k>\log_2 3\).
Also a switch with \(d=1\) gives \(z=6x+1\equiv3\bmod4\), so
the actual halving count at that new representative is one.
On escape, with \(K(x)=x P_\infty(x)\), the signed change satisfies
\(K(z)=3K(x)/2^{a-b}\). The signed changes may be negative even
though every halving count on an actual orbit is positive.

## 5. A density bound and its limitation

Let \(p_n\) be the relative natural density among units of passing
(1) at depth \(n\). Passing then implies passing at all smaller
depths by persistence of a strict comparison. Write \(a_n(y)\) for
the total exponent of the maximizing path at \(y\). Then
\[
 p_n=\frac12\sum_y2^{-a_n(y)}
 \ \le\ \left(\frac{3^{s-1}}{2^s-1}\right)^{n/s}
 \quad(1<s<2),                                             \tag{8}
\]
where \(y\) ranges over units modulo \(3^{n+1}\). The exponential
base is below one by strict concavity of \(\log(2^s-1)\) and the
two endpoint values.

Indeed the \(2\cdot3^n\) terminal residues have one winning exponent
list each. As the positive odd representative of \(y\) increases by
\(2\cdot3^{n+1}\), its winning start increases by
\(3\cdot2^{a_n(y)+1}\). This gives the displayed relative density.
The progressions are disjoint since the forward orbit is determined.
For a uniform terminal residue put \(U=3^n/2^{a_n(y)}\), so
\(p_n=\mathbb E U\). Bound \(U^s\) by the sum of the \(s\)-th powers
over **all** compatible unit paths. Each prescribed list of positive
exponents occurs for exactly two of the residues. In fact the
forward affine formula determines \(y\bmod3^n\), and the three lifts
modulo \(3^{n+1}\) give all three starting residues modulo three.
Intermediate states are automatically units. Thus
\[
 (\mathbb E U)^s\le\mathbb E U^s
 \le 3^{-n}3^{ns}\left(\sum_{h\ge1}2^{-s h}\right)^n .
\]
This proves (8). There are nevertheless explicit long survivors.
For odd \(t\ge3\) the unit \(2^t-1\) takes \(t-1\) consecutive
one-halving steps and hence attains the absolute upper bound on
\(Z_{t-1}\). Density decay does not settle optimality for a fixed
positive start at every depth.

## 6. Checking finite changes of branch

For terminal 19 the winning reverse exponent lists at depths three
and four are \((2,4,4)\) and \((4,1,2,1)\). The forward paths are
\[
 709\to133\to25\to19,\qquad
 59\to89\to67\to101\to19 .
\]
Here \(709=3\cdot 2^2\cdot59+1\). This is a switch in the finite
test. Neither of these examples is asserted to be optimal at all
depths.

The [Rust replay](../src/bin/extremal-predecessors.rs) computes
the exact dyadic scores (3) for all \(2\cdot3^n\) terminal unit
residues at each depth through 14. The precision budget adds four
plus the largest even exponent allowed in (4) at each depth.
It reaches 116 binary places. For \(n>0\) the reduced denominator
is \(2^{H_n}\), because the last term added to the numerator after
clearing denominators is odd. This recovers both costs from the
scores alone. To recover \(c\), multiply the difference of the two
scores at consecutive depths by \(2^{\max(a,b)}/3^j\).

| Depth | Terminal unit residues | Switches | Distinct pairs \((d,c)\) | Largest \(d\) |
|---:|---:|---:|---:|---:|
| 3 | 54 | 0 | 0 | 0 |
| 4 | 162 | 8 | 1 | 2 |
| 7 | 4,374 | 352 | 3 | 4 |
| 10 | 118,098 | 10,660 | 5 | 7 |
| 12 | 1,062,882 | 98,748 | 15 | 9 |
| 14 | 9,565,938 | 905,228 | 25 | 9 |

These counts describe finite optimization only. No upper bound of
nine for general switches follows.

## Status and reproduction

Run from the project root with Lean 4.33.1.

~~~sh
lean lean/ExtremalPredecessors.lean
cargo run --release --locked --bin extremal-predecessors
cargo test --release --locked --bin extremal-predecessors
~~~

The [core Lean file](../lean/ExtremalPredecessors.lean) proves
uniqueness, the cheapest first step, (6), its two cases and the
successor-or-switch implication from explicit map and comparison
hypotheses. It checks selected constants and the displayed orbit
arithmetic. The enumeration is a Rust check, including a separate
leaf comparison through depth five in the tests. Existence, the
recursion, the cycle sum and the Collatz reduction are written.
