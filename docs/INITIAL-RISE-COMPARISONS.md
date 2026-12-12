# A comparison test after a long initial rise

**Written results, 12 December 2026.** Start at \(x=2^t m-1\) with
\(m>0\) odd. Take \(N\ge t\) odd-to-odd steps with \(N+E\) halvings.
Suppose \(t>E\) and \(t+2\ge3E\). To decide whether **any** unit beats
\(x\) in the [extremal comparison](EXTREMAL-PREDECESSORS.md), it
suffices to check at most \(E-1\) smaller starts of the form
\(2^{t-d}m-1\). A winning comparison in this range always gives an
ordinary merger with a smaller positive integer.

For \(m=1\) the first \(t\) shortcut steps already use the entire bit
length of the start. For odd \(t\) in \([R,2R)\), the fraction passing
every comparison up to shortcut time \(t+\lfloor\log_2 R\rfloor\) is
\[
                  \asymp \frac1{\sqrt{\log R}}.              \tag{1}
\]
Only completed odd-to-odd steps are tested. In fact all but
\(O(R/\sqrt{\log R})\) of these starts have met \(2^{t-2}-1\)
by this time. This statement concerns meetings, not the time to
fall below the start. Section 6 gives infinitely many explicit
exponents passing the comparisons past the bit length.

For related uses of negative trajectories in smaller-source problems
see [paper 337](https://rstation.ai/problems/collatz/papers/337)
and [paper 339](https://rstation.ai/problems/collatz/papers/339).
The counting proof uses the synchronization method of
[Leen, §2](https://doi.org/10.5281/zenodo.23268751). Section 5
gives the required estimate for the particular affine pair.

## 1. The finite list

Write \(T\) for the shortcut map, \(S\) for the map from one odd input
to the next and \(H_N(x)\) for the total number of halvings in \(N\)
steps of \(S\). A unit is positive, odd and prime to three. Put
\[
 H=H_N(x)=N+E,\qquad D=H-t,\qquad Y=S^N x.
\]
The first \(t\) shortcut inputs are odd and \(T^t x=3^t m-1\) is
even. Thus \(E\ge1\), and the remaining \(D\) parities form a word
\(w\) starting with zero and having \(q=N-t\) ones. There are \(E\)
zeros. For any binary word \(v\) of length \(D\), define \(B(v)\)
by starting at \(B_0=-1\) and using
\[
 B_{i+1}=\begin{cases}
 B_i&v_i=0,\\
 3B_i+2^i&v_i=1 .
 \end{cases}
\]
In particular \(2^D Y=3^N m+B(w)\).

**Theorem.** Under \(t>E\) and \(t+2\ge3E\) the following conditions
are equivalent.

1. Some unit \(y\) with \(S^N y=Y\) satisfies
   \(y/2^{H_N(y)}<x/2^H\).
2. For some \(1\le d<E\), the smaller odd start \(x'=2^{t-d}m-1\)
   satisfies \(S^N x'=Y\) and \(H_N(x')=H-d\).
3. Some length-\(D\) word starting with zero and having more than
   \(q\) ones has the same \(B\) as \(w\).

Condition 2 implies 1 directly if \(x'\) is a unit. Otherwise use
\(4x'+1\), a unit with the same odd successor as \(x'\) and two
extra halvings. Indeed \(2^d(x'+1/4)<x\).

Conditions 2 and 3 are equivalent by the affine formula. If the new
word has \(q+d\) ones then \(1\le d<E\) since it starts with zero.
Use \(t-d\) initial ones and then this word. Its formal final value
is the integer \(Y\), so the word is legal. In general the first
parity of a prescribed shortcut word is forced by reducing the
cleared affine equation modulo two, as the later factors of three
are odd. Repeating proves legality throughout. The terminal \(Y\)
is odd, so the total clock stops exactly at the \(N\)-th odd successor.

## 2. Reflecting a competing path

It remains to show 1 implies 2. Read the competitor backwards from
\(y_0=Y\) to \(y_N=y\). Write
\[
 2^{g_{j+1}} y_j=3y_{j+1}+1,\qquad
 G_j=\sum_{i=1}^j g_i,\qquad F_j=G_j-j .
\]
Define a reflected value and its normalization by
\[
 u_j=2^{G_j-D}3^{N-j}m-y_j,\qquad U_j=2^{-F_j}u_j .
\]
At first these can be dyadic rationals. The recurrences are
\[
 3u_{j+1}=2^{g_{j+1}}u_j+1,\qquad
 3U_{j+1}=2U_j+2^{-F_{j+1}}.                              \tag{2}
\]
We have \(u_0=-B(w)/2^D<1\). Indeed the affine action on \(-1\)
starts by halving, and both shortcut formulas then keep the value
above \(-1\). Consequently \(U_j<1\) throughout. The strict winning
inequality in condition 1 is precisely
\[
                         U_N>2^{-E}.                       \tag{3}
\]

From \(j=D\) onwards, \(u_j\) is integral. It is positive since a
nonpositive integer in (2) cannot lead to a positive integer.
Thus \(F_j\ge1\) by \(U_j<1\), and \(u_j\) is odd by its formula.
Also \(U_j\) is nonincreasing on this part, as
\(2^{-F_{j+1}}\le 2^{-F_j}\le U_j\).

We claim \(u_D=1\). Suppose \(u_D>1\). This persists at every later
step by (2). Since \(N-D=t-E>0\), we have \(u_D\ge5\). The value
three cannot be followed by an integer in (2).

First \(U_D\le1/2\). To see this, bound \(U_{D-1}\le11/16\), writing
\(f=F_{D-1}\). For \(f=0\) the value is a half-integer below one.
For \(f=1\) the numerator \(u_{D-1}\) is even and less than two.
For \(f=2\) it is odd and less than four, and three is impossible.
For \(f=3\) use \(U_{D-1}\le(2+1/8)/3\) and integrality of the
numerator to get \(U_{D-1}\le5/8\). For \(f\ge4\) use
\((2+1/16)/3=11/16\). Here the last two cases apply (2) at a
positive index, since \(F_0=0\). Now \(F_D\ge3\), giving
\(U_D\le(2\cdot11/16+1/8)/3=1/2\).

Second, every two successive steps at least halve \(U\). For three
consecutive odd reflected values \(u,v,z\) write \(3v=2a u+1\),
\(3z=2b v+1\) with \(a,b\ge1\). We need \(2z\le ab u\).
Since \(9z=4ab u+2b+3\), it suffices that \(ab u\ge4b+6\).
For \(a\ge2\) use \(u\ge5\). For \(a=1\), \(u\equiv1\bmod3\)
gives \(u\ge7\), enough when \(b\ge2\). If \(a=b=1\) then
\(u\equiv1\bmod9\) and \(u\ge19\).

There are \(N-D=t-E\ge2(E-1)\) steps from the cut at \(D\) to \(N\).
The two bounds give \(U_N\le2^{-E}\), a contradiction to (3).
This proves the claim.

Now \(u_D=1\) and \(2^{-F_D}=U_D\ge U_N>2^{-E}\), so put
\(d=E-F_D\in[1,E-1]\). The competing path goes through
\[
 y_D=2^{F_D}3^{t-E}m-1.
\]
The start \(2^{t-d}m-1\) reaches this same value in \(t-E\)
one-halving steps, since \(t-d=t-E+F_D\) and \(F_D>0\).
The remaining \(D\) odd steps take \(G_D=D+F_D\) halvings.
The total is \(H-d\), proving 2.

For a limitation, take \(x=4223=2^7\cdot33-1\), \(N=8\).
It reaches 3383 in 13 halvings. The unit 16891 reaches the same
terminal in 15 halvings and \(16891<4x\). None of the six shorter
rises with the same odd multiplier meets the clock condition in 2.
This example has \(E=5\) and lies outside the stated range.

## 3. Counting offsets

Take \(m=1\) and \(t\) odd. Then \(3^t-1\equiv2\bmod8\), so the
word after the climb starts with \(010\) when \(D\ge3\).
Let \(R_D\) be the number of distinct \(B\)'s among length-\(D\)
words starting with \(010\). Within this family there is exactly
one winning word per \(B\), meaning no word as in condition 3.
Indeed, a word starting with \(00\) can have its second bit changed
to 1 without changing \(B\). The prefixes \(010\) and \(011\) give
\(B_3=-1,+1\) respectively. They cannot later give equal offsets
because their residues modulo 8 remain in the disjoint sets
\(\{7,5\},\{1,3\}\). At a fixed number \(p\) of ones there is no
tie, since for the positions \(i_1<\cdots<i_p\) one has
\[
 B+3^p=\sum_{j=1}^p 3^{p-j}2^{i_j}.
\]
The lowest binary place gives \(i_1\), and subtraction recovers
the remaining places in order. Taking a central weight among the
free bits therefore gives
\[
 R_D\ge {D-3\choose\lfloor(D-3)/2\rfloor}\gg 2^D/\sqrt D.    \tag{4}
\]

We also have \(R_D\ll 2^D/\sqrt D\). To see this, let \(v\) be
uniform modulo \(2^D\) subject to \(v\equiv2\bmod8\). The parities
from \(9v+8\) are uniform over these \(2^{D-3}\) words by the
parity bijection. By §5, except for probability \(O(D^{-1/2})\),
the paths from \(v\) and \(9v+8\) coincide after \(D\) shortcuts,
with the path from \(v\) having used exactly two more odd inputs.
The conditioning costs a factor of at most eight in the bound.
Since \(9v+8=9(v+1)-1\), these words have the same \(B\).
Thus the word of \(9v+8\) loses in this event. This proves the
upper bound in terms of the whole word space, with no restriction
on an actual integer exponent \(t\).

## 4. Returning to Mersenne starts

For odd \(t\) in a complete period modulo \(2^{D-2}\), the values
\(3^t\bmod2^D\) run once through the class 3 modulo 8. Indeed
\(v_2(3^{2j}-1)=3+v_2(j)\) by repeated squaring and factoring
an odd power. Thus all length-\(D\) words with prefix \(010\)
occur once, and over the doubled period each occurs once with
odd terminal and once with even terminal.

Write \(D=\lfloor\log_2 R\rfloor\) in (1). The interval of exponents
has length \(R\), between two and four times the doubled period.
Counts of any set of classes are consequently within absolute factors
of their complete-period proportions. For large \(R\), \(t\ge3D\).
With odd terminal at clock \(t+D\) the theorem applies since \(E\le D\).
The \(R_D\) winning words with this terminal parity pass all earlier
completed comparisons too, since a strict improvement persists at
any later common meeting. This gives the lower bound in (1).

For the upper bound take \(D_0=\lfloor D/2\rfloor\). Apply §5 with
\(v=3^{t-2}-1\) at length \(D_0\), using the same period count.
Except for an \(O(D^{-1/2})\) fraction, \(2^{t-2}-1\) and \(2^t-1\)
then meet with equal odd counts and a two-halving difference in their
clocks. If the common point is even, continue to its odd part.
Failure to have an odd input in the next \(D-D_0\) positions costs
at most \(O(2^{-(D-D_0)})\) by uniformity of the parity words.
The smaller start is a unit and improves the comparison because
\(4(2^{t-2}-1)<2^t-1\). This proves (1).

## 5. The synchronization estimate for the pair

The following proof specializes the method of
[Leen, *Exact rates in Collatz synchronization*, §2](https://doi.org/10.5281/zenodo.23268751).
See also [Petojević and Tamura, Theorem 13.19](https://arxiv.org/abs/2611.39424)
for balanced coalescence of translates. We give the details for
the two initial entries \(v,9v+8\) to specify both clocks.

Reveal the low bits of \(v\) one at a time, independent and fair.
Orient the two current entries as \(X,3^s X+a\) with \(s\ge0\).
Initially \(s=2,a=8\). The signed exponent before orientation changes
is the difference in odd counts plus the initial two. The next bit of
\(X\) is fair conditional on any revealed history. Indeed on a fixed
cylinder of \(i\) bits, either current entry is an affine function of
the unrevealed quotient with odd slope, by the shortcut formula.
The state \((0,0)\) therefore gives the equality and count difference
required in §3, and persists. The states with other offsets evolve as
follows by substitution.

| Condition | Even base \(X\) | Odd base \(X\) |
|---|---|---|
| \(a\) even | \((s,a/2)\) | \((s,(3a+1-3^s)/2)\) |
| \(a\) odd, \(s>0\) | \((s+1,(3a+1)/2)\) | \((s-1,(a-3^{s-1})/2)\) |
| \(a\) odd, \(s=0\) | \((1,(3a+1)/2)\) | \((1,(1-3a)/2)\) |

The last entry exchanges the two roles. At a positive level \(s\)
the moving steps form a simple symmetric random walk. The expected
number of physical steps through the next move is at most
\(e_s+2\), where \(e_s=v_2(3^s-1)\le2+v_2(s)\). Indeed an even
offset of valuation below \(e_s\) loses one valuation per step.
At or above \(e_s\), including offset zero, one of the two choices
puts the valuation at \(e_s-1\), so the mean delay until that
happens is at most two.

Stop the moving walk on reaching 0 or \(L>s\). The probability of
reaching \(L\) is \(s/L\), and the expected visits to \(i\) before
stopping are \(2\min(i,s)(L-\max(i,s))/L\). These formulas solve
the nearest-neighbour difference equations with the given boundary
values. The expected physical time is \(O(sL)\) by the holding bound
and \(\sum_{i<L}v_2(i)\le L\). Letting \(L\) increase proves almost
sure return to zero, with at most \(2i\) expected visits to level \(i\)
in the moving walk.

For completeness, the expected number of departures from zero before
absorption is finite. Set \(r=19/20\), \(V(s,a)=r^s\sqrt{|a|/3^s}\).
The displayed transitions and \(\sqrt{|x+y|}\le\sqrt{|x|}+\sqrt{|y|}\)
give
\[
 \mathbb E(V_{\rm next}\mid s,a)\le c V(s,a)+C r^s,\qquad
 c=\max\left\{\frac{1+\sqrt3}{2\sqrt2},
 \frac{r+\sqrt3/r}{2\sqrt2},\frac r{\sqrt2}\right\}<1 .
\]
Before return from a positive level the expected sum of \(r^s\)
is at most \(\sum_{i\ge1}2i(e_i+2)r^i<\infty\). Sum the drift
bound using coefficient one until return or a finite time limit,
then apply Fatou's lemma. The expected square root of the absolute
return offset is at most the initial \(V\) plus an absolute constant.

At level zero, even nonzero offsets take exactly \(v_2(a)\) steps
to become odd, and their square-root moment does not increase on
average. This time is at most \(C\sqrt{|a|}\). Starting from a
departure with odd offset \(d\), the first step still has coefficient
\(c<1\) in the drift bound. Thus for the next odd departure offset
\(d'\), set to zero on absorption, we have
\[
        \mathbb E(\sqrt{|d'|}\mid d)\le c\sqrt{|d|}+C_1 .
\]
The expected number of intervening even steps at zero is bounded
by \(C_2(1+\sqrt{|d|})\).

Outside a fixed finite set of offsets this drift subtracts at least
\((1-c)\sqrt{|d|}/2\). Summing up to entry in that set, first with
a finite truncation, bounds the expected sum of \(\sqrt{|d|}\)
by \(2\sqrt{|d_{\rm start}|}/(1-c)\). From the finite set absorption
has a uniformly positive chance within a bounded number of steps.
Indeed for odd \(|d|>1\) choose the sign with
\(\pm3d\equiv1\bmod4\) on departure and immediately return to
\((0,(\pm3d-1)/4)\). This strictly reduces the absolute value.
Halve any even offsets. From \(|d|=1\) use
\((1,2),(1,1),(0,0)\). To repeat a trial one may use a fixed
number of departures, counting zero thereafter on absorption.
Iteration of the moment bound for this fixed number gives bounded
expected cost during a trial and up to re-entry into the finite set.
The number of trials has a geometric tail by conditioning at each
entry. The initial return from \((2,8)\) has finite square-root
moment by the positive-level estimate. This proves finiteness of
the expected total departures and total even steps at level zero.

Finally stop at absorption or level \(L\), whichever comes first.
By the walk bounds, summed over the initial segment and all departures,
the probability of ever reaching \(L\) before absorption is \(O(1/L)\)
and the expected stopped time is \(O(L)\). Take \(L\) of order
\(\sqrt D\) and apply Markov's inequality. The probability of
nonabsorption by \(D\) is \(O(D^{-1/2})\), as required.

## 6. Explicit survivors and finite checks

For \(L\ge6\) let \(t\) be the least odd positive solution of
\(3^t\equiv-5\bmod2^{L+1}\). By the order calculation in §4,
\(t<2^{L-1}\), and \(t\to\infty\). Already \(t\ge11\) at \(L=6\).
After the climb from \(2^t-1\), the next \(L\) parities are
\(0100\,1^{L-4}\), with odd terminal. This follows by tracing the
residue of \(-6\) through \(-3,-4,-2,-1\) and then the fixed point.
The offset is \(15\cdot3^{L-4}-2^L\). A competing word with more
ones and first bit zero has either just one zero, giving
\(27\cdot3^{L-4}-2^L\), or has the form \(0\,1^j0\,1^{L-2-j}\),
giving \(9(1+2(2/3)^j)3^{L-4}-2^L\). Equality in the latter case
would give \((2/3)^j=1/3\), impossible. Here \(E=3\), so the theorem
proves survival through clock \(t+L\). This certifies long finite
comparisons only.

The [Rust check](../src/bin/initial-rise-comparisons.rs) forms the
sorted union of the previous offset list and its image under
\(b\mapsto3b+2^D\). Through \(D=18\) it independently enumerates
powers of three and their actual shortcut parities.

| \(D\) | Words | Distinct offsets \(R_D\) |
|---:|---:|---:|
| 8 | 32 | 31 |
| 12 | 512 | 470 |
| 18 | 32,768 | 28,828 |
| 22 | 524,288 | 450,267 |
| 26 | 8,388,608 | 7,043,293 |

These small depths still leave a large fraction of words.

## Status and reproduction

~~~sh
lean lean/InitialRiseComparisons.lean
cargo run --release --locked --bin initial-rise-comparisons
cargo test --release --locked --bin initial-rise-comparisons
~~~

The [core Lean file](../lean/InitialRiseComparisons.lean) checks
the integral two-step bound, its iteration, arithmetic at the cut,
the resulting contradiction given the normalized bounds, and the
smaller lift inequality. The application to paths, the synchronization
estimate, the counting arguments and the infinite family are written.
The Rust tests include direct comparisons with a finite inverse search
through eight odd steps and the example outside the cutoff.
