# Exact survivor conditioning through 19,456 steps

**Status, 2026-11-21: a bounded-horizon theorem for every positive start
above one, not a proof of Collatz.** The universal reduction and checker
soundness are kernel proved in
[CoefficientStopping.lean](../lean/CoefficientStopping.lean). Two finite
certificates use `native_decide`, and therefore additionally trust Lean's
compiler and native runtime. Python independently replays both finite
checks. See [the record](../results/coefficient-stopping/verification.json).
The probability and all-horizon asymptotic deductions below are written
mathematics. No independent review is claimed.

Write \(T(x)=(3x+1)/2\) for odd \(x\), and \(T(x)=x/2\) for even \(x\).
Let \(J_i(x)\) count the odd inputs before time \(i\), and put

\[
 a_i(x)=3^{J_i(x)}/2^i.
\]

**Finite theorem.** For every integer \(x>1\) and \(0\le s\le19456\),

\[
 \boxed{\quad
 [T^i(x)\ge x\text{ for all }i\le s]
 \quad\Longleftrightarrow\quad
 [a_i(x)\ge1\text{ for all }i\le s].\quad}                 \tag{1}
\]

Equivalently, if the coefficient first drops below one by time 19,456,
the first actual descent occurs at that same time. The theorem does
not assert that every starting value has a coefficient drop within
this horizon, or that every orbit eventually has one. It does not
assert that the equivalence fails at the next time.

The exclusion of \(x=1\) matters: its coefficient first drops at time
two, but its actual orbit never falls below one.

The distinction in (1) is Terras's coefficient stopping-time problem.
For context, [Rozier and Terracol, Sections 1 and 4](https://arxiv.org/html/2502.00948v2)
discuss the general conjecture and bounds for paradoxical prefixes.
Here the first-crossing estimate and the needed finite certificates
are derived and replayed locally; no external computational interval
is assumed and no novelty claim is made.

## 1. A first-crossing failure must start small

For a parity prefix of length \(t\), write \(j=J_t(x)\). Its exact
affine identity is

\[
 2^tT^t(x)=3^j x+B_t,
 \qquad
 B_t=\sum_{\substack{0\le i<t\\T^i(x)\ {\mathrm{odd}}}}
                 2^i3^{j-J_i(x)-1}.                       \tag{2}
\]

Suppose \(t\) is the **first** coefficient drop. For every \(i<t\),
we have \(2^i\le3^{J_i(x)}\). Each summand of \(B_t\) is consequently
at most \(3^{j-1}\). Thus

\[
                         3B_t\le j3^j.                    \tag{3}
\]

The kernel proof `first_drop_numerator` establishes (3) by induction
on shortcut steps, retaining every earlier coefficient inequality.
It uses \(B_{i+1}=B_i\) at an even input and

\[
 B_{i+1}=3B_i+2^i,\qquad J_{i+1}=J_i+1
\]

at an odd input. No probability model is involved.

If the actual endpoint has not descended, (2) and (3) give

\[
 3(2^t-3^j)x\le j3^j,
 \qquad
 \boxed{x\le\left\lfloor\frac{j3^j}{3(2^t-3^j)}\right\rfloor.} \tag{4}
\]

This is `first_drop_obstruction`; `failure_small` applies an integer
cutoff to it. The first-crossing hypothesis cannot be dropped: a
trajectory may have descended earlier and later return above its start.

For any integer \(s\ge1\), define the finite, exactly computable bound

\[
 K_s=\max_{1\le t\le s}
       \left\lfloor\frac{j_t3^{j_t}}{3(2^t-3^{j_t})}\right\rfloor,
 \qquad j_t=\lfloor t\log_3 2\rfloor.                      \tag{5}
\]

There is no equality between a positive power of two and a power of
three here. For fixed \(t\), the expression in (4) increases with \(j\)
as long as \(3^j<2^t\), so \(j_t\) suffices. The kernel proves this
monotonic reduction without evaluating logarithms.

## 2. Two finite certificates imply the universal horizon theorem

The first certificate checks

\[
 j3^j<3(13814799+1)(2^t-3^j)
 \quad(1\le t\le19456,\;3^j<2^t).                        \tag{6}
\]

The strict comparison is chosen so that (4) implies \(x\le13814799\),
including the integer rounding. In fact

\[
                       K_{19456}=13814799.                \tag{7}
\]

The maximizing record occurs at \(t=18403,j=11611\). Some preceding
records are:

| Time \(t\) | Odd count \(j_t\) | Integer cutoff |
|---:|---:|---:|
| 8 | 5 | 31 |
| 65 | 41 | 1,185 |
| 485 | 306 | 99,729 |
| 3,647 | 2,301 | 860,179 |
| 9,971 | 6,291 | 3,330,949 |
| 16,295 | 10,281 | 9,325,297 |
| 18,403 | 11,611 | 13,814,799 |

Lean's sweep maintains \(q=3^j<p\le3q\), starting at \(p=2,q=1,j=0\).
When \(p\) doubles, either \(j\) stays fixed or it increases by one.
The checker therefore needs one integer comparison per time. Its
soundness theorem covers **every** eligible exponent \(j\), not only
the displayed record rows. Python independently finds \(j_t\) by binary
search in a table of powers of three.

The second certificate checks every start

\[
                         2\le x\le13814799.               \tag{8}
\]

It follows the exact trajectory until the first coefficient drop and
then checks \(T^t(x)<x\). Its fuel is 1,024; exhausting the fuel is a
failed check. `scanCST_sound`, `scanCST_first`, and `rangeCST_at` prove
the checker's meaning. Python uses a different stopping condition:
it runs until first **actual** descent and rejects any earlier
coefficient drop.

For a hypothetical failure of (1), select its first coefficient drop.
Equation (6) and the kernel obstruction put the source in (8), where
the second certificate excludes the failure. This is assembled in
`bounded_CST` and `survival_equivalence`. The instantiated theorems
`CST_through_19456` and `survivors_through_19456` depend on exactly the
two native finite certificates in addition to standard logical axioms.

## 3. An explicit density bound, still allowing exceptions

Parity words of length \(s\) bijectively label the residues modulo
\(2^s\), using the existing residue-class arithmetic. For \(2\le s\le
19456\), (1) makes the set of starts above one that have not descended
by time \(s\) exactly the coefficient-surviving residue classes.
Its natural density is therefore \(W_s/2^s\), where \(W_s\) is their
word count.

A surviving word must in particular satisfy \(3^{J_s}\ge2^s\). Hence

\[
 \frac{W_s}{2^s}\le
 2^{-s}\sum_{j=\lceil s\log_3 2\rceil}^{s}\binom{s}{j}.   \tag{9}
\]

At \(s=19456\), the first allowed odd count is 12,276. The exact
integer sum in the independent checker gives

\[
 \boxed{\frac{W_{19456}}{2^{19456}}<10^{-295}.}             \tag{10}
\]

The binomial upper bound is approximately
\(8.0367994446434\times10^{-296}\); that decimal is illustrative.
The passing comparison is between integers, after multiplication by
\(10^{295}\). The probability/counting deduction (9) is written, not
a new Lean probability theorem.

For each fixed \(s\), (4) alone already bounds all discrepancies by
a finite set of small starts. Thus the same natural-density formula
holds without the native certificates. Those certificates establish
exact equality for every \(x>1\) through the stated horizon.

This is a density bound on an infinite periodic set. The set is
nonempty: \(2^s-1\) has an all-odd prefix of length \(s\). A small
positive density cannot exclude an individual exceptional trajectory,
and (10) is not a convergence certificate for all integers below a
large numerical cutoff.

## 4. Comparing actual and coefficient conditioning at arbitrary horizons

There is also a useful written consequence of (4) that needs no CST
conjecture. For \(s\ge2\), let

\[
 \begin{split}
 A_s&=\{2\le x<2^s:T^i(x)\ge x\ (i\le s)\},\\
 G_s&=\{2\le x<2^s:3^{J_i(x)}\ge2^i\ (i\le s)\}.
 \end{split}
\]

Nonnegative affine corrections give \(G_s\subseteq A_s\). If
\(x\in A_s\setminus G_s\), apply (4) at its first coefficient drop:

\[
                 A_s\setminus G_s\subseteq[2,K_s].        \tag{11}
\]

Uniform laws on nested nonempty finite sets have the exact distance

\[
 d_{\rm TV}(\operatorname{Unif}A_s,\operatorname{Unif}G_s)
       =\frac{|A_s\setminus G_s|}{|A_s|}
       \le\frac{K_s}{|G_s|}.                              \tag{12}
\]

For \(s\le19456\), the new finite theorem makes this distance zero.
For arbitrary \(s\), (12) is a computable upper bound. Pushing either
law through **any** deterministic observable contracts this distance.
In particular it bounds the change in the law of every future parity
block, regardless of its length. It supplies no independence or
fairness assertion for that future block.

An asymptotic interpretation uses the project's **written**
[two-logarithm bound](EXPLICIT-LOG-GAP.md), not the finite native
certificate. For a contracting pair set
\(\lambda=t\log2-j\log3>0\). Its cutoff is

\[
                \frac{j}{3(e^\lambda-1)}.                 \tag{13}
\]

The inequality \(3^7>2^{11}\) ensures \(11j<7t\). If \(t<2j\) and
\(t\ge10^{4000}\), the cited local argument gives
\(\lambda>t^{-21/5}\), so (13) is less than \(t^{26/5}/3\).
If \(t\ge2j\), the gap is bounded below by
\(t\log(4/3)/2\), giving a smaller bound. The finitely many \(t\)
below the explicit logarithm cutoff are absorbed in a constant.
Consequently, under that local written logarithm theorem,

\[
                          K_s\ll s^{26/5}.                \tag{14}
\]

Put \(\theta=\log_3 2\) and let
\(h=-\theta\log_2\theta-(1-\theta)\log_2(1-\theta)\).
An elementary rotation count gives

\[
 \frac1s\binom{s}{\lceil\theta s\rceil}
 \le |G_s|\le\sum_{j\ge\lceil\theta s\rceil}\binom{s}{j}.
                                                               \tag{15}
\]

For the lower bound, every word with the stated total has a cyclic
rotation whose partial sums \(J_i\log3-i\log2\) are all nonnegative:
rotate after a minimum partial sum. At most \(s\) original words can
map to one surviving rotation. For the upper bound use the endpoint.
Neither the all-zero nor the residue-one word survives at \(s\ge2\),
so excluding starts zero and one does not change this count.

Stirling's formula and the geometric bound for the upper binomial tail
give \(c2^{hs}s^{-3/2}\le |G_s|\le C2^{hs}s^{-1/2}\). Together with
(12)--(14), this proves the written conditioning comparison

\[
 \boxed{d_{\rm TV}(\operatorname{Unif}A_s,\operatorname{Unif}G_s)
           \ll s^{67/10}2^{-hs}.}                         \tag{16}
\]

Thus the actual-survivor law can be replaced by the precise
coefficient-survivor law at this source scale, with the stated error.
The coefficient-survivor law remains highly conditioned; (16) does
not replace it by independent fair bits or by unrestricted geometric
gaps. The earlier [Fourier obstruction](CONDITIONAL-FOURIER-OBSTRUCTION.md)
also remains valid for its different fixed-total families.

## 5. Verification and the remaining pointwise problem

Run:

```sh
cargo run --release --locked --bin verify-coefficient-stopping -- --threads 16
```

The default makes fresh sequential builds, audits the generic and
native-dependent roots separately, replays the finite cutoff and all
13,814,798 starts in Python, checks affine numerators independently,
and compares the word recurrence with the earlier survivor census.
An optional `--cache` accepts build objects only when their source,
object, and compiler hashes match a successful build receipt.

What remains is a statement about each individual orbit. Even an
all-horizon CST theorem would leave open trajectories whose affine
coefficient never drops below one. The present finite theorem excludes
neither all positive cycles nor all escaping trajectories. Conditional
binary mixing and a deterministic argument forcing an eventual drop
remain unresolved; the positive-integer Collatz conjecture is unchanged.
