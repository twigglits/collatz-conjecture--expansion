# Exponential correction tails at record minima

**Status, 2026-11-21: written probability and analytic arguments,
with separate supporting kernel arithmetic and exact finite checks.
Collatz remains unresolved.** The correction and fixed-total bounds
below need no mixing. The all-total density limit uses Tao's existing
fine-scale mixing theorem. The central-total limit additionally uses
the project's written joint-mixing premise (J).

The [central-moment barrier](CENTRAL-MOMENT-BARRIER.md) concerns all
words at the central total. Record minima impose another constraint:
every reversed prefix has affine multiplier below one. This constraint
removes the large-correction mechanism behind that barrier.
It gives an unconditional exponential tail for the correction and,
with the stated mixing inputs, density bounds of every finite power
for actual record endpoints. It does not force a next record to occur.

## 1. The record constraint and the three laws

Use outermost-first gaps \(a_i\), with independent probabilities
\(\mathbf P(a_i=k)=2^{-k}\), \(k\ge1\). Put
\[
 A_j=\sum_{i\le j}a_i,\qquad L_j=3^j2^{-A_j},\qquad
 C_j=\frac13\sum_{i=1}^jL_i,\qquad
 R_n=\{L_j\le1\text{ for every }1\le j\le n\}.             \tag{1}
\]
The same rational sum \(C_n\), reduced modulo \(3^n\), is the
Syracuse offset \(F_n\). Write \(B_n=2^{A_n}C_n\), an integer.
Every nonempty prefix satisfying (1) actually has \(L_j<1\), since
a positive power of three cannot equal a positive power of two.

On full ternary Haar probability, define the subprobability densities
\[
 d_{n,t}(r)=3^n\mathbf P(F_n=r,\ R_n,\ A_n=t),\qquad
 f_n=\sum_t d_{n,t},\qquad
 g_n^R=d_{n,2n}/p_n,\quad
 p_n=4^{-n}\binom{2n-1}{n-1}.                             \tag{2}
\]
These retain the event \(R_n\); they are not normalized by its mass.

For an actual odd trajectory, reverse its chronological gap word.
If its terminal odd value is smaller than every earlier odd value,
the affine identity for each suffix forces \(L_j<1\).
This implication is already kernel checked in the
[record-minimum module](../lean/RecordMinimumTransfer.lean).
The converse needs an additive-correction margin; Section 7 supplies it.

## 2. An exponential moment without mixing

Let
\[
 r=\frac{35}{36},\qquad
 W_j=(7/4)^j(5/7)^{A_j}.
\]
The integer comparisons \(48\le49\), \(49\le50\) imply
\(\sqrt{L_j}\le W_j\), and independence gives
\[
 \mathbf EW_j
 =\left[\frac74\sum_{a\ge1}(5/14)^a\right]^j=r^j.        \tag{3}
\]
In particular
\[
 \mathbf P(R_m\setminus R_n)
 \le\sum_{j>m}\mathbf P(L_j>1)\le36r^m
                  \quad(n\ge m).                       \tag{4}
\]
The same bound applies with \(R_\infty=\bigcap_nR_n\).

There is a stronger bound for the accumulated correction. Kill the
multiplier process on its first value above one. Before killing it
has state \(z=L_j\in[0,1]\); afterward its state and future rewards
are zero. The reward on an accepted step is \(z'/3\), where
\(z'=3z/2^a\le1\). Let \(Z_n\) be its accumulated reward through
step \(n\). On \(R_n\), it equals \(C_n\).

Use the positive function \(V(z)=1+\sqrt z\), with \(V(0)=1\)
for the killed state. If \(v=\sqrt{z'}\le1\), the elementary series
bound \(e^x\le1+x/(1-x)\) for \(0\le x<1\) gives
\[
 e^{z'/72}(1+v)
 \le(1+v/71)(1+v)\le1+\frac{73}{71}v.                   \tag{5}
\]
A rejected step contributes one, which is also bounded by the last
expression using its untruncated \(z'\). Averaging over the next gap,
\[
 \mathbf E\!\left[e^{\text{reward}/24}V(\text{next state})
                         \mid z\right]
 \le1+\frac{73}{71}\frac{35}{36}\sqrt z
 \le1+\sqrt z=V(z),                                    \tag{6}
\]
since \(73\cdot35=2555<2556=71\cdot36\).
Induction at each finite horizon, starting with \(z=1\), proves
\[
 \boxed{\mathbf E e^{Z_n/24}\le2,\qquad
        \mathbf E[e^{C_n/24}1_{R_n}]\le2.}              \tag{7}
\]
There is no unbounded optional-stopping step. Infinite gap alphabets
can be obtained from finite partial sums by monotone convergence.
Consequently
\[
 \mathbf P(R_n,\ C_n>Q)\le2e^{-Q/24},\qquad
 \mathbf E[C_n^k1_{R_n}]\le2\,k!\,24^k.                 \tag{8}
\]
Here \(Q\ge0\) and \(k\) is a nonnegative integer.
These bounds are uniform in the length.

The surviving law has positive mass. Condition on \(a_1=16\).
The union bound for later crossings costs at most
\(35(7/4)(5/7)^{16}<1/2\), the last comparison being an exact
integer inequality. Hence
\[
                  \mathbf P(R_\infty)>2^{-17}.         \tag{9}
\]
No assertion about a positive integer surviving forever follows:
this is a law of independent gap words.

## 3. Almost linear transfer at each fixed total

Fix \(n,t\) with a nonempty record fibre and put
\(\lambda=3^n2^{-t}<1\). In one residue fibre, the integer
numerators \(B_n\) are distinct and congruent modulo \(3^n\).
Their increasing order therefore gives
\[
                 C_n(w_i)\ge i\lambda,\quad i=0,\ldots,M-1.
                                                               \tag{10}
\]
This uses the previously proved fixed-total numerator injection.
Among words with \(C_n\le Q\), the fibre has at most
\(1+Q/\lambda\) members. Their contribution to \(d_{n,t}\)
is at most \(1+Q\), pointwise.

For any target of Haar measure \(\delta\), splitting at \(C_n=Q\)
and applying (8) gives the unconditional bound
\[
 \int_A d_{n,t}\le(1+Q)\delta+2e^{-Q/24}.
\]
For \(0<\delta\le1\), choose \(Q=24\log(2/\delta)\). Then
\[
 \boxed{\int_A d_{n,t}
          \le\delta\,[\,2+24\log(2/\delta)\,].}          \tag{11}
\]
The constants do not depend on \(n,t\), and no mixing is used.
This improves the power \(1/2\) for this restricted word law.
It does not assert a bounded density or an exact linear bound.

For later interpolation, the rank inequality
\(M^p\le p\sum_{i=1}^M i^{p-1}\) gives
\[
 \|d_{n,t}\|_p^p
 \le p\,\mathbf E[(\lambda+C_n)^{p-1}1_{R_n,A_n=t}]
 \le2\,p!\,25^{p-1}                                    \tag{12}
\]
for every integer \(p\ge1\), by (8) and the binomial theorem.
In particular, summing its exponential series yields
\[
                  \int e^{d_{n,t}/50}\,d\lambda_3
                                  \le27/25.            \tag{13}
\]
These are bounds on the unnormalized fixed-total density. Dividing
by the probability of an arbitrarily unlikely total can change them
drastically. The central normalization is treated separately below.

## 4. All-total record densities have all finite powers

First obtain a polynomial bound, without mixing. Weighted Hölder over
totals, with weights \(1/[t(t+1)]\) summing to \(1/n\), and (12)
before its last inequality give
\[
 \|f_n\|_p^p
 \le p\,n^{1-p}
   \mathbf E[(A_n(A_n+1)(1+C_n))^{p-1}1_{R_n}]
 \ll_p n^{p-1}\qquad(p=2,3,\ldots).                    \tag{14}
\]
Indeed, Cauchy--Schwarz separates the count moment and the correction
moment. For each fixed \(k\), convexity gives
\(\mathbf EA_n^k\le n^k\mathbf Ea_1^k=O_k(n^k)\);
(8) controls the other factor. Finite partial sums followed by
monotone convergence justify the sum over totals.

Now use **Tao's external fine-scale mixing**, in the already established
form \(\|\rho_j-\rho\|_1\ll_Bj^{-B}\) for every \(B>0\).
This is the same input as Proposition 2.11 of the
[profinite note](PROFINITE-ERGODICITY.md), not premise (J).

Replace \(R_n\) by \(R_m\), \(m=\lfloor n/2\rfloor\), at a mass cost
at most \(36r^m\). For each specified prefix of length \(m\), the
remaining offset is an affine pushforward of the independent
length-\(n-m\) Syracuse law:
\[
           F_n=F_m+3^m2^{-A_m}F_{n-m}^{\rm tail}.
\]
Affine pushforward preserves the total-variation norm. Replacing
its tail density by \(\rho\) therefore costs at most
\(\|\rho_{n-m}-\rho\|_1\), after averaging over the prefix.
The resulting measures for increasing \(m\) decrease to the law
of \(F_\infty\) restricted to \(R_\infty\); (4) bounds their
remaining mass difference. Thus this limiting measure has a density
\(f^R\), and
\[
                       \|f_n-f^R\|_1\ll_Bn^{-B}.       \tag{15}
\]

To pass to higher powers without assuming their conclusion, apply
interpolation to \(f_{n+1}-f_n\): its \(L^1\) norm has every
inverse-power rate by (15), and (14) bounds its \(L^q\) norm
polynomially for any integer \(q>p\). Its \(L^p\) norms are
summable with any chosen inverse-power tail. Completeness and
uniqueness of the \(L^1\) limit prove
\[
 \boxed{f^R\in\bigcap_{1\le p<\infty}L^p,\qquad
       \|f_n-f^R\|_p\ll_{p,B}n^{-B},\qquad
       \sup_n\|f_n\|_p<\infty.}                         \tag{16}
\]
The density has mass \(\mathbf P(R_\infty)>0\); it is not the
unrestricted density \(\rho\), which is not in \(L^2\).
An \(L^\infty\) bound is not claimed.

## 5. Joint mixing survives this prefix restriction

This section assumes the written joint fixed-total premise (J) in the
[integer-horizon note](INTEGER-HORIZON-TRANSITION.md).
For a projection depth \(m\ge2\), put \(\ell=\lfloor m/2\rfloor\).
Replacing \(R_n\) by \(R_\ell\) changes the unnormalized
fixed-total measure, and its coarse lift, by \(O(r^\ell)\).

For a specified outer prefix \(w\) of length \(\ell\) and sum \(s\),
the remaining marked law has length \(n-\ell\), total \(t-s\),
and coarse depth \(m-\ell\). Apply (J) to that law, then push it
through the affine prefix map. The weights of the allowed prefixes
sum to at most one. Consequently the fixed-total law restricted
to \(R_n\) also satisfies
\[
 \sup_{n\ge m,t}\,
 d_{\rm TV}(\nu^R_{n,t},\text{its uniform lift from depth }m)
                      \ll_B m^{-B}                     \tag{17}
\]
for every \(B>0\).
The exponentially small error (4) is crucial here. This reasoning
does not extend to a general survival condition whose late failure
probability is unknown.

## 6. Central-total convergence in every finite power

Use the unconditional prefix comparisons from the
[central-density note](CENTRAL-BRIDGE-DENSITY.md):
\[
 p_n\ge1/(4n),\qquad
 \frac{\mathbf P(w\mid A_n=2n)}{\mathbf P(w)}\le4
                         \quad(|w|\le n/2),
\]
and prefix total-variation error
\(O(m^2/n+(81/128)^m)\) for \(n\ge2m+1\).
Because \(R_n\) implies \(R_m\), the coarse density satisfies
\[
                    0\le(g_n^R)^{[m]}\le4f_m.          \tag{18}
\]
Also
\[
 \|(g_n^R)^{[m]}-f_m\|_1
           \ll m^2/n+(81/128)^m+n r^m.                 \tag{19}
\]
The last term bounds \(R_m\setminus R_n\) after division by \(p_n\).

Equation (17) gives fine-scale \(L^1\) error \(O_B(nm^{-B})\).
Equation (12), divided by \(p_n\), bounds \(g_n^R\) polynomially
in every fixed \(L^q\). For \(m=\lfloor n^\varepsilon\rfloor\),
\(0<\varepsilon<1/2\), interpolation makes the fine-scale error
smaller than any prescribed inverse power in every finite \(L^p\).

For the coarse difference, (18) and (16) give a uniform \(L^q\)
bound for every \(q>p\). Interpolating (19) gives exponent
\((1-2\varepsilon)(q-p)/(p(q-1))\). Let \(q\) grow and then
let \(\varepsilon\) decrease. With (16), this proves
\[
 \boxed{\|g_n^R-f^R\|_p\ll_{p,\beta}n^{-\beta},\qquad
       \sup_n\|g_n^R\|_p<\infty
       \quad(1\le p<\infty,\ 0<\beta<1/p).}             \tag{20}
\]
This is a conditional analytic theorem using (J) and Tao's existing
input. Neither is established by the finite computations below.

## 7. From coefficient records to actual integer records

For each word use its least positive odd source \(N_w<2^{A_n+1}\)
and its actual terminal odd value
\[
 Y_w=\operatorname{oddLift}_{3^n}(F_n(w))\in[1,2\cdot3^n).
\]
Let \(E_n\) mean that \(Y_w\) is a **strict** record: it is smaller
than every earlier odd value of this trajectory.
The actual suffix identities have the form
\[
           2^{A_j}Y_w=3^j x_{n-j}+B_j,\qquad
           C_j=B_j/2^{A_j}.                            \tag{21}
\]
They show \(E_n\subseteq R_n\).

Here is a sufficient condition in the other direction. For any
integer \(0\le m\le n\), if
\[
 R_n,\qquad Y_w>2n3^m,\qquad L_j\le1/2\ (m<j\le n),
                                                               \tag{22}
\]
then \(E_n\) holds. On \(R_n\), \(C_j\le j/3\le n\).
For \(j\le m\), integrality and \(3^j<2^{A_j}\) give
\[
             2^{A_j}\le2\cdot3^m(2^{A_j}-3^j).
\]
For \(j>m\), the last condition in (22) gives
\(2^{A_j}\le2(2^{A_j}-3^j)\).
In either case, (22) implies
\(B_j<(2^{A_j}-3^j)Y_w\), so (21) forces \(Y_w<x_{n-j}\).
These margin implications are kernel checked.

The late exceptional event has unconditional probability at most
\[
 \sum_{j>m}\mathbf P(L_j>1/2)\le72r^m.                  \tag{23}
\]
This follows from \(\sqrt{L_j}\le W_j\) and Markov's inequality.
The small-endpoint set in (22) occupies at most
\(\min(1,n3^{m-n})\) of the ternary residues.
By (20), its central conditioned mass is at most
\(O(\sqrt n\,3^{(m-n)/2})\). Dividing (23) by \(p_n\) costs at
most \(4n\). Therefore
\[
 \mathbf P(R_n\setminus E_n\mid A_n=2n)
       \ll\sqrt n\,3^{(m-n)/2}+n r^m.                   \tag{24}
\]
Take \(m=\lfloor n^\varepsilon\rfloor\). The difference is smaller
than every inverse power of \(n\).

Let \(a_n\) be the central conditioned density retaining \(E_n\).
Pointwise \(0\le a_n\le g_n^R\). Interpolation of (24) with the
uniform higher norms in (20) proves that \(a_n\) has the **same**
limit and rates as in (20). Its total mass consequently tends to
\(\mathbf P(R_\infty)>0\).

For the actual central integer mark, a target set of relative size
\(\delta\) thus receives unnormalized source probability
\[
 \boxed{\mathbf P(\text{central mark},E_n,Y_w\in A)
          \le C_\eta p_n\delta^\eta
                         \quad(0<\eta<1).}             \tag{25}
\]
This allows exponents above one half because it retains the actual
record event. The unrestricted central-moment obstruction is
unchanged. The exact linear endpoint \(\eta=1\) is not proved.

## 8. Remaining pointwise gap and verification

Each \(n\) in (25) describes a different finite source population
and a specified valuation mark. The theorem does not give the law
of successive record locations of one integer, force a further
record, or bound the union over arbitrarily late passage times.
An orbit which never makes the required next record is not removed
by a theorem about endpoints that are records.
No exclusion of every nontrivial cycle or divergent orbit follows.

[RecordCorrectionTail.lean](../lean/RecordCorrectionTail.lean)
checks the rational envelope, the one-step finite probability
algebra and generic iteration, rank bounds, and the integer
record-margin tests. Square roots, the infinite geometric letter
law, the exponential series, expectations, fibre ordering, mixing,
and all analytic limits are written mathematics, not a complete
Lean formalization of (7)–(25).

[The verifier](../src/bin/verify-record-correction-tail.rs) authenticates
the preceding records, builds the new kernel module and audits its
axioms, checks exact word laws and actual canonical trajectories,
and independently computes record-correction moments by dynamic
programming. Its finite exponential checks use rational upper
bounds, not floating-point comparisons.

    cargo run --release --locked --bin verify-record-correction-tail -- --threads 16

[Verification record](../results/record-correction-tail/verification.json).
