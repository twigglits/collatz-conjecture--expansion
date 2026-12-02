# Descending record populations with singular ternary profiles

**Status, 2026-11-21: written probability and counting theorems,
supported by separate kernel arithmetic and exact finite checks.
Collatz remains unresolved.** No Tao mixing theorem or premise (J)
is needed for the results in this note. These are obstructions to
a uniform fine-scale restart, not counterexamples to Collatz.

The [scale-mixing theorem](RECORD-SCALE-MIXING.md) shows that
retaining accumulated clock and odd count is necessary to remove
a square-root dependence. Retaining those marks does not supply
uniform fine-digit control over all histories. We exhibit a biased
law whose coefficient-record blocks descend, but whose stationary
ternary law is singular. A new atom bound transfers this obstruction
to actual canonical integer-record populations.

At the explicit word depth \(n=2^{20}\), that actual population's
endpoint law is at total-variation distance greater than
\(1-2^{-400}\) from the uniform lift of its own residue law at
depth \(m=8192\). This is a written finite-parameter theorem with
kernel-checked constants; the enormous population is not enumerated.

## 1. The biased law and the two different counters

Fix
\[
             p=5/8,\quad q=3/8,\quad \theta=1/32,
                         \rho=9999/10000.
\]
Sample independent positive valuation gaps with probabilities
\(p q^{a-1}\). A word of length \(n\) and total \(t\) has
probability \(p^nq^{t-n}\).
Use the previous outermost-first notation
\[
 A_j=\sum_{i\le j}a_i,\quad
 L_j=3^j2^{-A_j},\quad C_j=\tfrac13\sum_{i\le j}L_i,\quad
 R_n=\{L_j<1:1\le j\le n\}.
\]
Its ternary series is
\(F_n=\sum_{j=1}^n3^{j-1}2^{-A_j}\pmod{3^n}\).
The corresponding actual canonical source follows the reversed,
chronological word and ends at its least positive odd
representative \(Y_w<2\cdot3^n\).
Let \(E_n\) mean that this endpoint is smaller than every previous
odd state of that actual trajectory. As before, \(E_n\subset R_n\).

Here \(n\) counts valuation letters. Later \(r\) will count
successive first odd coefficient-record blocks; these are different
counters.

The mean logarithmic coefficient drift per letter is negative,
because
\[
          3^5<2^8,\qquad
          \log3-p^{-1}\log2<0.
\]
Nevertheless the entropy supplied per ternary digit is insufficient:
\[
  H_2(p)-p\log_2 3<0
       \quad\Longleftrightarrow\quad 2^{24}<5^5\,3^8.    \tag{1}
\]
Both strict integer inequalities are kernel checked.
The concrete covering proof below avoids relying only on this
entropy interpretation.

## 2. Positive coefficient-record mass with explicit constants

The exact fractional moment is
\[
 \mathbf E(3\,2^{-a})^\theta
     =\frac{5\,3^{1/32}}{8\,2^{1/32}-3}<\rho<1.         \tag{2}
\]
For example, the rational bounds with denominator \(10^{12}\)
\[
 3^{1/32}<1034927767080/10^{12},\qquad
 1021897148654/10^{12}<2^{1/32}
\]
and the cleared comparison with \(\rho\) are kernel proved.
Consequently \(\mathbf E L_j^\theta\le\rho^j\).

There is also a useful uniform lower bound
\[
                  q_\infty:=\mathbf P(R_\infty)>1/512. \tag{3}
\]
To see it, first take \(a_1=2\), of probability \(15/64\).
Then \(L_1^\theta=(3/4)^{1/32}<119/120\), by the kernel
inequality \(3\cdot120^{32}<4\cdot119^{32}\).
The future nonnegative product \(L_j^\theta\) is a supermartingale
by (2). Stopping at its first value at least one and at a finite
cutoff bounds the probability of such a hit by its starting value.
Letting the cutoff increase gives conditional escape probability
greater than \(1/120\). Thus
\((15/64)(1/120)=1/512\), proving (3).
The stopping and limiting probability argument is written.

Useful consequences are
\[
\begin{split}
 \mathbf P(R_n\setminus R_\infty)
      &\le \frac{\rho^{n+1}}{1-\rho},\\
 \mathbf P(\exists j>s:L_j>1/2)
      &\le \frac{2\rho^{s+1}}{1-\rho}
       =20000\,\rho^{s+1}.                             \tag{4}
\end{split}
\]
They follow from Markov's inequality and a geometric sum.

The maximum-split proof in
[record stationarity](RECORD-STATIONARITY.md) applies unchanged
to these product weights, which are preserved by reversal.
The normalized law
\[
                  \sigma_p=\mathcal L(F_\infty\mid R_\infty)
\]
is stationary for the first-record affine maps with block weights
\[
                    P_p(w)=p^{k(w)}q^{a(w)-k(w)}.       \tag{5}
\]
These weights sum to one. Indeed the first forward coefficient
record's odd count \(K\) satisfies
\(\mathbf P(K>j)\le\mathbf P(L_j\ge1)\le\rho^j\).
The same affine coupling forgets every initial residue modulo
\(3^m\) after \(m\) blocks. The finite renewal identity also gives
\(q_\infty=1/\mathbf E_p K\).
Wald's elementary nonnegative sum gives
\(\mathbf E_p A=\mathbf E_p K/p<\infty\).
These measure identities remain written.

## 3. A pointwise atom bound using the record correction

Put \(h_n=\min\{t:3^n<2^t\}\). At a fixed total \(t\), the
numerator \(B_n=2^t C_n\) identifies the positive word.
In a single residue fibre it has spacing at least \(3^n\).
On \(R_n\), \(C_n\le n/3\), so the number of words in any such
fibre is at most
\[
                       1+\frac{n\,2^t}{3\,3^n}.
\]
The numerator injection and finite rank bound are kernel inputs.
Multiplying by \(p^nq^{t-n}\) and summing \(t\ge h_n\) gives,
for every odd representative \(y\),
\[
\begin{split}
 \mathbf P(Y_w=y,R_n)
 &\le (p/q)^n\left[
       \frac{q^{h_n}}{1-q}
       +\frac{n(2q)^{h_n}}{3\,3^n(1-2q)}\right]\\
 &\le \left(\frac85+\frac{8n}3\right)c_0^n,\qquad
                       c_0=\sqrt{75/512}<1.            \tag{6}
\end{split}
\]
For the second line, \(2^{h_n}<2\cdot3^n\) and
\(\log_2 3>3/2\), so
\((p/q)^nq^{h_n}\le(pq^{1/2})^n=c_0^n\).
The sum converges because \(2q=3/4<1\).

This controls the mass of an individual residue without asserting
a uniformly bounded density relative to ternary Haar measure.
In fact the latter will fail.

## 4. Transfer to actual canonical integer records

The previous record-margin argument says that \(E_n\) holds if
\[
 R_n,\qquad Y_w>2n3^s,\qquad L_j\le1/2\quad(s<j\le n).
\]
It uses the full affine additive term and is valid for these
canonical integer trajectories, independently of the sampling law.
There are at most \(n3^s+1\) small odd endpoints. Combining
(4) and (6) proves
\[
 \mathbf P(R_n\setminus E_n)\le\eta_{n,s}
 :=(n3^s+1)\left(\frac85+\frac{8n}3\right)c_0^n
                         +20000\,\rho^{s+1}.           \tag{7}
\]
For \(n=2s\), a convenient simpler version is
\[
 \eta_{n,s}
   <4(n+1)^2\,2^{-s}+20000\,\rho^{s+1}.                 \tag{8}
\]
Here \(3c_0^2=225/512<1/2\).
Thus the coefficient/actual record discrepancy tends to zero
exponentially, with no mixing theorem.
In particular the actual event has positive mass for large \(n\).
Write
\[
                   \mu_n^p=\mathcal L(Y_w\mid E_n).
\]
This is a weighted law on actual canonical integer sources.
Their source cutoff varies with the word; it is not uniform
sampling from a fixed interval of positive integers.

The actual law is also close at its full ternary depth to the
singular stationary law:
\[
 d_{\rm TV}(\mu_n^p,\sigma_p\bmod3^n)
 \le512\left(\eta_{n,\lfloor n/2\rfloor}
                       +\frac{\rho^{n+1}}{1-\rho}\right) \tag{9}
\]
whenever \(E_n\) has positive probability.
Indeed \(E_n\) and \(R_\infty\) are subsets of \(R_n\).
For nested events the conditional-law distance is bounded by the
relative mass removed. Project to \(F_n\), using
\(F_\infty\bmod3^n=F_n\), and apply (3)--(4).

## 5. Small Haar covers carry almost all the biased mass

Take \(n=8b\). Let \(\mathcal B_n\) be the residues modulo \(3^n\)
coded by words of length \(n\) and total at most \(13b\).
Every such word has probability at least
\[
                    (5/8)^{8b}(3/8)^{5b}.
\]
Since their total probability is at most one, their number, and
hence the number of distinct coded residues, gives
\[
 \lambda_3(\mathcal B_n)\le\beta^b,\qquad
       \beta=\frac{2^{39}}{5^8\,3^{13}}<9/10.           \tag{10}
\]
This is only a counting bound; collisions make the cover smaller.

For \(z=40/39\), one geometric gap satisfies
\(\mathbf E z^a=25/24\). Markov's inequality gives
\[
 \mathbf P(A_n>13b)\le\alpha^b,\qquad
 \alpha=\frac{(25/24)^8}{(40/39)^{13}}
       =\frac{5^3\,3^5\,13^{13}}{2^{63}}<399/400.       \tag{11}
\]
All constants and their reductions are kernel checked.
Consequently
\[
 \sigma_p(\mathcal B_n)\ge1-512\alpha^b,\qquad
 \mu_n^p(\mathcal B_n)\ge1-\frac{\alpha^b}{\mathbf P(E_n)}.
                                                               \tag{12}
\]

The covers have summable Haar masses, while their complements have
summable \(\sigma_p\) masses. The set of points lying in all but
finitely many covers therefore carries \(\sigma_p\) and has Haar
measure zero. This proves singularity directly.

Let \(\overline\nu^{\,m}\) denote the uniform lift of a law's own
projection from depth \(m\) to depth \(n\). Its Haar density is
at most \(3^m\), for any original law \(\nu\).
Testing the cover in total variation gives
\[
\begin{split}
 d_{\rm TV}(\sigma_p\bmod3^n,\overline{\sigma_p}^{\,m})
     &\ge1-512\alpha^b-3^m\beta^b,\\
 d_{\rm TV}(\mu_n^p,\overline{\mu_n^p}^{\,m})
     &\ge1-\frac{\alpha^b}{\mathbf P(E_n)}-3^m\beta^b.
\end{split}                                                   \tag{13}
\]
In particular the distance tends to one at every fixed \(m\).
It also tends to one for \(m=\lfloor b/16\rfloor\), because
\(3\beta^{16}<9/16<1\).
Thus even a growing coarse address cannot supply a uniform lift
for these descending record populations.

## 6. An explicit finite parameter instance

Set
\[
                  n=2^{20},\quad s=n/2,\quad
                  b=n/8,\quad m=n/128=8192.
\]
The following modest-size integer power comparisons are checked
in the kernel:
\[
\begin{gathered}
 \rho^{256}<39/40,\quad (39/40)^{64}<1/4,\\
 (399/400)^{256}<8/15,\quad (8/15)^{16}<2^{-14},\\
 3(9/10)^{16}<9/16,\quad (9/16)^8<2^{-6}.
\end{gathered}
\]
As \(s=32\cdot16384\), they give \(\rho^s<2^{-64}\).
Also \(4(n+1)^2<2^{44}\) and \(s>108\).
Equation (8) now implies
\[
 \mathbf P(R_n\setminus E_n)<20001\,2^{-64}<1/1024,
                   \qquad \mathbf P(E_n)>1/1024.
\]
Since \(b=32\cdot4096=16m\) and \(m=8\cdot1024\),
\[
       1024\alpha^b<2^{-438},\qquad
                       3^m\beta^b<2^{-6144}.
\]
Applying (13) proves the explicit conclusion
\[
\boxed{
 d_{\rm TV}(\mu_{2^{20}}^{\,5/8},
           \overline{\mu_{2^{20}}^{\,5/8}}^{\,8192})
                         >1-2^{-400}.}                 \tag{14}
\]
The final power comparison is kernel proved without expanding a
million-letter word. The covering, probability and integer-record
arguments connecting these constants are written, not a complete
Lean formalization of (14).

## 7. Keeping total clock and odd count cannot remove every obstruction

Consider \(r\) independent first-record blocks and retain
\(S_r=(A,K)\), their accumulated clock and odd count.
For a block tuple with those marks, its fair weight is \(2^{-A}\)
and its biased weight is \(p^Kq^{A-K}\).
Both are constant on the mark fibre. Therefore the conditional
tuple law, and every conditional endpoint law, are exactly the same:
\[
       \mathcal L_{1/2}(W\mid S_r=(A,K))
                 =\mathcal L_{5/8}(W\mid S_r=(A,K)).    \tag{15}
\]
This is finite weight cancellation, not a Gibbs-conditioning or
local-limit approximation.

Take \(r=n=8b\), so every block tuple forgets its initial state
modulo \(3^n\). Let \(\nu_s^n\) be the common endpoint law in
the mark fibre \(s\), and let \(w_s=\mathbf P_p(S_r=s)\).
The biased mixture is exactly \(\sigma_p\bmod3^n\).
Uniform lifting is linear and TV is convex, so (13) implies
\[
 \sum_s w_s\left[
       1-d_{\rm TV}(\nu_s^n,\overline{\nu_s^n}^{\,m})\right]
                 \le512\alpha^b+3^m\beta^b.            \tag{16}
\]
Thus for most marks under the biased law the conditional fine-scale
distance is arbitrarily close to its maximum, even though the
conditional laws in (15) also occur in the fair model.

These marks are exponentially rare under the fair block law.
Indeed the biased strong law and
\(\mathbf E_p K=p\mathbf E_p A\) give
\(K/A\to5/8\). In particular \(5K\ge3A\) with biased probability
tending to one. On this region the likelihood ratio obeys
\[
 R=\frac{p^Kq^{A-K}}{2^{-A}}
       =\frac{5^K3^{A-K}}{4^A},\qquad
          R^5\ge(1125/1024)^A.
\]
Each record block takes at least two shortcut steps, so \(A\ge2r\).
Summing the inverse likelihood ratio yields
\[
        \mathbf P_{1/2}(5K\ge3A)
                  \le(1024/1125)^{2r/5}.              \tag{17}
\]
The power redistribution and \(1125>1024\) are kernel checked.
Equations (16)--(17) give mark fibres with nearly maximal
fine-scale failure inside an exponentially rare fair-model event.
They do not contradict an unnormalized all-orders estimate such
as premise (J), whose error can absorb exponentially small masses.

## 8. Consequence for the ongoing proof attempt

The obstruction already occurs among strictly descending record
blocks and among actual canonical integer records. A uniform
normalized fine-digit theorem for every retained clock/count
history is therefore false. Typical fair marks may still admit a
useful conditional tilted law, but that cannot be extended
unchanged to all histories.

The biased source law here is explicitly chosen and does not
describe every deterministic Collatz orbit. Its singular endpoint
profile proves neither nonconvergence nor a nontrivial cycle.
No individual positive integer is forced to reach one by these
population results. A complete proof still needs control of the
rare histories, or a pointwise argument that bypasses this
averaging method.

## 9. Verification scope

[RecordTiltSingularity.lean](../lean/RecordTiltSingularity.lean)
imports the existing numerator injection and record-margin
arithmetic, and checks the new rank, root, drift, cover, geometric,
weight-cancellation and explicit-depth constants. No native
certificate is used in those roots.

The independent Python verifier checks exact word fibres and
actual canonical trajectories, the biased mass bounds and
generating functions, the small finite covering examples, and
retained-mark conditional identities and convexity bounds.
It separately rechecks the arithmetic chain for (14).
It does not enumerate the depth-\(2^{20}\) population, prove an
infinite stopping theorem, or formalize singularity in Lean.

The earlier [profinite entropy discussion](PROFINITE-ERGODICITY.md)
provides context for biased Syracuse laws. The proof here supplies
explicit constants and an actual-record transfer; it imports no
new external analytic theorem. The exploratory conditioning
literature search did not supply an assumption used above.

Run cargo run --release --locked --bin verify-record-tilt-singularity -- --threads 16.
See the [verification record](../results/record-tilt-singularity/verification.json)
for exact finite counts and the separation of evidence.
