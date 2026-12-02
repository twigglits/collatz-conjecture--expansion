# Stationarity at odd records and the limit of restarting

**Status, 2026-11-21: written probability identities and conditional
finite-population consequences, with separate kernel arithmetic.
Collatz remains unresolved.** The stationary stochastic law below
is an unconditional written construction. Its density bounds use
Tao; the actual central-population application additionally uses
written premise (J). It is not an invariant probability law for
deterministic positive-integer Collatz.

The [joint renewal theorem](RECORD-RENEWAL.md) controls several
records using one future parity block. This note identifies a
stationary law at **odd** records, proves exact loss of the initial
ternary address in its stochastic model, and transfers that loss
to actual record populations. A separate support argument shows
why this does not permit restarting the entire finite endpoint law.

## 1. Split a reversed record word at its largest multiplier

Use independent gaps of probabilities \(2^{-a}\), \(a\ge1\), and
the outermost-first quantities
\[
 A_j=a_1+\cdots+a_j,\quad L_j=3^j2^{-A_j},\quad
 C_j=\frac13\sum_{i=1}^jL_i,\quad
 R_j=\{L_i<1:1\le i\le j\}.
\]
Positive powers of three and two cannot be equal. Thus the strict
condition here is the earlier coefficient-record constraint.
Write \(q_j=\mathbf P(R_j)\), \(q_\infty=\mathbf P(R_\infty)>0\).
The preceding envelope bound implies \(L_j\to0\) almost surely.
For example, \(\sum_j\mathbf P(L_j>\epsilon)<\infty\) for every
positive rational \(\epsilon\).

On \(R_\infty\), the largest member of \(L_1,L_2,\ldots\) is
attained at a unique finite index \(k\): attainment follows from
convergence to zero, and equality of two multipliers would equate
a positive power of three with a power of two.
Reverse the first \(k\) letters. Their chronological prefix
multipliers are \(L_k/L_{k-i}\), \(i<k\), all greater than one;
their final multiplier is \(L_k<1\).
Hence this reversed block is a **first odd coefficient descent**.
The tail after \(k\), rescaled by \(L_k\), satisfies \(R_\infty\)
again. Conversely, any such first-descent block followed by a
record tail reconstructs exactly this largest-multiplier split.

Let \(\mathcal D\) be the chronological first-descent blocks.
For \(w\in\mathcal D\), write \(k(w)\) for its number of odd steps,
\(a(w)\) for its total shortcut clock, and \(p_w=2^{-a(w)}\).
Its affine map is
\[
 \Phi_w(x)=3^{k(w)}2^{-a(w)}x+C(w^{\rm rev}).              \tag{1}
\]
The prefix and tail letters are independent, and reversal preserves
their product weights. Thus the split gives the exact measure identity
\[
 \boxed{\rho_R=\sum_{w\in\mathcal D}p_w(\Phi_w)_*\rho_R,}
 \qquad
 \rho_R=\mathcal L(F_\infty\mid R_\infty),                 \tag{2}
\]
on \(\mathbb Z_3\). Here \(F_\infty\) is the convergent ternary
offset series. The first-descent probabilities sum to one:
the geometric multiplier walk has negative drift; alternatively,
the partition above and \(q_\infty>0\) give that normalization.

The same partition preserves the joint real/ternary series
\((C_\infty,F_\infty)\) conditioned on \(R_\infty\).
The previous correction-tail result bounds its real coordinate
exponentially. This is a law for randomly chosen rational affine
maps; these maps need not send a given integer to an integer.

The finite version, splitting the maximum among \(L_1,\ldots,L_N\),
gives for the unnormalized offset measures
\[
 f_N^R=\sum_{\substack{w\in\mathcal D\\k(w)\le N}}
       p_w(\Phi_w)_* f_{N-k(w)}^R,\qquad f_0^R=\delta_0.  \tag{3}
\]
This identity also holds with the total valuation retained and
convolved between block and tail. It is checked independently on
finite word families; the infinite partition is a written proof.

## 2. The record mass has an explicit normalization

Let \(K=k(w)\) under the first-descent block law. Taking masses
in (3) gives the elementary renewal identity
\[
 q_0=1,\qquad q_N=\sum_{k=1}^N\mathbf P(K=k)q_{N-k}.      \tag{4}
\]
For \(0<z<1\), its generating functions satisfy
\(Q(z)=1/(1-P(z))\). Since \(q_N\to q_\infty\),
\((1-z)Q(z)\to q_\infty\).
Also
\((1-P(z))/(1-z)\to\mathbf E K\), by the nonnegative
geometric sum for each integer \(K\). The expectation is finite,
since \(\mathbf P(K>j)\le(35/36)^j\).
Consequently
\[
                         q_\infty=1/\mathbf E K.        \tag{5}
\]

Let \(\tau_*\) be the preceding shortcut first-drop time with an
initial odd bit. After that first drop, wait through a fresh run
of zero bits until the next odd state. If \(G\) is the run length,
then \(\mathbf P(G=g)=2^{-g-1}\), independently of \(\tau_*\).
No further odd input occurs during those extra steps. Thus the
first odd-record block has shortcut clock and odd count
\[
                  A=\tau_*+G,\qquad K=J_{\tau_*}.        \tag{6}
\]
For \(i\ge1\), the event \(\tau_*>i\) is determined before
inspecting bit \(i\). Summing its contribution to \(J_{\tau_*}\)
therefore gives
\[
 \mathbf E K=1+\tfrac12\sum_{i\ge1}\mathbf P(\tau_*>i)
             =\frac{1+\mathbf E\tau_*}{2},\qquad
 \mathbf E A=1+\mathbf E\tau_*.
\]
With the preceding exact recurrence and written tail enclosure,
\[
 \boxed{q_\infty=\frac{2}{1+\mathbf E\tau_*},\qquad
 0.2863153965297<q_\infty<0.2863153965302.}                \tag{7}
\]
This is a probability of the coefficient constraint in the
independent-gap model, not a probability of Collatz convergence.
It sharpens the earlier lower bound \(q_\infty>2^{-17}\).

## 3. Exact forgetting modulo a ternary power

Choose successive blocks independently with probabilities \(p_w\),
and apply their maps (1). Each block has \(k(w)\ge1\).
Couple two starting states using the same blocks. Their difference
after \(r\) blocks is
\[
       3^{k(w_1)+\cdots+k(w_r)}
           2^{-a(w_1)-\cdots-a(w_r)}(x-y).               \tag{8}
\]
It vanishes modulo \(3^m\) whenever \(r\ge m\).
Therefore, after \(m\) blocks, the residue law is independent of
the initial state and is exactly \(\rho_R\bmod3^m\), by (2).
This also proves uniqueness of the stationary ternary law:
any stationary measure has those same finite projections.

[RecordStationarity.lean](../lean/RecordStationarity.lean)
checks affine composition, the degree gained per block, and
equality of the resulting residues after sufficiently many blocks.
For each finite modulus, powers of two are replaced by their
integer inverses. The kernel proof does not formalize a stochastic
kernel or a measure on \(\mathbb Z_3\).

The [previous record-density theorem](RECORD-CORRECTION-TAIL.md)
identifies the density of \(\rho_R\) as \(f^R/q_\infty\), in every
finite \(L^p\), using Tao's input. Stationarity and uniqueness
themselves do not require the density theorem or premise (J).

## 4. Forgetting in actual finite record populations

Take either preceding actual endpoint law \(\mu_n\). Let \(Y_r\)
be the endpoint of its \(r\)th subsequent strict **odd** record.
Use a cemetery mark if that record never occurs, including a
request for another record after reaching one.
Put \(Z_0=Y\bmod3^m\).

The joint future-parity bound retains \(Z_0\) and \(H\) fresh
bits, including the parity at an odd block's endpoint. If
\(Y>3^H\), the all-pairs comparison makes the actual and
coefficient odd-record programs agree through clock \(H\).
For \(r\ge m\), (8) then gives
\[
 \begin{split}
 &d_{\rm TV}\bigl(\mathcal L_{\mu_n}(Z_0,Y_r\bmod3^m),\
       \mathcal L_{\mu_n}(Z_0)\otimes(\rho_R\bmod3^m)\bigr)\\
 &\quad\le \kappa_n(m)+\Delta(3^{n-m},2^H)
            +\mu_n(Y\le3^H)+\mathbf P(A_1+\cdots+A_r>H).
                                                               \tag{9}
 \end{split}
\]
The comparison clocks \(A_i\) are independent copies of (6).
Censoring and restoring the endpoint costs at most the comparison
tail probability. The actual cemetery mark is retained.
The initial coarse law is not replaced by its limiting law.

For \(z=257/256\), the previous verified moment bound gives
\[
 \mathbf E z^A=\frac{\mathbf E z^{\tau_*}}{2-z}
       <1312/1275,\qquad
 \frac{(1312/1275)^2}{z^{15}}<999/1000.                  \tag{10}
\]
The rational comparisons are kernel checked; the expectation
factorization and geometric series are written.
Choose
\[
 b=\lfloor n/16\rfloor,\qquad r=m=2b,\qquad H=15b.
\]
The clock error is at most \((999/1000)^b\); the small-endpoint
error is \(O(3^{-n/32})\); the progression error is at most
\(\frac14(2^{15/16}/3^{7/8})^n\).
The earlier fine-scale bounds control the remaining term.
Hence, for every \(B>0\),
\[
 \boxed{
 d_{\rm TV}\bigl(\mathcal L_{\mu_n}(Z_0,Y_{2b}\bmod3^{2b}),\
       \mathcal L_{\mu_n}(Z_0)\otimes(\rho_R\bmod3^{2b})\bigr)
                                      \ll_B n^{-B}.}    \tag{11}
\]
The central population uses Tao and written (J); the independent-gap
population uses Tao alone. This removes the finite central bias
at these later residues without asserting an all-orders rate for
the initial coarse marginal.

## 5. Why the whole endpoint law cannot be restarted this way

Suppose the continuation has taken \(j\ge1\) more odd steps and
ends at a new record \(Y'\). Since the old endpoint was below
\(2\cdot3^n\), the new one also lies below that bound.
When viewed at the extended word depth \(N=n+j\), its distribution
\(\alpha_{n,j}\) is supported on at most \(3^n\) odd representatives
out of \(3^{n+j}\). For its normalized density \(g\),
\[
       \|g\|_p\ge3^{j(1-1/p)}\quad(p>1),\qquad
       \|g\|_2^2\ge3^j.                                 \tag{12}
\]
These are elementary support and Holder bounds, independent of
mixing. Thus the uniform density bounds of fresh canonical
populations do not persist at the extended word depth.

Under the earlier density dependencies, a fresh canonical
record law \(\mu_{n+j}\) has uniformly bounded \(L^p\) densities.
Testing the small interval supporting \(\alpha_{n,j}\) gives
\[
 d_{\rm TV}(\alpha_{n,j},\mu_{n+j})
       \ge1-C_p3^{-j(1-1/p)}.                           \tag{13}
\]
If the extension also has central total \(2j\), its canonical
source is still the original smaller source. The full affine
identity and the record correction \(C_N\le N/3\) give the
stronger endpoint restriction
\[
                Y'<2\,3^N4^{-j}+N/3.                  \tag{14}
\]
The cleared finite inequality is kernel checked. Conditioning
a fresh law on this source restriction can therefore cost an
exponential factor; the polynomial-probability history theorem
does not cover it automatically.

For example, exact continuation from depth \(n=8\) by \(j=2\)
central odd steps retains 305 word weights at 247 endpoints.
Its TV distance from the fresh depth-10 record law is approximately
0.9852493. This finite illustration is not the proof of (12)–(13).

There is no conflict between (11) and (12): coarse residues can
have their stationary law while the full distribution occupies a
small part of the larger integer range. A further restart needs
control at the changing real height and on the appropriate finer
residues. That estimate, elimination of individual exceptional
histories, and the full Collatz conjecture remain open.

## 6. Verification

[The verifier](../src/bin/verify-record-stationarity.rs) authenticates the
existing records, rebuilds the new kernel closure, and independently
checks finite maximum splits, the valuation-retaining renewal
identity, first odd-record block clocks, finite-modulus stationary
kernels, exact forgetting, and continued actual record populations.
Its finite truncations retain explicit missing-mass bounds.

The infinite partition, renewal limit, moment identities, density
arguments and actual asymptotic transfer remain written. No finite
nonentry is interpreted as an infinite wait.

    cargo run --release --locked --bin verify-record-stationarity -- --threads 16

[Verification record](../results/record-stationarity/verification.json).
