# Successive records from one shared parity block

**Status, 2026-11-21: written conditional probability theorems,
with separate kernel comparisons and independent exact checks.
Collatz remains unresolved.** The central source population uses
Tao's external input and written premise (J). The independent-gap
population uses Tao alone, as in the
[preceding waiting-law note](RECORD-WAITING-LAW.md).
No fresh parity randomness is assumed after observing an actual record.

The previous result treated the next strict descent. Here one shared
future block controls a number of successive strict records proportional
to the original word depth. Their joint waiting times approach a
renewal law. Consequently certain histories of earlier records can
be retained, provided their probabilities are not too small.
This still allows individual exceptional trajectories.

## 1. Actual records and the comparison renewal process

Use either normalized actual record-endpoint law \(\mu_n\) of the
preceding note. Its initial endpoint \(Y\) is odd and below \(2\cdot3^n\).
We now count **shortcut records**, including even record states.
Starting at \(Y>1\), wait until the first strict descent below the
current record, then repeat from the resulting state.
Write \(D_1,D_2,\ldots\) for these waiting times.

If the orbit reaches one, set all subsequent waiting times to zero.
If a requested descent never occurs, set that and all subsequent
waiting times to infinity. At \(Y=1\), all waiting times are zero.
These conventions make every finite vector well defined without
assuming Collatz. A zero is an absorbing arrival mark, not another
strict record.

For the comparison, put \(\varepsilon_0=1\) and take
\(\varepsilon_i\), \(i\ge1\), independent and fair. Define
\[
 J_0=0,\qquad J_t=\sum_{i<t}\varepsilon_i,\qquad
 Q_t=3^{J_t}/2^t,\qquad Q_0=1.
\]
The strict descending ladder times of \(Q_t\) are its successive
new minima. The first waiting law is the previous \(\tau_*\).
All later waiting times are independent with common law
\[
 \nu=\tfrac12\delta_1+\tfrac12\mathcal L(\tau_*).          \tag{1}
\]
Indeed a fresh first bit is zero with probability one half, giving
an immediate descent, or is one and gives precisely \(\tau_*\).
The record time uses the bits strictly before that time; the bit
at the new record has not been inspected.

This independence is a fact about the comparison bits. A direct
proof fixes a finite list of waiting times and concatenates their
first-passage bit cylinders. Disjoint bit blocks have product
probabilities, so
\[
 \mathbf P(D_1^*=t_1,\ldots,D_R^*=t_R)
       =\mathbf P(\tau_*=t_1)\prod_{i=2}^R\nu(t_i).       \tag{2}
\]
The earlier exponential tail ensures that each comparison wait is
finite almost surely. Thus no unproved stopping theorem is needed
to assemble (2) into the full probability law.

Its subsequent-wait mean is
\[
 \mu=\mathbf E_\nu D=\frac{1+\mathbf E\tau_*}{2},\qquad
 3.492651852185<\mu<3.492651852190,                       \tag{3}
\]
using the preceding verified rational enclosure and written tail sum.
The first wait has the different mean \(\mathbf E\tau_*\).
This is a classical descending-ladder construction; no novelty
claim is made for the comparison renewal process.

## 2. One large-source threshold preserves every pairwise order

The existing affine lower bound gives
\[
                    y\le2^s T^s(y).                    \tag{4}
\]
If \(y>3^H\) and \(s\le H\), then
\[
                    T^s(y)>3^{H-s}.                    \tag{5}
\]
Otherwise (4) would give
\(y\le2^s3^{H-s}\le3^H\).
Apply the preceding exact descent comparison to the suffix
starting at \(T^s(y)\), with remaining horizon \(H-s\).
For every \(0\le s<t\le H\),
\[
 \boxed{
 T^t(y)<T^s(y)
 \quad\Longleftrightarrow\quad
 3^{J_t(y)}2^s<3^{J_s(y)}2^t
 \quad\Longleftrightarrow\quad Q_t(y)<Q_s(y).
 }                                                       \tag{6}
\]
Hence the entire lists of strict record times agree through \(H\).
There is no accumulated comparison error for successive records:
all comparisons use the original finite block.

[RecordRenewal.lean](../lean/RecordRenewal.lean) proves (4)–(6),
the shift identities for the orbit and odd count, and equality of
the two finite record-list programs. It imports the previous
finite-prefix comparison, without any native cutoff certificate.

## 3. The finite joint bound, including a coarse address

Let \(Z=Y\bmod3^m\), and let \(\kappa_n(m)\) be the variation
distance of \(\mu_n\) from its uniform lift at depth \(m\).
As before,
\[
 \begin{array}{ll}
 \kappa_n(m)\ll_B n m^{-B}+n^{-B},&\text{central law},\\
 \kappa_n(m)\ll_B m^{-B}+n^{-B},&\text{independent-gap law}.
 \end{array}                                             \tag{7}
\]
Set \(N=3^{n-m}\), \(M=2^{H-1}\), and
\[
 \Delta(N,M)=\frac{u(M-u)}{MN}\le\frac{M}{4N},
 \qquad u=N\bmod M.
\]
The previous joint parity theorem compares \(Z\) and the \(H-1\)
future bits with their independent product at cost
\(\kappa_n(m)+\Delta(N,M)\).
It retains the **current** coarse marginal of \(\mu_n\).

Let \(S_R^*=D_1^*+\cdots+D_R^*\). Collapse a whole waiting-time
vector to one censoring symbol when its sum exceeds \(H\),
retaining \(Z\). Equations (5)–(6) identify the actual and
coefficient record programs outside \(Y\le3^H\).
Restoring the censored vector costs at most the comparison tail
mass, exactly as in the preceding note. Therefore
\[
 \boxed{
 \begin{split}
 &d_{\rm TV}\left(
   \mathcal L_{\mu_n}(Z,D_1,\ldots,D_R),\
   \mathcal L_{\mu_n}(Z)\otimes
        \mathcal L(\tau_*)\otimes\nu^{\otimes(R-1)}
            \right)\\
 &\hspace{12mm}\le
   \kappa_n(m)+\Delta(N,2^{H-1})
       +\mu_n(Y\le3^H)+\mathbf P(S_R^*>H).
 \end{split}}                                            \tag{8}
\]
The actual law here includes zeros and infinities. Neither their
absence nor eventual actual descent is assumed in uncensoring.
For \(H\le n\), the established normalized \(L^2\) bound gives
\[
                   \mu_n(Y\le3^H)\ll3^{(H-n)/2}.          \tag{9}
\]

## 4. Two explicit bounds for the comparison clock

There is a coarse bound needing only a final odd-count tail.
Each strict record of \(Q_t\) decreases its preceding minimum by
at most a factor two. If \(H=16b\), \(b\ge1\), and \(J_H\le9b\),
then \(3^9<2^{15}\) gives \(Q_H<2^{-b}\), forcing more than
\(b\) records. The kernel proves this counting implication using
the integer grid \(3^{J_t}2^{H-t}\), its running minimum and
its record count.

With the first bit fixed to one, Markov's inequality at base \(9/7\)
therefore yields
\[
 \mathbf P(S_b^*>16b)
 \le\mathbf P\{\operatorname{Binom}(16b-1,1/2)\ge9b\}
 \le\frac78
       \left(\frac{8^{16}}{7^7\,9^9}\right)^b
 <\frac78(9/10)^b.                                     \tag{10}
\]
The cleared power comparison is kernel checked. The binomial
expectation and probability argument remain written.

A stronger explicit renewal bound uses the exact comparison
recurrence through clock \(H_0=1024\).
Put \(z=257/256\), \(r=7/9\). From the earlier tail bound, the
uncomputed exponential-moment remainder is at most
\[
 \sum_{t>H_0}z^t\mathbf P(\tau_*=t)
 \le\frac34\,z^8\,\frac{(z^8r)^{H_0/8}}{1-z^8r}.         \tag{11}
\]
To see this, group times in \((8k,8k+8]\), bound their mass by
\(\mathbf P(\tau_*>8k)\le(3/4)r^k\), and sum a geometric
series. Here \(z^8r<1\).
Exact finite rational calculations, with this written remainder,
give
\[
 \mathbf E z^{\tau_*}<41/40,\qquad
 \mathbf E_\nu z^D<2597/2560,\qquad
 \frac{(2597/2560)^4}{z^{15}}<999/1000.                  \tag{12}
\]
The second follows from (1); the last is kernel arithmetic.
Independence in (2) and Markov now give
\[
 \boxed{\mathbf P(S_{4b+1}^*>15b)
        \le\frac{41}{40}(999/1000)^b.}                   \tag{13}
\]
For small \(b\), this upper bound may exceed one. It is used
as an exponential bound for growing \(b\), not as a claim that
every finite instance is numerically informative.

## 5. A joint renewal law for linearly many records

Take
\[
 b=\lfloor n/16\rfloor,\quad R_n=4b+1,\quad H_n=15b,
 \quad m_n=\lfloor n/4\rfloor.
\]
For sufficiently large \(n\), (7)–(9) and (13) give, for every \(A>0\),
\[
 \boxed{
 d_{\rm TV}\left(
   \mathcal L_{\mu_n}(Y\bmod3^{m_n},D_1,\ldots,D_{R_n}),\
   \mathcal L_{\mu_n}(Y\bmod3^{m_n})\otimes
        \mathcal L(\tau_*)\otimes\nu^{\otimes(R_n-1)}
             \right)\ll_A n^{-A}.}                     \tag{14}
\]
Indeed the progression error is at most
\(\frac14(2^{15/16}/3^{3/4})^n\), the small-endpoint error
is \(O(3^{-n/32})\), and (13) is exponentially small.
Only the fine-scale error needs the all-orders mixing estimates.
In particular, with probability \(1-O_A(n^{-A})\), the actual
trajectory makes \(R_n\) genuine strict shortcut records within
\(H_n\) steps, without yet reaching one.

There is a more general written range:
\[
                       0<\lambda<1/\mu
                            \approx0.2863153965.        \tag{15}
\]
For \(R_n=\lfloor\lambda n\rfloor\), choose
\(\lambda\mu<c<1\), \(H_n=\lceil cn\rceil\), and the same \(m_n\).
The exponential tail of \(\nu\) makes its moment generating
function finite near zero, with logarithmic derivative \(\mu\)
at zero. Choosing a sufficiently small positive parameter and
applying Markov to (2) gives
\(\mathbf P(S_{R_n}^*>H_n)\le C e^{-\gamma n}\).
The other errors in (8) are handled as above. Thus (14) also holds
throughout (15). The mean-based range is a written Chernoff
deduction, not a new kernel probability theorem or an optimality
claim for actual Collatz records.

## 6. Which earlier record histories can now be retained?

Write \(\delta_n\) for the joint distance in (14).
Let \(1\le k<R_n\), and let \(\mathcal A\) be any event determined
by the coarse address and \(D_1,\ldots,D_k\). If its actual
probability is \(p>0\), then
\[
 \boxed{
 d_{\rm TV}\left(
    \mathcal L_{\mu_n}(D_{k+1},\ldots,D_{R_n}\mid\mathcal A),
    \nu^{\otimes(R_n-k)}\right)\le\frac{2\delta_n}{p}.
 }                                                       \tag{16}
\]
For a tail event \(B\), compare the two joint probabilities on
\(\mathcal A\cap B\), and then their masses on \(\mathcal A\).
Each change is at most \(\delta_n\); the comparison law factors
by (2). Dividing by \(p\) proves (16). The final rational division
inequality has a separate kernel check.

For every fixed \(B>0\), histories with probability at least
\(n^{-B}\) therefore retain all inverse-power error bounds,
uniformly over the chosen histories and \(k\).
This is a legitimate conditional continuation result from a
single joint approximation. It is not an assumption of independent
fresh bits on an actual deterministic orbit.

The original full valuation word is not among the retained
observables: it determines the source and its entire future.
Nor does (16) control histories with exponentially small mass.
A specified central word has mass of that smaller order, and an
all-orders inverse-power error can still contain it.
The theorem does not supply another fresh block after the initial
linear window, or prove the absence of any infinity atom for a
fixed \(n\). No individual divergent orbit or nontrivial cycle
has been excluded by this renewal estimate.

## 7. Verification boundary

[The verifier](../src/bin/verify-record-renewal.rs) authenticates the
preceding waiting-law record and its input records. It freshly
builds the affine module, the preceding comparison module and
the new renewal module, then audits the new roots.

Independent exact checks replay complete binary blocks, compare
their censored joint record vectors with the product formula (2),
check the two rational clock bounds, and compare every pairwise
order and entire record lists on explicitly large actual sources.
A separate central-population replay checks finite joint transfer
inequalities. Finite nonentry is always censored; it is never
labeled an infinite wait.

The renewal factorization, infinite exponential-moment remainder,
mixing, conditioning and asymptotic conclusions remain written.
They are not proved by a finite census or by the supporting
arithmetic roots.

    cargo run --release --locked --bin verify-record-renewal -- --threads 16

[Verification record](../results/record-renewal/verification.json).
