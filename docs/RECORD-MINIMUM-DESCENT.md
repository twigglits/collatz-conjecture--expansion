# Record minima, unrestricted passage times, and a sharper descent count

**Status, 2026-11-21: written proof with supporting kernel arithmetic
and exact finite checks. Collatz remains unresolved.** The probability
assembly, interval counting and asymptotic conclusions are not kernel
formalized and have no independent review. No novelty claim is made.

The current [power-saving note](POWER-SAVING-DESCENT.md) uses first
passages to reach polylogarithmic thresholds. This note supplies two
refinements of that route:

- First-passage transfer remains linear in target density for every
  allowed time \(N\), including \(N\) larger than the passage threshold.
  A trajectory cannot repeat a state before its first passage, and
  that improves the distortion bound.
- The one-stage error probabilities sum geometrically. This removes
  one factor of the initial binary height from the exceptional count.

In particular, with \(\zeta\) as in the earlier note and
\(r=2\zeta^2\log_2e\), the resulting written bound is

\[
 \#\{1\le x\le X:\operatorname{Col}_{\min}(x)>H\}
            \ll_\zeta X(\log X)^2H^{-r}
                \qquad(X\ge2,\ H\ge1).                    \tag{1}
\]

For every \(A>0\), it follows that a threshold \((\log_2x)^C\),
with \(C>(A+2)/r\), is reached outside a set of size
\(O(X(\log X)^{-A})\). The passage occurs in \(O_\zeta(\log x)\)
shortcut steps. For \(\zeta=1/10\), one can use
\(C>34.7(A+2)\).

The [central-moment obstruction](CENTRAL-MOMENT-BARRIER.md) is
consistent with these bounds: it concerns unrestricted marked
images, whereas these images are first entries below a threshold.
No statement here makes a survivor-conditioned future independent.

## 1. An additive bound at an odd record

Let \(x_0,\ldots,x_n=z\) be consecutive odd states, with positive
chronological valuation gaps \(a_1,\ldots,a_n\):

\[
 3x_{i-1}+1=2^{a_i}x_i,\qquad
 t=\sum_i a_i,\qquad
 2^tz=3^nx_0+G(w),
\]
\[
 G(w)=\sum_{i=1}^n3^{n-i}2^{a_1+\cdots+a_{i-1}}.
\]

If every earlier odd state is at least \(z>0\), every suffix of
\(j\) gaps, with total \(A_j\), has \(3^j\le2^{A_j}\). Reverse
the sum for the correction to obtain

\[
 \frac{G(w)}{2^t}
       =\sum_{j=1}^n\frac{3^{j-1}}{2^{A_j}}
       \le\frac n3,\qquad 3G(w)\le n2^t.                  \tag{2}
\]

The actual affine chain, its suffix inequalities and (2) are kernel
proved in [RecordMinimumTransfer.lean](../lean/RecordMinimumTransfer.lean).
A strict record \(z<x_0\) also forces \(3^n<2^t\).

For a fixed image \(z\), count sources with a record at time \(t\)
and with \(n\) earlier odd steps. Their corrections
\(G=2^tz-3^nx\) are distinct nonnegative integers in one class
modulo \(3^n\), all at most \(n2^t/3\). Thus the multiplicity \(M\)
obeys the linear bound

\[
                         3^{n+1}M\le3^{n+1}+n2^t.        \tag{3}
\]

Sorting gives the rank hypothesis of the kernel theorem
ranked_fibre_cap. Distinctness here follows directly from the
source affine identity; no word enumeration is a proof input.

For reference, if the sources are odd and lie in
\([2^{s-1},2^s)\), \(t<s\), put
\(B=3^n2^{s-t}\), \(Y=B+n\), and
\(\sigma=\lceil\log_2Y\rceil\). Then \(z<Y\), \(B\le2z\),
and (3) transfers an arbitrary odd target set of density \(\delta\)
below \(2^\sigma\) with source proportion at most \(4s^2\delta\)
for this mark. Indeed the coefficient is bounded by

\[
 \frac{4(B+n)}{2^s}+\frac{4n(B+n)}{3B}
        \le8+\frac{4s(1+s)}3\le4s^2.                     \tag{4}
\]

These finite odd-record facts are additional checks of the mechanism.
The sharper global argument below uses all shortcut states and
compares each passage directly with the original source block.

## 2. A first passage cannot repeat a state

Write \(T\) for shortcut Collatz. For \(h\ge1\) and \(x\ge h\), let

\[
 \tau_h(x)=\min\{u\ge0:T^u(x)<h\},\qquad
                  \operatorname{Pass}_h(x)=T^{\tau_h(x)}(x)
\]

when the passage exists. All states before its time \(u\) are
distinct. If \(T^i(x)=T^j(x)\) for \(i<j\le u\), applying another
\(u-j\) steps reaches \(T^u(x)\) already at time \(i+u-j<u\),
contradicting first entry. This deterministic-map argument is kernel
proved by first_entry_distinct.

Let \(v_0<\cdots<v_{k-1}\) be the odd inputs before the passage,
sorted by value. They are distinct integers at least \(h\), so
\(v_i\ge h+i\). Each factor satisfies

\[
 \frac{3v_i+1}{3v_i}
       \le\frac{3h+i+1}{3h+i}.
\]

Multiplying telescopes:

\[
 \prod_{i=0}^{k-1}\left(1+\frac1{3v_i}\right)
             \le\frac{3h+k}{3h}=1+\frac{k}{3h}.            \tag{5}
\]

The denominator-cleared product inequality, for every list satisfying
the displayed rank bounds, is the kernel theorem ordered_distortion.
Sorting the actual finite list and its permutation invariance are
written steps.

The exact product of the shortcut multipliers now gives, with
\(y=T^u(x)\),

\[
 1\le\frac{2^uy}{3^kx}
       \le1+\frac{k}{3h}\le1+\frac{u}{3h}.                \tag{6}
\]

Unlike the bound \((1+1/(3h))^k\), this remains linear when \(u/h\)
is large. There is no restriction \(u\le h\). Repeated states cannot
be discarded in a general orbit prefix; first entry is essential.

## 3. First-passage transfer for every horizon

Let \(s>\mu\ge1\), \(X=2^s\), \(h=2^\mu\), and
\(D_s=[X/2,X)\cap\mathbb Z\),
\(D_\mu=[h/2,h)\cap\mathbb Z\).
For any integer \(N\ge1\) and \(A\subseteq D_\mu\), we prove

\[
 \frac{\#\{x\in D_s:\tau_h(x)\le N,\
                   \operatorname{Pass}_h(x)\in A\}}{|D_s|}
       \le2N^2\,\frac{|A|}{|D_\mu|}.                     \tag{7}
\]

Every first passage lands in \(D_\mu\), because \(T(v)\ge v/2\).
Fix a passage time \(1\le u\le N\) and a target \(y\in D_\mu\).
For each possible odd count \(0\le k\le u\), put

\[
                  X_k=\frac{2^uy}{3^k},\qquad
                  D=1+\frac{u}{3h}.
\]

Equation (6) confines the starts with this count to
\[
                       [X_k/D,X_k]\cap[X/2,X).
\]
There are at most \(1+X_k(1-1/D)\) integers in this interval.
Only counts with \(X/2\le X_k<DX\) can occur. The \(X_k\)'s form a
geometric sequence with ratio \(1/3\). Their sum over any such
nonempty set is less than \(3DX/2\). Consequently the total number
of starts with this \(u,y\), summed over all counts, is at most

\[
 (u+1)+\frac32(D-1)X
        =u+1+\frac{uX}{2h}
        \le\frac{3uX}{2h}.                              \tag{8}
\]

The last step uses \(X\ge2h\) and \(u\ge1\); its cleared arithmetic
is passage_count_margin. The geometric sum identity is also kernel
checked, while interval cardinalities and the real rescaling remain
written.

Sum (8) over \(u\le N\), or simply use \(u\le N\) in each term.
For a fixed \(y\) the result is at most \(3N^2X/(2h)\).
After summing over \(A\) and dividing by \(X/2\), this is
\((3/2)N^2|A|/(h/2)\), which is bounded by (7).

The earlier first-passage lemma gives \(N^2\) when \(N\le h\).
Equation (7) trades a factor of two for removing that condition
entirely. No uniqueness of the odd-step count is assumed.

## 4. Summing the failures without a factor for the number of stages

Retain the notation of the current power-saving note:

\[
 b=\log_2 3,\quad
 0<\zeta<1/b-1/2,\quad
 a=b(1/2+\zeta)<1,\quad c=2\zeta^2,\quad
 N_s=\left\lceil\frac{3s}{1-a}\right\rceil.
\]

For a height \(\sigma\), set
\[
 k^*(\sigma)=\lfloor(1/2+\zeta)(\sigma-1)\rfloor,\qquad
 \sigma^+=\lceil bk^*(\sigma)\rceil+2.
\]
The one-stage exceptional set is
\[
 A_\sigma=\{y\in D_\sigma:
          M_{\sigma-1}(y)\ge2^{\sigma^+}\}.
\]
Its relative size is at most
\(\exp(-c(\sigma-1))\), by the earlier one-stage argument.
Section 6 below recalls the binomial tail proof, so no new
external analytic input is needed.

**Sharpened finite-horizon theorem.** For integers
\(s>m\ge1+3/(1-a)\),

\[
 \#\{1\le x<2^s:M_{N_s}(x)\ge2^m\}
 \le\frac{2N_s^2}{1-e^{-c}}\,2^s e^{-cm}.                 \tag{9}
\]

In particular, there is no condition \(2^{m+1}\ge N_s\).

Start a chain at any \(\sigma_0\le s\), \(\sigma_0>m\), and
iterate \(\sigma_{j+1}=\sigma_j^+\) until the first
\(\sigma_J\le m\). Above \(m\) the heights decrease strictly, and
the total allowed time
\[
                  N=\sum_{j<J}(\sigma_j-1)\le N_s.
\]
These are the same elementary scale and time calculations as in the
earlier chain; they do not require a restriction on \(N_s/2^m\).

If an original source in \(D_{\sigma_0}\) fails to reach
\(2^{\sigma_J}\) within time \(N\), it either starts in
\(A_{\sigma_0}\), or its first passage below some
\(2^{\sigma_j}\), \(1\le j<J\), occurs by time \(N\) and lands
in \(A_{\sigma_j}\). Apply (7) to each such target set, always from
the original source block. The relative number of failures is at most

\[
 e^{-c(\sigma_0-1)}
       +2N^2\sum_{j=1}^{J-1}e^{-c(\sigma_j-1)}
 \le2N^2\sum_{j=0}^{J-1}e^{-c(\sigma_j-1)}.
\]

The integers \(\sigma_j-1\) are distinct and at least \(m\).
Therefore their sum of exponentials is at most the entire geometric
tail:

\[
                \sum_{j=0}^{J-1}e^{-c(\sigma_j-1)}
                       \le\frac{e^{-cm}}{1-e^{-c}}.      \tag{10}
\]

Use \(N\le N_s\) and sum the source-block sizes over
\(m<\sigma_0\le s\). Starts below \(2^m\) are already excluded.
Since \(\sigma_J\le m\), a start surviving above \(2^m\) through
time \(N_s\) is among these failures. This proves (9).

It is crucial to compare every target with the original sources.
Multiplying a polynomial distortion loss at each stage would give
a weaker result. No Markov or independence property of the sequence
of passage locations has been used.

## 5. Consequences and scope

For \(X\ge2\), take \(s=\lceil\log_2(X+1)\rceil\) and
\(m=\lfloor\log_2H\rfloor\). If \(m\ge s\), the set in (1) is
empty. If \(m<1+3/(1-a)\), increase the implied constant in (1).
Otherwise (9) applies without an additional height/time condition.
Since \(N_s=O_\zeta(s)\) and \(e^{-cm}\le e^cH^{-c\log_2e}\),
it gives (1).

For \(x\in D_s\), use
\(m=\lfloor C\log_2(s-1)\rfloor\). Then
\((\log_2x)^C\ge2^m\), and the exceptional count in that source
block is
\[
                   O_\zeta(2^s s^{\,2-rC}).
\]
Sum dyadic source blocks to obtain the stated saving of every power
\((\log X)^{-A}\) when \(rC>A+2\).
The same proof with \(m=\lfloor\theta(s-1)\rfloor\) retains
every power saving \(X^{1-\kappa}\) with \(\kappa<r\theta\).
The time bound is still \(N_s=O_\zeta(\log x)\).

These results do not force \(H=1\). At a fixed threshold, the upper
bound (1) eventually exceeds \(X\). The two powers of \(\log X\)
come from passage-time multiplicity and the possible distortion
within a time class. Their removal would require further information
about the actual passage law.

## 6. The binomial input and the finite arithmetic

The parity bijection makes the odd-step count over one complete
binary source period exactly \({\rm Binom}(L,1/2)\).
For \(\lambda\ge0\),
\[
 {\mathbb E}\exp(\lambda(B-L/2))
           =\cosh(\lambda/2)^L\le\exp(L\lambda^2/8).
\]
The inequality follows by integrating
\((\log\cosh u)'=\tanh u\le u\).
Markov's inequality with \(\lambda=4\zeta\) gives
\({\mathbb P}(B-L/2\ge\zeta L)\le e^{-2\zeta^2L}\).
This is the real-variable binomial input; it is written, not a
kernel theorem.

For independent exact checks, the module also certifies
\(11\cdot10^{20}<10\cdot9^9 11^{11}\).
The corresponding rational exponential moment gives a weaker tail
bound with rate \(1/220\) at \(\zeta=1/20\), checked without
floating-point comparisons at finitely many lengths.
The kernel record-transfer roots use only ordinary arithmetic and
the actual affine chain, not this analytic tail bound.

Run:

    cargo run --release --locked --bin verify-record-minimum-transfer -- --threads 16

The [verification record](../results/record-minimum-transfer/verification.json)
separates the 21 kernel roots, complete finite word and source checks,
selected larger sources, first-passage checks including \(N>h\),
and rational stage-sum checks. The real interval argument, sorting,
probability assembly and asymptotic deductions remain written.

The current power-saving files were produced by concurrent work and
are left unchanged here. This note independently derives the
unrestricted-horizon transfer and records the improvement to the
stage sum. It does not fill or override that note's independent-review
field.

No argument here establishes a drop for every positive start,
excludes every nontrivial positive cycle, or excludes every divergent
orbit. The original Collatz goal remains open.
