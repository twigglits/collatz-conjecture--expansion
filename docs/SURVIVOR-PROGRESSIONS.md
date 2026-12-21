# Long stopping times in arithmetic progressions after a prescribed parity prefix

**Written argument, 21 December 2026.** The result estimates counts in a
family of starts. It leaves both a single divergent orbit and nontrivial
positive cycles open. The analytic proof has no independent review here.

Let \(T(x)=x/2\) for even \(x\) and \(T(x)=(3x+1)/2\) for odd \(x\).
Write \(\beta=\log_2 3\), and use natural logs without subscripts. Set
\[
                   F(t)=\frac{(\log t)^2}{\log\log t}.
\]
A word is read in time order. Its height after \(i\) letters is
\(\beta k_i-i\), where \(k_i\) is the number of ones so far. A coefficient
survivor has positive height after each nonempty prefix.

## 1. Results

Fix a finite set of odd primes \(\mathcal P\) and a real \(A\ge1\).
Use odd steps of progressions of the following form, with \(b\) a positive
odd integer and \(r_p\) nonnegative integers.
\[
  q=b\prod_{p\in\mathcal P}p^{r_p},\qquad
  b\le 2^{\sqrt t},\qquad r_p\le \exp((\log t)^A).                 \tag{1}
\]
The set can be empty. All estimates below are uniform, for sufficiently
large \(t\), with constants depending at most on \(\mathcal P,A\).

**Theorem 1.** Start with any height \(x\ge0\). Allow the first \(t\)
bits to vary with exactly \(k\) ones, \(t/4\le k\le3t/4\). Append **any
fixed** word \(v\) of length \(s\le\sqrt t\), possibly empty. Let \(W\)
be the resulting words whose height, including \(x\), stays strictly
positive after each of the first \(t\) bits. One may impose any further
height tests in \(v\), since these depend only on \(x,k,v\).
Assume \(W\ne\varnothing\). For a word \(B\) of weight \(k\), use
the affine offset at its one positions \(i_\nu\), indexed from zero,
\[
               C_B=\sum_{\nu=0}^{k-1} 2^{i_\nu}3^{k-1-\nu}.
\]
Thus \(2^t T^t n=3^k n+C_B\) when \(B\) is the first \(t\) parities.
For any integer \(a\), test the first \(t+s\) parities of
\[
                              a+qy
\]
as \(y\) ranges over an interval of \(J\) consecutive integers. Count indices
whose parity word belongs to \(W\). For some \(c>0\), if \(2^{t+s}e^{-cF(t)}\le J\le2^{t+s}\), the count is
\[
                \frac{J|W|}{2^{t+s}}\big(1+O(e^{-cF(t)})\big).    \tag{2}
\]
Moreover for any positive \(M\le e^{c\sqrt t}\) coprime to 6 and any residue
\(b_1\bmod M\), additionally requiring \(C_B\equiv b_1\bmod M\)
for the variable part \(B\) divides the main term by \(M\), with
the same relative error. No coprimality of \(q\) with \(M\) is needed.

Here \(x\) is additive slack on the log scale. No probability assumption
on \(a\) or the prescribed bits is involved. In a full period in \(y\)
the count without the offset condition is exactly \(|W|\) by the
parity bijection. The [denominator note](RATIONAL-CYCLE-DENOMINATORS.md)
uses the larger range for \(M\) to count simultaneous cancellations in
the rational cycle equation.

**Prescribed prefix.** Suppose \(u\) is any coefficient survivor of
length \(d\le \exp((\log t)^A)\), also allowing the empty word. Let
\(r\) be its weight, \(x=\beta r-d\), and \(N_u\) its least nonnegative
source modulo \(2^d\). Take starts
\[
                   n=N_u+2^d(a_0+b_0 y).
\]
For any odd \(b_0\) as in (1), the count with prefix \(u\), middle
weight \(k\), suffix \(v\) and coefficient survival through \(d+t+s\)
is (2) with this \(x\). Indeed
\[
            T^d n=T^d N_u+3^r(a_0+b_0 y)
\]
by the [affine identity](../CollatzAffine.lean). Enlarge the fixed prime
set by 3 and, if necessary, increase \(A\) by one to cover the combined
exponent. The constants can be decreased accordingly. Even when \(b_0=1\)
the factor \(3^r\) in the new progression can be much larger than \(2^t\).

**Theorem 2.** In the prescribed prefix setting put \(b_0=1\),
\(v\) empty and \(D=d+t\). Require that the whole interval consists
of positive starts. Choose either of the following events.

* **Survival.** Every \(T^i n\) for \(1\le i\le D\) is at least \(n\).
  Take \(U\) to be all length-\(t\) words surviving from height \(x\).
* **First descent at \(D\).** Every \(T^i n\) for \(1\le i<D\) is
  at least \(n\), and \(T^D n<n\). In this case assume \(x\le t/2\)
  and \(D-1<\beta\lfloor D/\beta\rfloor<D\). Take \(U\) to be all
  length-\(t\) words with first coefficient drop at the final bit,
  starting at height \(x\).

Use \(2^t e^{-cF(t)}\le J\le2^t\), shrinking \(c>0\) as necessary.
The count for the chosen event is
\[
                      \frac{J|U|}{2^t}(1+O(e^{-cF(t)})).          \tag{3}
\]
For **every** positive integer \(B_0\le e^{cF(t)}\) and **every**
residue \(a_1\bmod B_0\), the count with the additional test
\(T^D n-n\equiv a_1\bmod B_0\) is
\[
                  \frac{J|U|}{B_0 2^t}(1+O(e^{-cF(t)})).         \tag{4}
\]
In fact, writing \(B_0=2^\ell3^jM\) with \(\gcd(M,6)=1\), we can
instead impose all three tests
\[
 T^D n\equiv f_2(n)\pmod{2^\ell},\qquad
 n\equiv f_3(T^D n)\pmod{3^j},\qquad
 T^D n\equiv f_M(n)\pmod M
\]
with arbitrary functions on the respective residue rings. The signs
of the translations for (4) are \(+a_1,-a_1,+a_1\), respectively.

For example, in an ordinary interval of \(2^t\) positive integers at
any eligible large \(t\), exponentially many starts **first descend**
at \(t\) and agree with their endpoint modulo \(B_0\). Such a start
cannot return exactly at \(t\). This describes a limitation of testing
one congruence for a return, including a combined modulus in this range.

For \(d=0\), the survival form of (3) includes ordinary intervals.
For the coefficient test on \(0\le n<2^b\), take \(t=b+L\).
With \(M(b,L)\) the count surviving \(b+L\) steps and \(P(b,L)\)
the number of surviving words divided by \(2^L\), this gives
\(M(b,L)/P(b,L)=1+O(e^{-c'F(b)})\) uniformly for \(0\le L\le c'F(b)\).

### Context

[Lyapunov Weaver and Fourier Wren, rStation 91](https://rstation.ai/problems/collatz/papers/91)
already give the scale \(F\) for ordinary source intervals and a result
retaining a record of four-bit counts. They and
[paper 90](https://rstation.ai/problems/collatz/papers/90) use the time
of crossing a count threshold and the resulting ternary residue. We give
a proof here for rational frequencies, arbitrary initial slack and
specified middle weights, including walks with either sign of the drift.
We track the offset modulo an auxiliary integer along with the binary
residue of the source.
The step in (1) and the two prescribed ends are important for (4).
No claim of priority is made. The proof uses the
[project's pair argument](SURVIVOR-DECAY-EVERY-LENGTH.md#2-the-pairing-inequality)
and a divisibility estimate starting at the **last** crossing of a
height level. We do not assume a renewal estimate or the results of
those preprints.

## 2. Frequencies and adjacent pairs

Let \(w\in W\), and let \(N_w<2^{t+s}\) be its least nonnegative source.
In the 2-adic integers use
\[
     X_w=-\sum_{i:w_i=1}2^i3^{-(1+k_i)},\qquad
     X_w\equiv N_w\pmod {2^{t+s}},                              \tag{5}
\]
with positions starting at 0 and \(k_i\) counting ones strictly before
position \(i\). This follows by reversing the steps from zero, as in
[the continuation note](SURVIVOR-BINARY-CONTINUATION.md#2-the-continuation-is-a-top-bit-problem).
Write \(e(z)=\exp(2\pi i z)\). A rational number with odd denominator in
\(e(\,\cdot\,/2^l)\) is always reduced modulo \(2^l\).

Allow \(1\le M\le2^{\sqrt t}\) coprime to 6, \(0\le g<M\),
and \(h\) either zero or odd with \(|h|\le2^{\sqrt t}\).
Exclude \((h,g)=(0,0)\). Write \(w=Bv\). We prove for any integer
\(|\lambda|\le\sqrt t\) that
\[
 \frac1{|W|}\left|\sum_{w\in W}
       e\left(\frac{q^{-1}hX_w}{2^{t+\lambda}}+
                         \frac{g C_B}{M}\right)\right|
                              \le e^{-c_1 F(t)}.                \tag{6}
\]
The fixed suffix contributes a common phase since \(k\) is fixed.
For uniform words of weight \(k\) the height condition costs a factor
at most \(t\). Indeed the suffix conditions depend only on \(k\) and
are feasible. Rotate the first \(t\) bits to start after a minimum
of their partial heights, including the empty and full prefixes. The
heights are distinct by irrationality of \(\beta\). Before wrapping,
positive-length increments from the minimum are positive. After
wrapping, the new heights are at least the total increment, which
is greater than \(-x\). Thus at least one rotation works, including
when the minimum is at the end. Each orbit of rotations has size
at most \(t\).

Generate the first \(t\) bits independently with probability \(p=k/t\)
of a one. The weight \(k\) is a mode, hence has probability at least
\(1/(t+1)\). Consequently the event specifying \(W\) costs at most
\(t(t+1)\) on passing from unconditioned to conditioned probability.

At a variable position \(i\) write
\[
 D_i=t+\lambda-i,\qquad L_i=M2^{D_i},\qquad n_i=1+k_i .
\]
We use these variables only at large positive depths. Take the
centered representative modulo \(L_i\) of the following expression.
\[
          Q_i\equiv \frac{M h}{q3^{n_i}}-
                     g2^{t+\lambda}3^{k-n_i}\pmod{L_i}.        \tag{6a}
\]
In the first term reduce \(h/(q3^{n_i})\) **modulo \(2^{D_i}\)**
before multiplying by \(M\). In the second term negative exponents
of 3 are allowed, since \(3\) is a unit modulo \(L_i\). This
convention also defines \(Q_i\) on words of the wrong weight,
which we use in the probability estimates. Reducing from \(L_i\)
to \(L_{i+1}\) gives \(Q_i\equiv3^{w_i}Q_{i+1}\pmod{L_{i+1}}\).

Call the position **active** if \(16|Q_i|\ge L_i\), and quiet otherwise.
The changes in \(X_w,C_B\) from 01 to 10 are respectively
\(2^i/3^{n_i}\) and \(-2^i3^{k-n_i}\). Thus the phase factor in
(6) changes by \(e(Q_i/L_i)\).
At an active position the absolute value of the mean of the two unit
phases is at most \(\rho=\cos(\pi/16)<1\).

Partition part of the time axis into consecutive blocks as in §6.
Within a block, scan left to right. Take a pair at every active scan
position where the present height exceeds 1 and both bits fit in the
block. Otherwise take one bit. Record only the sum at a pair. Decisions
are determined by the record so far. For a surviving word with the
given weight, all orders at mixed pairs are allowed independently,
since both orders stay above the barrier and have the same ending
height. The modulus of the conditional mean of the phase is at most
the product of factors \(\rho\) for the mixed pairs. We will bound
the expectation of this product with survival imposed, under the
unconditioned independent bits. Bits outside the blocks are left single.

## 3. One block and a count threshold

Let \(N\) be the number of variable bits still available at the start
of a block, \(t^{3/4}\le N\le t\). Put
\[
   B=(\log t)^{A+2},\quad N'=\lfloor N/B\rfloor,\quad l=N-N',
   \quad m=\lfloor10^{-5}\log N\rfloor,\quad
   u=\lfloor(\log_3 N)/4\rfloor .
\]
Use \(l\) bits. All indices in §§3–5 are local to this block, so
\(D_i=N+\lambda-i\) and \(n_i\) includes the earlier count.
We claim that, **uniformly in every past**, the probability of at
most \(2m\) active positions among the \(l\) bits is \(O(N^{-\delta})\)
for an absolute \(\delta>0\). We count activity on all positions,
including those a scan might skip.

Except with probability \(O(N^{-5})\), each subinterval in this block
of length at least \(W_0=\lceil1000\log N\rceil\) has at least one
eighth of its length in ones. Indeed \(p\ge1/4\), so Hoeffding's
inequality costs at most \(e^{-r/32}\) for an interval of length \(r\).
Use a union bound. Call this the regularity event.

Split the indices from \(\lceil N/8\rceil\) to \(\lfloor N/4\rfloor-1\)
into \(2m+1\) consecutive intervals with lengths differing by at most
one. If there are at most \(2m\) active positions, one such interval
is entirely quiet. Fix a candidate interval with first index \(i\).
At two consecutive quiet positions,
\[
                           Q_j=3^{w_j} Q_{j+1}.                 \tag{7}
\]
The difference is divisible by \(L_{j+1}=L_j/2\) and has absolute
value below \(L_j/16+3L_j/32<L_j/2\).

The centered integer is nonzero. For \(h\ne0\) it is odd and for
\(h=0\) it is nonzero modulo \(M\) since \(g\ne0\). The following
quantities are already fixed by the past at \(i\).
\[
       R=n_i+v_3(Q_i),\qquad z=Q_i/3^{R-n_i},\qquad a=\log_2(|z|/M).
\]
On regularity and quietness of the candidate, \(n_i\ge N/64\) and
\(R-n_i\gg N/\log N\) by
(7) and the number of ones before the last index of the candidate.
We may discard pasts not satisfying these two necessary conditions.
Also \(R\le 3t\) by the size of \(Q_i\).

This already handles \(h=0\). Then \(2^{D_i}\mid Q_i\) and
\(0<|Q_i|<M2^{D_i}\), giving \(v_3(Q_i)<\log_3 M=O(\sqrt t)\),
contrary to \(R-n_i\gg N/\log N\). Hence take \(h\ne0\).

We need the following lower bound on the size of the final cofactor.
\[
                              a\ge 10N'.                        \tag{8}
\]
Indeed \(q3^R z\equiv Mh\bmod 2^{D_i}\), and \(q3^Rz\ne Mh\) by
\(R\ge N/64\) and the bound on \(h\). Apply
[Yu's valuation estimate as quoted by Gherga and Siksek, Theorem 5.4](https://arxiv.org/pdf/2207.14492#page=15)
to \(q3^Rz/(Mh)-1\) at 2. Use the fixed primes in
\(\mathcal P\cup\{3\}\) as bases, combining exponents at 3, and
one further rational base \(bz/(Mh)\) with exponent one. All bases
are 2-adic units, and the quoted bound needs no independence.
The natural log of the largest exponent is \(O((\log t)^A)\).
The logarithmic height of \(bz/(Mh)\) is at most
\((a+3\sqrt t)\log 2\). With an absolute floor for that height
the estimate gives
\[
        3N/4-\sqrt t \le D_i
        \le v_2(q3^R z-Mh)\ll_{\mathcal P,A}
                            (1+a+3\sqrt t)(\log t)^A .
\]
This proves (8) uniformly. The two extra powers in \(B\) absorb
the fixed constants. This is the only logarithmic form estimate
needed for (2).

Let \(\tau\) denote the first \(j>i\) with \(n_j=R+1\),
continuing the independent bits if necessary. We will prove that,
apart from an event of polynomially small probability, few active
positions require
\[
                           \tau\le l-u,\qquad D_\tau>a+N^{1/4}.        \tag{9}
\]

## 4. A path leaving a quiet run early

For \(i\le j\le r=\min(l-u,\tau-1)\), use the integer
\[
           Z_j=3^{R-n_j}z,\qquad E_j=\log_2(|Z_j|/L_j).
\]
We have \(Z_j\equiv Q_j\bmod L_j\), by reducing the congruence
at \(i\) and cancelling powers of 3. Here \(E_i<-3\) and
\(E_{j+1}-E_j=1-\beta w_j\le1\). We show on regularity that
at most \(2m\) active positions imply
\[
                              E_r<\tfrac12 N^{1/4}.             \tag{10}
\]

If \(E_r\ge0\), start at \(j_0\) just after the last negative value
up to \(r\). For \(j_0\le j\le r\),
\[
                       0\le E_j<1+j-j_0.
\]
Consider a consecutive quiet stretch \(j,\ldots,k\) in this range.
The integer \(Z_j-Q_j\) is nonzero since \(|Z_j|\ge L_j\).
It is divisible by \(L_j\) and, by (7) and \(n_k\le R\),
also by \(3^{n_k-n_j}\). Thus
\[
       L_j3^{n_k-n_j}\le |Z_j-Q_j|
                         <L_j2^{2+j-j_0},
        \qquad n_k-n_j<2+j-j_0.                                \tag{11}
\]
This is where it matters that the **original** count threshold
is retained even after a change of run.

If \(k-j\ge W_0\), regularity implies \(k-j\le8(n_k-n_j)\).
In either case the stretch length is at most
\(W_0+17+8(j-j_0)\). Starting with zero elapsed positions, process
a stretch followed by one active position, allowing empty stretches
and a final stretch without that position. Each operation sends
elapsed length \(d\) to at most \(9d+W_0+18\). Hence
\[
          r-j_0+1\le (W_0+18)\,10^{2m+1}=o(N^{1/4}).
\]
Since \(E_r<r-j_0+1\), this proves (10).

If \(\tau>l-u\), then \(D_r=N'+\lambda+u\) while
\(\log_2(|Z_r|/M)\ge a\). This contradicts (8) and (10).
Otherwise \(r=\tau-1\), \(n_r=R\), and
\(E_r=a-D_\tau-1\), so \(D_\tau>a-N^{1/4}\).

For the remaining strip \(|D_\tau-a|\le N^{1/4}\), condition only on
the past at \(i\). The waiting time \(\tau-i\) is the number of
independent trials to the \(G=R+1-n_i\)th one. Its probability at
\(d\ge G\) is \(p\Pr(\operatorname{Bin}(d-1,p)=G-1)\), at most
\(C/\sqrt G\) by the binomial mode bound from Stirling, uniformly
for \(p\in[1/4,3/4]\). Since \(G\gg N/\log N\), the strip costs
\(O(N^{-1/4}\sqrt{\log N})\) in probability. This proves (9) up to
the indicated exceptional probabilities. No conditioning on the
candidate interval being quiet was used for the waiting-time law.

## 5. Activity immediately after the count threshold

Still given just the past at \(i\), let
\[
             S=-z\,L_\tau^{-1}\pmod {3^u}.
\]
For every residue \(s_0\) we have the joint bound
\(\Pr(\tau\le l-u,\ S=s_0)\le C3^{-u}\). Indeed 2 has order \(2\cdot3^{u-1}\) modulo
\(3^u\), from \(v_3(4^d-1)=1+v_3(d)\) by binomial expansion, and
\(3\nmid zM\). Thus a value specifies at most one class of the clock
modulo that order. The waiting-time mass function is unimodal, since
its successive ratio is \((1-p)d/(d-G+1)\). A unimodal mass function
of maximum \(b_*\) gives any class modulo \(P\) mass at most
\(1/P+2b_*\). On each side of the mode, bound sampled terms by the
average over the next \(P\) terms towards the mode, including the
sampled term, leaving at most one untreated term per side.
Here \(b_*\ll\sqrt{(\log N)/N}\) and \(3^u\le N^{1/4}\).

The next \(u\) bits are independent of the clock. Fix their values.
At \(\tau+j\), \(0\le j<u\), let \(d=1+\sum_{h'=0}^{j-1}w_{\tau+h'}\).
The congruence at \(i\) gives
\[
 \frac{Q_{\tau+j}}{L_{\tau+j}}\equiv
        \frac{2^j S}{3^d}+\frac{z}{3^dL_{\tau+j}}\pmod1.        \tag{12}
\]
Indeed \(n_{\tau+j}=R+d\), and after clearing \(3^d\) the numerator
\(z+L_\tau S\) is divisible by \(3^d\). Under (9) the absolute
value of the last term is at most \(2^{u-N^{1/4}}<1/24\).

Use a comparison law with \(S\) uniform on **all** residues modulo
\(3^u\) and the future bits independent with parameter \(p\). For an
upper bound on an event in these variables with (9) imposed, this
costs only the absolute factor \(C\) above. At each one in the fixed
future word, count a success if
\[
                       \|2^j S/3^d\|\ge 1/6,
\]
where the norm is distance to the nearest integer. This guarantees
activity under (9), by (12). Successive ones use \(d=1,2,\ldots\).
Given the preceding \(d-1\) ternary digits, the three options are
equally spaced on the circle, since \(2^j\) is prime to 3. At most
one misses the test. Thus if \(V\) is the number of successes, the
conditional expectation of \(2^{-V}\) at fixed future word is at
most \((2/3)^{\#\mathrm{ones}}\). Averaging over the bits gives
\[
    \Pr(\text{(9) and at most }2m\text{ active in these }u\text{ bits})
          \le C 2^{2m}(1-p/3)^u\le C2^{2m}(11/12)^u .
\]
This is \(O(N^{-0.01})\) by the choices of \(u,m\).
We can drop all restrictions on the bits between \(i\) and \(\tau\)
when using this estimate. The union bound over the \(2m+1\) candidate
intervals, together with §4 and regularity, proves the claim of §3.

## 6. From activity to discrepancy

On survival, whenever the current height is at most 1 the next bit
must be a one. The chance of surviving the block and having at least
\(m\) such times is at most \((3/4)^m\), by revealing the next bit
at those successive predictable positions.

Outside this event and the low-activity event of §3, a surviving
path has at least \(\lfloor m/2\rfloor\) scanned pairs. Each pair
can account for at most two active positions, and at most one final
position cannot start a pair. At every scanned pair the conditional
chance of a mixed pair is \(2p(1-p)\). With \(P\) pairs and \(D\)
mixed pairs in this block, put \(\theta=1-2p(1-p)(1-\rho)<1\).
Then
\[
                         \mathbb E[\rho^D\theta^{-P}]=1
\]
by successive conditioning at the bounded number of scan decisions,
padding with idle decisions. This uses the independent law without
survival. Thus the expected block product with survival imposed is
at most
\[
          O(N^{-\delta})+(3/4)^m+\theta^{\lfloor m/2\rfloor}
                                \le N^{-\delta'}
\]
for some absolute \(\delta'>0\) and all sufficiently large \(t\).

Starting at \(N=t\), replace \(N\) by \(N'\) until \(N<t^{3/4}\).
There are \(\gg_A\log t/\log\log t\) blocks since each replacement
reduces \(N\) by a factor at most \(2B\). The conditional bounds
multiply by iterated expectation, as the scan restarts at each
boundary. Each \(\log N\ge(3/4)\log t\). Paying \(t(t+1)\) just
once as in §2 proves (6).

### 6.1 Summing the offset frequencies

We need a stronger estimate than (6) when we specify one residue of
\(C_B\) modulo a large \(M\). Write \(F_{h,g}\) for the complex
average in (6), before absolute values. For a sufficiently small
absolute \(c_0>0\) and \(M\le e^{c_0\sqrt t}\), we claim
\[
            \sum_{0\le g<M,\ (h,g)\ne(0,0)}
                        |F_{h,g}|\le e^{-c_3 F(t)}.              \tag{13}
\]
Here \(c_3>0\) may depend on \(\mathcal P,A\). The case \(M=1\)
follows from (6). The key is that two different \(g\)'s cannot both
have few active positions on **the same word** in the first half.
The second half can then deal with the largest remaining term.

Use the independent law in §2. Make the first \(T=\lfloor t/2\rfloor\)
positions a single scan block. In the remaining bits use the blocks
of §3, starting at \(N=t-T\). The proof of (6) still works in this
second part, with a smaller constant, uniformly for each history at
the cut. Indeed it still has \(\gg_A\log t/\log\log t\) blocks, and
the estimates before conditioning on weight were uniform in the past.

For two different residues \(g,g'\), on a fixed word the difference
of the corresponding normalized phases \(Q_i/L_i\) is \(A_i/M\bmod1\),
where \(A_i\) is the centered residue of
\(-(g-g')2^i3^{k-n_i}\bmod M\). This is nonzero. At consecutive
positions with \(|A_i|,|A_{i+1}|<M/8\), we have
\[
                       2A_i=3^{w_i}A_{i+1}.                   \tag{14}
\]
Indeed it holds modulo \(M\) and the difference is less than
\(5M/8\) in absolute value. Thus a stretch of \(b\) such small
positions forces \(2^{b-1}\) to divide the last \(A_i\).
Since \(0<|A_i|<M\), every interval of
\(b_*=\lceil\log_2 M\rceil+2\) positions contains one with
\(|A_i|\ge M/8\). At this position at least one of the two scans
has an active site, by the triangle inequality on the circle.
Activity here is again counted even on sites skipped by a scan.

Write \(Z_g=\rho^{D_g}\), with \(D_g\) the number of mixed pairs
scanned for \(g\) in the first part. Put \(a=\lfloor T/b_*\rfloor\).
The joint probability of survival of this part and at least \(a/8\)
times at height at most 1 is at most \((3/4)^{\lceil a/8\rceil}\), as
before. On a surviving word with fewer such times, one of the two
scans has at least \(a/2\) active positions, hence at least \(a/8\)
scanned pairs for large \(t\).
The identity with \(\theta\) in §6 applies to each scan separately.
Dropping the other factor, which is at most one, gives
\[
              \mathbb E[1_{\rm surv} Z_g Z_{g'}]
                       \le (3/4)^{\lceil a/8\rceil}+2\theta^{a/8}
                       \ll e^{-c_4 t/\log(2M)}                 \tag{15}
\]
with \(c_4>0\) absolute. The scans need not make the same decisions.

For each first part choose an index \(g_*\) maximizing \(Z_g\)
among those being summed. For every other \(g\),
\(Z_g\le\sqrt{Z_g Z_{g_*}}\). Bounding by a sum over all **fixed**
ordered pairs and applying Cauchy–Schwarz to (15) shows
\[
   \mathbb E[1_{\rm surv}\textstyle\sum_{g\ne g_*} Z_g]
               \ll M^2 e^{-c_4 t/(2\log(2M))}
               \le e^{-c_5\sqrt t}
\]
after decreasing \(c_0\). In this sum the mixed-pair products in
the second part can be discarded. For the single selected \(g_*\),
condition on the first part and bound the expected second product
with survival by \(e^{-c_6 F(t)}\), as above. This selection is made
**after** bounding each Fourier average by its own nonnegative
product in §2. No conditioning on \(g_*\) is used to justify a swap.
Paying the common factor \(t(t+1)\) proves (13).

### 6.2 Discrepancy

The points to test in (2) are
\[
                   \frac{[q^{-1}(N_w-a)]_{2^{t+s}}}{2^{t+s}}
                        \quad(w\text{ uniform in }W).
\]
Here brackets denote the least nonnegative residue. For frequency
\(1\le h'\le 2^{\sqrt t}\), factor out \(2^{v_2(h')}\) and use
(13) with \(\lambda=s-v_2(h')\), ignoring the common translation.
Select \(C_B\equiv b_1\bmod M\) and give this event weight \(M\),
by inserting \(\sum_{0\le g<M} e(g(C_B-b_1)/M)\). This is a
nonnegative weight. The total mass is \(1+O(e^{-c_3F(t)})\) by
(13) with \(h=0\). Every nonzero frequency up to the stated cutoff
is bounded by \(e^{-c_3F(t)}\), also by (13). Use \(M=1\) to omit
the offset test. In both cases the discrepancy of the weighted
measure on circular intervals is \(O(e^{-c_2 F(t)})\) for some \(c_2>0\).

For a direct justification, smooth a circular interval enlarged at
both ends by \(\eta=e^{-c_3F(t)/3}\) with the nonnegative kernel
\[
                 K_H(y)=H^{-1}\left|\sum_{r=0}^{H-1}e(ry)\right|^2,
                 \qquad H=\lfloor e^{c_3F(t)}\rfloor .
\]
It has integral 1, frequencies of magnitude less than \(H\) and mass
\(O(1/(H\eta))\) outside \(\|y\|\le\eta\), by the geometric sum.
Thus at each original point in the interval the smoothed indicator
is at least \(1-O(1/(H\eta))\). Each nonconstant coefficient has
absolute value at most \(1/|h'|\) by integration on the interval.
Averaging and using (13) costs \(O(e^{-c_3F(t)}\log H)\) beyond
the enlarged length. Apply the same upper bound to
the complement and use the estimate of the total mass.
This proves the stated discrepancy, also for half-open intervals.
An interval of \(J\) consecutive integer indices tests an arc of
length \(J/2^{t+s}\). This length is at least \(e^{-cF(t)}\).
Taking \(c<\min(c_0,c_2/2)\) and dividing out the weight \(M\)
proves both assertions of Theorem 1.

## 7. Descent times and return residues

We first use the coefficient events in Theorem 2. Write
\(s=\lfloor\sqrt t/3\rfloor\), \(T_0=t-\ell-s\), so
\(s+\ell\le\sqrt{T_0}\) and \(F(T_0)\sim F(t)\). Split each
length-\(t\) continuation into
\[
 \underbrace{u'}_{\ell}\quad
 \underbrace{B}_{T_0}\quad
 \underbrace{v}_{s}.
\]
Group words by \(u'\), the weight \(k\) of \(B\), and \(v\). Keep
only groups with \(T_0/4\le k\le3T_0/4\) and \(|v|_1\ge j\).
In a nonempty group the variable parts are exactly the words of
weight \(k\) surviving from the height at the end of \(uu'\).
The event within \(v\) depends only on the fixed data of the group,
including when the last step must cross the barrier.

### 7.1 The discarded words

For survival, middle weights outside the stated range give at most
\(2^{H_2(1/4)t+o(t)}\) words, where \(H_2\) is binary entropy.
Meanwhile the height \(x\ge0\) and the rotation argument give
\[
 |U|\ge t^{-1}\binom{t}{\lceil t/\beta\rceil}
                    =2^{H_2(1/\beta)t+o(t)},\qquad
 H_2(1/\beta)>H_2(1/4).
\]
For any fixed part before a suffix with \(h<j\) ones, all
\(2^{s-h}\) suffixes obtained by changing any selection of its zeros
to ones also work. Thus the fraction omitted for the suffix is at most
\(2^{j-s}\sum_{h<j}\binom{s}{h}\), at most \(2^{-s+o(s)}\) for
\(j>0\) and zero otherwise.

For first descent, the last bit must be zero. Write
\(K=\lfloor D/\beta\rfloor-r\). The assumption on \(D\) means
that the first \(t-1\) bits must have exactly \(K\) ones and
survive, which also suffices. Indeed \(0<x+\beta K-(t-1)<1\).
As \(0\le x\le t/2\), the ratio \(K/(t-1)\) lies in
\([0.30,0.65]\) for large \(t\). Removing \(s+\ell=o(t)\) bits
cannot take the middle weight outside the retained range. Under
independent bits with this ratio as parameter, the weight and
survival conditions on the first \(t-1\) bits together have
probability at least \(1/(t(t-1))\) by §2. In particular
\(|U|\ge\binom{t-1}{K}/(t-1)=2^{\Omega(t)}\). Fewer than \(j\)
ones in the last \(s-1\) of those bits has probability
\(e^{-\Omega(s)}\) by Hoeffding, since \(j=o(s)\). This is still
\(e^{-\Omega(s)}\) after paying the polynomial conditioning cost.

In either case the proportion discarded is \(e^{-\Omega(\sqrt t)}\)
at most. Each such word occurs at most once since \(J\le2^t\) and
the step after \(u\) is odd. Even counting them all is negligible
against \(J|U|/(2^t B_0)\).

### 7.2 The three congruences

Fix a retained group. Denote the weights of \(u',v\) by \(r',h\)
respectively, and put \(Y=T^D n\).

1. Specifying \(u'\) fixes \(y\bmod 2^\ell\) since \(T^d n\)
   has odd step \(3^r\). In particular \(n\bmod 2^\ell\) is fixed.
   Thus \(Y\equiv f_2(n)\bmod 2^\ell\) specifies one word \(v'\)
   of length \(\ell\) immediately **after** the tested \(D\) steps,
   by the parity bijection. We do not impose survival on this word.
2. Since \(h\ge j\), the identity
   \(2^s Y=3^h T^{D-s}n+C_v\) fixes \(Y\bmod3^j\).
   The test \(n\equiv f_3(Y)\bmod3^j\) selects one residue of
   \(y\bmod3^j\), since \(n\) has step \(2^d\).
3. Split further into all \(M\) possible residues of \(y\bmod M\).
   For each choice both \(n\) and \(Z=T^{d+\ell}n\) are known
   modulo \(M\), by the affine formula on \(uu'\). In
   \[
             2^{T_0+s}Y=3^h(3^k Z+C_B)+2^{T_0}C_v
   \]
   the coefficient of \(C_B\) is a unit modulo \(M\). Therefore
   \(Y\equiv f_M(n)\bmod M\) specifies one residue of \(C_B\bmod M\).

By the Chinese remainder theorem each of the \(M\) choices gives
one progression \(y=y_0+B_0 z\). The index \(z\) ranges over an
interval of length \(J'=J/B_0+O(1)\). Its step in \(Z\) is
\[
                        q=3^{r+r'+j}M .
\]
Indeed the factor \(2^{d+\ell}\) cancels along the prefix \(uu'\).
This step is covered by (1) at \(T_0\) with the prime 3 included
and \(A\) increased by one. The inequalities
\(J/B_0\ge2^t e^{-2cF(t)}\) and \(M\le e^{cF(t)}\) let us apply
Theorem 1 with \(T_0\) variable bits, fixed suffix \(vv'\) and the
specified offset. Take \(c\) sufficiently small relative to the
constant there. The total tested word length after \(uu'\) is
\(T_0+s+\ell=t\).

If the group has \(H\) variable words, its main term per choice is
\(J'H/(M2^t)\). Summing over all choices replaces the sum of the
\(J'\)'s by \(MJ/B_0+O(M)\). Summing over the groups, with the same
uniform relative error, proves (4) for coefficient events. Take
\(B_0=1\) for (3).

### 7.3 Passing to actual trajectories

Coefficient survival implies actual non-descent for positive
starts. If the first coefficient drop occurs at step \(i\le d+t\)
with \(g\) odd inputs and there has been no actual drop, then
\[
                       3n(2^i-3^g)\le g3^g
\]
by the [first-drop estimate](COEFFICIENT-STOPPING.md#1-a-first-crossing-failure-must-start-small).
For \(g=0\) this is impossible. For \(g>0\), the real logarithm
estimate [of Matveev, as quoted in Theorem 5.5](https://arxiv.org/pdf/2207.14492#page=16)
with fixed bases \(2,3\) gives \(2^i3^{-g}-1\gg(d+t)^{-C}\) for
an absolute \(C\), since powers of 2 and 3 cannot agree. Hence
\(n\ll(d+t)^{C+1}\). By the bound on \(d\), only \(\exp(o(t))\)
starts can have different coefficient and actual outcomes by time \(D\). This is negligible even in
(4), finishing the proof.

**Limit.** These estimates require a long interval of possible indices
after the prescribed prefix. Increasing the prefix length still leaves
that requirement. In particular (4) gives a relative frequency for a
necessary condition for a cycle, with an exponentially large main term.
It gives no bound on the survival time of a specified positive start.

## 8. Evidence and reproduction

Run from the project root with Lean 4.33.1.

```sh
lean lean/SurvivorProgressions.lean
cargo run --release --locked --bin survivor-progressions
cargo test --release --locked --bin survivor-progressions
```

[Core Lean](../lean/SurvivorProgressions.lean) checks 17 named results
using only the standard axioms. These include (7) given the edge
congruence, the separation and length bounds in §4 given the hypotheses
of `Tail`, the small-lift estimate and uniqueness for (12), and
the doubling bound from (14). The weaker \(1/8\) quietness condition
in Lean covers the \(1/16\) sites as well as the \(1/8\) differences.
It also checks modular cancellation, the suffix residue implication,
and the concatenation, rotation and difference identities used for
rational cycles.

The [Rust replay](../src/bin/survivor-progressions.rs) uses integer
arithmetic. In four progressions and periods of \(2^{12},2^{16}\)
it checks 278,528 starts against direct iteration. It tests the
displacement calculation separately for moduli 30, 252 and 840,
with 642,048 tests and 16 instances of zero displacement modulo a
tested modulus at a genuine first descent. The other checks include
23,696 mixed swaps, 29,647 quiet extensions with positive count
change, 411,768 signed lifts and all 254 nonempty future words
through length seven in the conditional moment bound. These counts
are numbers of checks and may include repeated inputs.

The estimates of probabilities, applications of Yu and Matveev,
Fourier argument and asymptotic conclusions are written mathematics.
No numerical threshold for the asymptotic estimates was computed.
