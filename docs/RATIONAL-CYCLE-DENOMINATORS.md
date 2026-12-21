# Cancellation in the cycle equation after restricting the integer starts

**Written argument, 21 December 2026.** A positive rational solution
to the cycle equation need not be an integer. This note shows how
often it passes a collection of divisibility tests even after fixing
part of the orbit and restricting the **integer** starts that realize
the rest. The estimates leave complete cancellation open.

## 1. Result

Use the shortcut map and notation of
[Survivor progressions](SURVIVOR-PROGRESSIONS.md). Take lengths and
weights with
\[
          2^{N-1}<3^K<2^N,\qquad \Delta=2^N-3^K .
\]
Thus \(K=\lfloor N/\log_2 3\rfloor\). Fix any prefix \(u\) of
length \(d\), and suffix \(v\) of length \(1\le s\le\sqrt t\),
where \(N=d+t+s\). Fix \(\epsilon>0\) and assume \(t\ge N^\epsilon\).
Retain the words \(w=uBv\) of total weight \(K\) which satisfy
\[
        3^{k_i}>2^i \qquad (1\le i<N),
\]
where \(k_i\) counts the ones in the first \(i\) positions. Require
a nonempty family and \(t/4\le k=|B|_1\le3t/4\). In particular \(v\)
ends in 0. These are words with their **first coefficient drop at
\(N\)**. For example, taking the empty prefix and \(v=0\) gives
all such words for large eligible \(N\).

Let \(N_u\) be the least nonnegative integer with prefix \(u\).
Restrict to words realized by positive starts
\[
                 n=N_u+2^d y,\qquad y\in I,
\]
where \(I\) consists of \(J\) consecutive integers giving only positive
starts. Put \(F(t)=(\log t)^2/\log\log t\). For a sufficiently small
constant \(c>0\), allow
\[
                     2^{t+s}e^{-cF(t)}\le J\le 2^{t+s}.
\]
Write \(\mathcal W_I\) for this restricted family. Every word in it
occurs exactly once, by the parity bijection. Sample uniformly from
\(\mathcal W_I\) and put
\[
       C_w=\sum_{i:w_i=1}2^i3^{K-1-k_i},\qquad
       G=\gcd(C_w,\Delta),\qquad H=\gcd(U,\Delta)
\]
with \(U\) uniform modulo \(\Delta\), including zero.

**Theorem.** There are constants \(c,\eta>0\) depending only on
\(\epsilon\) such that, for all sufficiently large \(N\), for every
\(b\mid\Delta\) with \(1\le b\le \exp(\eta\sqrt t)\),
\[
 \Pr(G=b)=\frac{\varphi(\Delta/b)}{\Delta}
                      \big(1+O(e^{-cF(t)})\big).              \tag{1}
\]
The total variation distance of \(G,H\) is \(O(e^{-cF(t)})\).
The same statements hold on further requiring the **actual** first
descent of the integer start to be at \(N\).

**Consequence.** Even with all the above restrictions one can
cancel every prime power in \(\Delta\) at primes up to \(t^{1/4}\)
and no other prime. More precisely, taking
\[
              b=\prod_{p\le t^{1/4}}p^{v_p(\Delta)}
\]
in (1) gives exponentially many distinct primitive positive rational
cycles. Their common reduced denominator \(\Delta/b\) has binary logarithm
\(N-o(N)\).
They all fail the integer test. Their minimum has the same first
\(N\) parities as the corresponding positive integer start.

A related law for all words of fixed weight is
already treated, with stronger ranges in that setting, by
[C. M. Hong, Theorem 1](https://hexagonmath.org/pdf/2612.04976v1#page=2).
For estimates on the numerator alone, including ballot events, see
[Mahler, rStation 263](https://rstation.ai/problems/collatz/papers/263).
Here the joint estimate with the source interval is important.
Section 6 also compares the rational cycles with any putative large
integer cycle after fixing all but a short consecutive piece of the word.
We give the argument, including the truncation of inclusion-exclusion,
without assuming those results. No independent review or priority
claim is made.

## 2. The two meanings of a word

For rationals with odd denominator use the parity of the numerator
in lowest terms. Let \(R\) shift a word one position to the left,
moving the first bit to the end. Directly from the offset formula,
\[
                    2C_{Rw}=3^{w_0}C_w+w_0\Delta.            \tag{2}
\]
The denominator \(\Delta\) is prime to 6. The fraction \(C_w/\Delta\)
has the parity of \(w_0\), and (2) takes it to \(C_{Rw}/\Delta\)
by the shortcut map. Thus \(w\) gives a positive rational cycle with
reduced denominator \(\Delta/G\). For every \(1\le i<N\), the
slope \(3^{k_i}/2^i\) is greater than one and the offset is
nonnegative. This makes \(C_w/\Delta\) the unique minimum and the
period exactly \(N\). Distinct such words give distinct cycles,
since the parities at that minimum are unique.

On the other hand an integer \(n\) realizing \(w\) has
\[
                 2^N(T^N n-n)=C_w-\Delta n .
\]
It can be far from \(C_w/\Delta\). In particular for any divisor
\(m\) of \(\Delta\), the congruence \(T^N n\equiv n\bmod m\) is
equivalent to \(m\mid C_w\). An integer cycle for this word would
require \(\Delta\mid C_w\).

## 3. Divisibility estimates

Let \(\mathcal W\) be the family before the interval restriction.
The prefix determines the initial height for \(B\). The suffix
tests depend only on the prescribed data because the weight of \(B\)
is fixed. Consequently
\[
       |\mathcal W|\ge t^{-1}\binom{t}{k}=2^{\Omega(t)}
\]
by rotation. The step in \(T^d n\) is \(3^{|u|_1}\) and
\(d\le t^{1/\epsilon}\), so
[Theorem 1 of Survivor progressions](SURVIVOR-PROGRESSIONS.md#1-results)
applies, increasing its fixed parameter \(A\) if necessary. It gives
\[
 |\mathcal W_I|=\frac{J}{2^{t+s}}|\mathcal W|(1+O(e^{-cF(t)})).
\]
For \(h=|v|_1\),
\[
             C_w=3^{k+h}C_u+2^d3^h C_B+2^{d+t}C_v .
\]
The coefficient of \(C_B\) is invertible modulo every divisor of
\(\Delta\). The offset part of that theorem therefore gives, for
some fixed \(\kappa>0\),
\[
 \Pr(m\mid C_w)=\frac{1+O(e^{-cF(t)})}{m}
 \qquad(m\mid\Delta,\ m\le e^{\kappa\sqrt t}).                 \tag{3}
\]

Choose \(a>0\) with \(3a<\kappa\) and put \(Z=e^{a\sqrt t}\).
For any prime \(p>Z\) dividing \(\Delta\), freeze all of \(B\)
except its last \(L=\lfloor\log_3 Z\rfloor\) bits. These bits
have prescribed weight. Their offset is between 0 and
\(3^L-2^L\), since changing any zero to a one increases the offset
and the all-ones word gives this maximum. The offset determines the
word at a fixed weight, by reduction of the affine formula modulo
\(2^L\) and the parity bijection. The test \(p\mid C_w\) specifies
the offset modulo \(p\), hence allows at most one choice.

Generate the bits of \(B\) independently with parameter \(k/t\).
Any one length-\(L\) choice has probability at most \((3/4)^L\).
The weight and survival tests together cost at most \(t(t+1)\)
by the rotation and mode estimates, and the interval restriction at
most \(2e^{cF(t)}\) for large \(t\). There are at most \(N\) distinct
prime divisors. The union bound gives
\[
     \Pr(\exists p>Z:\ p\mid G)
     \le 2Nt(t+1)e^{cF(t)}(3/4)^L \le e^{-a\sqrt t/10}.         \tag{4}
\]
Here \(\log(4/3)/\log 3>1/10\). For \(H\) the corresponding bound
is at most \(N/Z\).

## 4. Simultaneous tests

Fix \(b\mid\Delta\) with \(b\le e^{\eta\sqrt t}\),
\(0<\eta<a/40\). Write \(R_0=\Delta/b\). For either \(X=C_w\)
or \(X=U\), the desired event is \(b\mid X\) with \(bp\nmid X\)
for every prime \(p\mid R_0\). This includes primes already dividing
\(b\) if a higher power is present. Dropping the tests at \(p>Z\)
changes the probability by at most (4) and its uniform analogue.

For the primes up to \(Z\), expand inclusion-exclusion in increasing
prime order. More explicitly, a node with selected product \(d\)
has indicator \(1_{bd\mid X}\) times the remaining exclusion factors.
Split into the term skipping the next prime \(p\) and the negative
of the term selecting it with product \(dp\). The identity holds
since the selected primes are distinct, even when some divide \(b\).
Stop a branch when the product first exceeds \(Z\). The remaining
factor has absolute value at most one. Each stopped product is
distinct, since its largest prime was selected last, and lies in
\((Z,Z^2]\). Every completed product at most \(Z\) also occurs at
most once. All the needed divisibility probabilities are covered by
(3), as \(bZ^2\le e^{\kappa\sqrt t}\).

For the error from stopped branches use
\[
 \sum_{\substack{d\mid R_0,\ d>Z\\ d\ {\rm squarefree}}}\frac1d
 \le Z^{-\alpha}\prod_{p\mid R_0}(1+p^{\alpha-1})
 \le \exp(-a\alpha\sqrt t+O_\alpha(N^\alpha)),                \tag{5}
\]
where \(0<\alpha<\min(1,\epsilon/2)\). Indeed the \(i\)-th smallest
prime is at least \(i+1\), and there are at most \(N\) of them.
Thus each law charges the stopped branches in total at most
\(b^{-1}e^{-\Omega(\sqrt t)}\). For completed products the absolute
difference in the two sums is at most
\[
      O(b^{-1}e^{-cF(t)})\sum_{d\mid R_0}d^{-1}
                  \le O(b^{-1}e^{-cF(t)})(1+\log R_0).
\]
By (4) the earlier loss from primes above \(Z\) is also at most
\(b^{-1}e^{-\Omega(\sqrt t)}\). Under the uniform law the exact
answer is
\[
        \Pr(H=b)=\frac{\varphi(R_0)}{\Delta}
                =\frac1b\prod_{p\mid R_0}(1-1/p)
                \ge \frac1{b(N+1)} .
\]
The last inequality follows by the same ordering of the primes.
Polynomial factors in \(N\le t^{1/\epsilon}\) are absorbed by
decreasing \(c\). This proves (1).

For the total variation assertion, the uniform tail is bounded by
\[
   \Pr(H>e^{\eta\sqrt t})
       \le e^{-\alpha\eta\sqrt t}
                  \prod_{p\mid\Delta}(1-p^{\alpha-1})^{-1}
       \le e^{-\Omega(\sqrt t)}
\]
by summing \(d^{-1}\) over the larger divisors \(d\) and using the
argument of (5). Summing (1) on the small divisors now bounds both
the sum of absolute errors there and the remaining probability of
\(G\). This gives the claim.

Finally by [the first-drop argument](SURVIVOR-PROGRESSIONS.md#73-passing-to-actual-trajectories),
among the integer representatives at most \(N^{O(1)}\) fail to
descend at the coefficient drop. Removing them changes probabilities
by \(2^{-\Omega(t)}\), negligible even relative to the smallest main
term considered here.

## 5. Cancelling the entire small-prime part

For a prime \(p\ge5\), apply
[Yu's estimate, Theorem 5.4 and (24) in Gherga and Siksek](https://arxiv.org/pdf/2207.14492#page=15)
to \(2^N3^{-K}-1\) at \(p\). The two heights are fixed, the
exponents are bounded by \(N\), the form is nonzero and the rational
field has ramification index and residue degree one. In particular
the factor \(c_2\) in (24) is \(p/\log p\), giving
\[
                  v_p(\Delta)\log p\ll p\log N/\log p.
\]
For \(y=t^{1/4}\), we have
\(\sum_{p\le y} p/\log p\ll y^2/(\log y)^2\). Indeed the primes
in \((m,2m]\) divide \(\binom{2m}{m}\le4^m\), so their number is
\(O(m/\log m)\). Sum over dyadic intervals above \(\sqrt y\)
and bound the rest trivially. Thus
\[
 \log b=\sum_{p\le y}v_p(\Delta)\log p
       \ll_\epsilon \sqrt t/\log t=o(\sqrt t).
\]
This puts \(b\) in (1) for all sufficiently large \(t\).
The lower bound \(1/(b(N+1))\) and \(|\mathcal W_I|=2^{\Omega(t)}\)
give the stated exponential count. By the real logarithm bound
[of Matveev, Theorem 5.5 in the same source](https://arxiv.org/pdf/2207.14492#page=16),
\(2^N3^{-K}-1\gg N^{-C}\) with an absolute \(C\). Since
\(3^K>2^{N-1}\), we obtain \(\log_2(\Delta/b)=N-o(N)\).

## 6. Local tests around a hypothetical integer cycle

There is a further obstruction to excluding a cycle with prescribed
residues. Fix \(0<\epsilon<1\) and put
\[
    t=\lceil N^\epsilon\rceil,\quad L=\lfloor N/5\rfloor,\quad
    P=\prod_{5\le p\le t^{1/4},\ p\ {\rm prime}}
                              p^{\lfloor\log t/\log p\rfloor}.
\]
If there is a nontrivial positive integer cycle of sufficiently large
least period \(N\), one can choose a phase \(x_*\) on it with the
following property. There are \(2^{\Omega(t)}\) **distinct primitive
positive rational cycles** of the same period and weight with a phase
\(x\) such that
\[
                  x\equiv x_* \pmod {2^L3^L P}.               \tag{6}
\]
Here rational congruence means reduction with an invertible
denominator. Their parities agree with the integer cycle at every
position outside a single fixed window of \(t\) consecutive bits.
All have the same reduced denominator \(R=\Delta/b\) from §5,
with \(\log_2 R=N-o(N)\). There is no first-drop assumption on
the integer cycle in this statement.

**Proof.** Write \(K\) for the weight of the integer cycle. Multiplying
the step ratios gives
\(2^N=\prod_{x_i\ {\rm odd}}(3+1/x_i)\), strictly between
\(3^K\) and \(4^K\) since this cycle cannot contain 1. Thus
\(1/2<K/N<1/\log_2 3\). Among the cyclic windows of length \(t\)
there is one with weight \(k\) within one of \(tK/N\), by averaging
and the change of at most one per shift. In particular
\(t/4\le k\le3t/4\). The complement has at least \(2L\) ones for
large \(N\). Split it into two pieces each having at least \(L\)
ones, and choose the phase \(x_*\) at this cut. The word is now
\(uB_*v\), with \(d=|u|\ge L\) and \(h=|v|_1\ge L\).

Allow all middle words \(B\) of this length and weight, keeping
\(u,v\) fixed. The suffix can now be arbitrarily long. We use
Theorem 1 of Survivor progressions on \(B\) alone, over a full
period with empty appended word, step 1 and initial height \(t+1\).
This imposes no height test. The offset formula of §3 is still
valid for the full word, so (3) holds with **any** target residue
and any modulus coprime to 6 in its size range. Estimate (4) still
holds by its proof, since we have removed the interval and height
tests. The bounds on \(\log b\) and \(\log R\) in §5 continue to
hold. For the latter, when \(3^K\le 2^{N-1}\) simply use
\(\Delta\ge 2^{N-1}\).

Require \(C_w\equiv \Delta x_*\bmod bP\), and exclude \(p\mid C_w\)
at every prime \(p\mid R\). As \(\gcd(P,R)=1\) and
\(\log(bP)=o(\sqrt t)\), the sieve in §4 gives probability
\[
             \frac{1+O(e^{-cF(t)})}{bP}
                     \prod_{p\mid R}(1-1/p).
\]
Indeed each selected product \(d'\mid R\) now specifies one residue
modulo \(bPd'\) by the Chinese remainder theorem. The number of
completed and stopped terms and the estimates for them are as
before with \(bP\) in place of \(b\). The main term is at least
\(1/(bP(N+1))\). These conditions give \(G=b\), and the congruence
modulo \(P\) follows by dividing by \(b\) and inverting \(R\).
For the other factors,
\[
     C_w-\Delta x_* = C_w-C_{uB_*v}
                     =2^d3^h(C_B-C_{B_*}),
\]
and \(\Delta\) is a unit modulo \(2^L3^L\). This proves (6).

Finally, if the word has proper period \(r\mid N\), then \(r\le N/2\)
and the known consecutive \(N-t\) positions outside the window
already contain a complete period. For each such \(r\) there is at
most one possible completion. Discard these at most \(N\) words.
The remaining words have exact period \(N\) by (2), and dividing
their number by \(N\) to allow for rotations still leaves
\(2^{\Omega(t)}\) cycles. This proves the conditional assertion.

**Remaining gap.** An integer cycle needs \(G=\Delta\), outside the
relative range by an exponential factor. The absolute probability
error multiplied by \(|\mathcal W_I|\) is much larger than one.
There is also no assumption here that every putative integer cycle
has its first coefficient drop at its period.

## 7. What was checked

Use the [same reproduction commands](SURVIVOR-PROGRESSIONS.md#8-evidence-and-reproduction).
Core Lean checks the affine offset formulas including (2) and the
difference used in (6). For each eligible period from 2 through 21,
Rust enumerates the first-drop words represented in the upper half
of a full binary period. It checks 6,192 rational cycles including
385 with \(G>1\), compares the gcd with the actual displacement,
and verifies every rotation and the strict minimum. It also checks
truncation on a separate integer with repeated prime factors, including
6,579 cases with a nonzero stopped term. The sieve estimates and all
asymptotic claims are written arguments.
