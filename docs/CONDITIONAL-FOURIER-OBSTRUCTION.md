# A large Fourier coefficient on prefixes that never descend

**Status, 2026-11-21: an unconditional written obstruction, not a
Collatz proof.** Nine supporting arithmetic results are kernel checked
in [ConditionalFourier.lean](../lean/ConditionalFourier.lean). The finite
probability argument and the complex characteristic function below are
written mathematics, without independent review. Exact checks are in
[the verification record](../results/conditional-fourier/verification.json).
The positive-integer Collatz conjecture remains unresolved.

The preceding [integer horizon argument](INTEGER-HORIZON-TRANSITION.md)
showed that ternary smoothing fails after normalizing rare ascending
totals. One might try to bypass that failure using only Fourier decay.
The theorem below rules out primitive-frequency decay uniformly over
fixed totals after imposing coefficient survival. It gives an explicitly
large coefficient on an exponentially large family of actual positive
integer prefixes. It does not rule out a suitably restricted frequency
estimate for binary continuation.

For context, [Tao's Proposition 7.1 and Sections 7.1--7.4](https://arxiv.org/html/1909.03562v7#S7)
prove decay for independent geometric gaps. His paired renewal process
has average slope four, exceeding the triangle slope \(\log_2 9\).
That proof cannot simply be applied after conditioning on both a fixed
total and survival. The result here is a direct counterexample to an
extension uniform over those totals and primitive frequencies;
it does not depend on Tao's theorem or on the project's written
extension (J).

## 1. An explicit family and its surviving character

Let \(n\ge16\), \(k\ge0\), and \(128k\le n-1\). Put \(t=n+k\).
Choose uniformly a positive valuation word
\(w=(a_1,\ldots,a_n)\) of total \(t\). Define
\[
 A_j=\sum_{i=1}^j a_i,\qquad A_0=0,\qquad
 B(w)=\sum_{j=0}^{n-1}3^{n-j-1}2^{A_j},\qquad q=3^n.
\]
Its Syracuse residue is \(F_n(w)=2^{-t}B(w)\pmod q\). Let
\[
 \mathcal G=\{w:2^{A_j}\le3^j\text{ for every }1\le j\le n\}.
                                                               \tag{1}
\]
This condition says that no initial odd-step affine multiplier has
fallen below one.

**Theorem.** The proportion of words in \(\mathcal G\) exceeds
\(54034/64000>4/5\). For the primitive frequency
\(\xi=2^t\pmod{3^n}\),
\[
 \boxed{\left|\mathbf E\left[
          \exp\left(2\pi i\,\xi F_n(w)/3^n\right)
                               \mid w\in\mathcal G\right]\right|
                    >\frac{22558}{27017}>\frac45.}          \tag{2}
\]
In particular this coefficient does not tend to zero.

Every word in \(\mathcal G\) is realized by a distinct least positive
odd representative \(N_w<2^{t+1}\). The shortcut trajectory from
\(N_w\) never falls below \(N_w\) through time \(t\). The same is
true of every positive start in that word's residue class modulo
\(2^{t+1}\). These are finite prefixes, not nonconvergent orbits.

The family is not confined to a few specially chosen words. For
\(n=128k+1\), \(k\ge1\), its size is greater than
\[
            \frac45\binom{129k}{k}\ge\frac45\,129^k.        \tag{3}
\]
Thus (2) persists on families with size exponential in their length.
It concerns their uniform word law, equivalently uniform least
representatives; it is not asserted for the uniform law on every
integer survivor below a cutoff.

## 2. Joint tails of a uniform composition

Write \(a_i=1+r_i\). The nonnegative excesses \((r_i)\) are uniform
over weak compositions of \(k\) into \(n\) parts. Put
\[
                  D=n+k-1,\qquad v=k/D<1/2.
\]
For distinct indices and nonnegative thresholds \(h_i\), with
\(h=\sum h_i\le k\), removing those thresholds gives
\[
 \mathbf P(r_i\ge h_i\text{ for all selected }i)
   =\frac{\binom{n+k-h-1}{k-h}}{\binom{n+k-1}{k}}
   =\frac{(k)_h}{(D)_h}\le v^h.                            \tag{4}
\]
Here \((x)_h=x(x-1)\cdots(x-h+1)\). If \(h>k\), the probability
is zero. The last inequality follows factor by factor from
\((k-j)/(D-j)\le k/D\); the cleared product inequality is kernel
checked for all lengths by `falling_ratio`. No independence of the
excesses is assumed.

The elementary expansion
\(2^r=1+\sum_{h=1}^r2^{h-1}\), multiplied over the first \(j\)
coordinates and combined with (4), yields
\[
 \mathbf E\,2^{r_1+\cdots+r_j}
    \le\left(1+\sum_{h\ge1}2^{h-1}v^h\right)^j
    =\left(\frac{1-v}{1-2v}\right)^j.                       \tag{5}
\]
All terms are nonnegative and the geometric series converges. Set
\[
 Q_j=2^{A_j}/3^j,\quad a=2/3,\quad
 \rho=\frac{2(n-1)}{3(n-k-1)}<1,\quad d=n-3k-1>0.
\]
Then, for \(0\le j\le n\),
\[
                  Q_j\ge a^j,\qquad \mathbf E Q_j\le\rho^j.
                                                               \tag{6}
\]
The same tail argument works for any selected coordinates. Only
prefixes are needed here.

## 3. The real numerator stays close to one

Put \(R=B/3^n\). The definition gives the real identity
\[
 R=\frac13\sum_{j=0}^{n-1}Q_j\ge1-a^n,
 \qquad
 \mathbf E R\le\frac1{3(1-\rho)}=1+\frac{2k}{d}.            \tag{7}
\]
The lower bound is also `numerator_baseline` in the kernel module.
Using \(|R-1|=(R-1)+2(1-R)_+\), we obtain
\[
                     \mathbf E|R-1|\le\frac{2k}{d}+2a^n.
                                                               \tag{8}
\]
This estimate is for the unconditioned uniform fixed-total law.

We also need a lower bound on the probability of (1). If \(Q_j>1\)
for some \(j\ge1\), then \(Q_j-a^j>1-a^j\ge1/3\). Therefore
\[
 \mathbf1_{\mathcal G^c}\le3\sum_{j=1}^n(Q_j-a^j).
\]
Taking expectations and summing (6) gives
\[
 \mathbf P(\mathcal G^c)
   \le3\left(\frac1{1-\rho}-3(1-a^{n+1})\right)
   =\frac{18k}{d}+9a^{n+1}.                               \tag{9}
\]
This bounds the entire earlier path, not just the final multiplier.

Our assumptions imply \(d\ge125k\) and \(a^n<1/512\). The latter
follows from the exact comparison \(512\,2^{16}<3^{16}\) and
\(n\ge16\); its all-\(n\) consequence is kernel checked. Equations
(8)--(9) now give
\[
 \mathbf P(\mathcal G)>1-\frac{18}{125}-\frac6{512}
       =\frac{54034}{64000},\qquad
 \mathbf E|R-1|<\frac2{125}+\frac2{512}
       =\frac{1274}{64000}.                               \tag{10}
\]
These bounds include \(k=0\), with \(k/d=0\).

## 4. The Fourier coefficient and the actual trajectories

Since \(2^tF_n(w)=B(w)\pmod{3^n}\),
\[
        \exp(2\pi i\,\xi F_n(w)/3^n)=\exp(2\pi iR).
                                                               \tag{11}
\]
The frequency is primitive because a power of two is prime to three.
The elementary inequality \(|e^{2\pi ix}-1|\le2\pi|x|<7|x|\)
for \(x\ne0\), together with (10), implies
\[
 \left|\mathbf E(e^{2\pi iR}\mid\mathcal G)-1\right|
 \le\frac{2\pi\,\mathbf E|R-1|}{\mathbf P(\mathcal G)}
 <\frac{8918}{54034}.
\]
Reverse triangle inequality proves (2). The rational comparison with
\(4/5\) is `probability_margin`. No phase cancellation estimate is
imported from another theorem.

For actual trajectories, the affine identity at each odd endpoint is
\[
            2^{A_j}\operatorname{Syr}^j(N)=3^jN+B_j,
                          \qquad B_j\ge0.
\]
On \(\mathcal G\), the right side is at least \(2^{A_j}N\), so
that endpoint is at least \(N\), by `endpoint_not_below`. Between
successive odd endpoints the intervening halving values are no smaller
than the later endpoint. This proves survival through all \(t\)
shortcut steps, including the even positions. The usual valuation
class identity gives all positive representatives of the word, and
distinct words have distinct least representatives.

Finally there are \(\binom{n+k-1}{k}\) weak compositions. For
\(n=128k+1\), the product formula for \(\binom{129k}{k}\) bounds
each ratio \((129k-j)/(k-j)\), \(0\le j<k\), below by \(129\).
Equation (10) proves (3).

## 5. Checks and consequences for the remaining work

Run:

```sh
cargo run --release --locked --bin verify-conditional-fourier -- --threads 16
```

The verifier rebuilds the supporting arithmetic and audits nine new
kernel roots. It independently checks composition counts, joint-tail
ratios, generating-function moments, affine residues, and actual
prefix survival. Its Fourier lower certificates use exact rational
moments and \(2\pi<7\), rather than floating-point complex sums.
The probabilities, infinite geometric series and the complex argument
are not kernel formalized. The new written theorem has no independent
review.

A separate finite census measures binary continuation for **all** odd
starts above one below \(2^s\) that have not descended through time
\(s\). Those short binary blocks can be close to fair even though
(2) holds for the different, precisely specified word families.
Displayed total-variation values are finite observations; no limit or
conditional binary theorem is inferred from them. Agreement of actual
and coefficient survivor counts in a finite census is not assumed
outside that census.

The new obstruction is stronger than the earlier failure of normalized
\(L^1\) smoothing: here a single primitive Fourier coefficient stays
bounded away from zero. Consequently a bound uniform over all primitive
ternary frequencies and fixed totals cannot establish fairness after
arbitrary surviving history conditions. This does not disprove decay
for the geometric law conditioned only on survival, without fixing its
total. A frequency estimate adapted specifically to binary
residue tests could still work, since pushforward can reduce total
variation. That estimate, the necessary control of actual survivor
weights, and exclusion of every positive counterexample remain open.
