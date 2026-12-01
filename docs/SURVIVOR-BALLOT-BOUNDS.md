# Two-sided ballot bounds for coefficient survivors

**Status, 2026-12-01: one elementary theorem with exhaustive finite
certification, and corollaries. Not a Collatz proof.** Theorem 1 and
Corollaries 2 to 4 are written mathematics; the theorem, and the
statements about the good rotations of single words that its proof uses,
are checked by a native Rust computation in exact integer arithmetic on a
finite range; see
[the verification record](../results/survivor-ballot-bounds/verification.json).
An independent model referee (not a human) re-derived the proofs and
recomputed every number with its own code; it found no error, three gaps
of wording or scope and minor issues, all fixed in this version, which it
has not re-read.
Nothing here is kernel checked. The positive-integer Collatz conjecture
remains unresolved.

The coefficient survivors of length \(s\) with \(j\) ones, \(G_{s,j}\),
are the words with \(j\) ones whose prefixes all satisfy
\(3^{k_i}>2^i\). So far this repository knew their number only up to a
factor of order \(s\): the cycle lemma gave
\(\#G_{s,j}\ge\binom sj/s\) (Lemma 9 of
[the continuation note](SURVIVOR-BINARY-CONTINUATION.md)) and the trivial
upper bound was \(\binom sj\). That loss is the source of the factor
\(t\) in the class-mass bound of
[the survivor-count note](SURVIVOR-COUNT-MOST-LENGTHS.md), and it blocked
every estimate of how the survivor walk approaches its barrier. The same
cycle-lemma picture, read in both directions, pins the number within the
factor \(\log_23\).

- **Written, elementary.** For \(1\le j<s\) with \(3^j>2^s\), put
  \(\beta=\log_23\), \(\eta=j\beta-s\) and
  \(m=\lfloor\eta/(\beta-1)\rfloor+1\). Then
  \(m\binom sj/s\le\#G_{s,j}\le m\binom sj/(j+1)\) (Theorem 1). The
  proportion of words with \(j\) ones that are survivors lies between
  \(m/s\) and \(m/(j+1)\).
- **Consequences.** Class sizes decay geometrically in the number of ones
  above the lowest class, with absolute constants and no dependence on the
  length (Corollary 3), and
  \(\binom s{k_{\min}(s)}/s\le\#G_s<97\binom s{k_{\min}(s)}/s\)
  (Corollary 4).
- **Certified, finite.** Theorem 1 for all 737,511 classes with
  \(j<s\le2000\); the statements about good rotations behind the proof
  for every word of length 2 to 22 with \(3^j>2^s\).
- **Limits.** This is counting. It says nothing about individual
  trajectories, and it holds verbatim for \(3x-1\), whose survivor words
  are the same.

## 1. Statement

Let \(\beta=\log_23\). For a word \(v\in\{0,1\}^s\) let \(k_i\) be the
number of ones among its first \(i\) letters, and
\[
 G_{s,j}=\{v\in\{0,1\}^s:\ k_s=j,\ 3^{k_i}>2^i\ \text{for }1\le i\le s\},
\]
as in the continuation note. The class is empty unless \(3^j>2^s\), that
is, unless \(\eta=j\beta-s>0\).

**Theorem 1.** Let \(1\le j<s\) with \(3^j>2^s\), and let \(m\) be the
largest integer with \(3^{j+1-m}>2^{s+1-m}\). Then
\(m=\lfloor\eta/(\beta-1)\rfloor+1\ge1\) and
\[
 \frac ms\binom sj\ \le\ \#G_{s,j}\ \le\ \frac m{j+1}\binom sj .
\]
For \(j=s\) the class consists of the all-ones word.

The two bounds differ by the factor \(s/(j+1)<\beta\). For \(j=s-1\)
they coincide, so \(\#G_{s,s-1}=m\) exactly; for instance
\((s,j)=(3,2),(4,3),(5,4)\). Equality also occurs for smaller \(j\),
more often in the upper bound, for instance at \((6,4)\); Section 4 has
the counts.

## 2. Proof

**Heights.** Fix \(v\in\{0,1\}^s\) with \(j\) ones, \(\eta=j\beta-s>0\).
Extend \(v\) periodically, \(v_{i+s}=v_i\), and let \(S_i\), \(i\in\mathbf
Z\), be the heights: \(S_0=0\), \(S_i-S_{i-1}=\beta-1\) if \(v_i=1\) and
\(-1\) if \(v_i=0\). Then \(S_i=k_i\beta-i\) for \(0\le i\le s\) and
\(S_{i+s}=S_i+\eta\). Two different indices have different heights,
because \(S_i-S_{i'}=a\beta-b\) with \(b=i-i'\ne0\) and \(\beta\) is
irrational.

Call an index \(g\) *good* if \(S_i>S_g\) for all \(i>g\). The rotation
\(v_{g+1}v_{g+2}\cdots v_{g+s}\) has partial heights \(S_{g+i}-S_g\),
\(1\le i\le s\), and it is a survivor exactly when these are positive.
Since \(S_{i+s}>S_i\), that is the same as \(g\) being good. Goodness has
period \(s\).

**Lemma A.** (a) The letter after a good index is a one.
(b) Good indices exist, and if \(g<g'\) are consecutive good indices then
\(0<S_{g'}-S_g\le\beta-1\), with equality exactly when \(g'=g+1\).
(c) If \(g\) is good and \(v_g=1\), then \(g-1\) is good.

*Proof.* (a) \(S_{g+1}>S_g\). (b) Heights tend to \(+\infty\) with the
index, so for every \(x\) the heights \(S_i\), \(i\ge x\), have a least
value, attained at one index \(g(x)\); every later height is larger, so
\(g(x)\) is good. Let \(g\) be good and \(g'=g(g+1)\). A good index \(h\)
with \(g<h<g'\) would have \(S_h<S_{g'}\), against the choice of \(g'\);
so \(g'\) is the next good index. By (a), \(S_{g+1}=S_g+\beta-1\), and
\(S_{g'}\le S_{g+1}\) with equality exactly when \(g'=g+1\). (c)
\(S_{g-1}=S_g-(\beta-1)<S_g<S_i\) for all \(i>g\). \(\square\)

Let \(\Gamma(v)\) be the number of good indices \(0\le g<s\), and
\(\Gamma_1(v)\) the number of those with \(v_g=1\), where \(v_0=v_s\).

**Lemma B.** \(\Gamma(v)\,(\beta-1)\ge\eta\) and
\(\Gamma_1(v)\,(\beta-1)\le\eta\).

*Proof.* Let \(g_0\) be good. The good indices in \([g_0,g_0+s]\) are
\(g_0<g_1<\dots<g_n=g_0+s\) with \(n=\Gamma(v)\), and the gaps
\(S_{g_i}-S_{g_{i-1}}\) are positive and add up to \(\eta\). Each is at
most \(\beta-1\) by Lemma A(b), which gives the first inequality. If
\(g_i\) is good with \(v_{g_i}=1\), then \(g_i-1\) is good by Lemma A(c),
so \(g_{i-1}=g_i-1\) and the gap before \(g_i\) is exactly \(\beta-1\).
There are \(\Gamma_1(v)\) such gaps. \(\square\)

**Double counting.** Each survivor \(w\in G_{s,j}\) is the rotation at
\(g\) of exactly one word, for each \(0\le g<s\). So, summing over the
\(\binom sj\) words \(v\) with \(j\) ones,
\[
 \sum_v\Gamma(v)=s\,\#G_{s,j},\qquad
 \sum_v\Gamma_1(v)=s\,\#\{w\in G_{s,j}:\ w\text{ ends in a one}\},  \tag{2.1}
\]
because the last letter of the rotation at \(g\) is \(v_{g+s}=v_g\).

*Proof of Theorem 1.* The inequality \(3^{j+1-m}>2^{s+1-m}\) says
\((m-1)(\beta-1)<\eta\); equality is impossible for \(j<s\), because it
would force \(j+1-m=0=s+1-m\). So \(m=\lfloor\eta/(\beta-1)\rfloor+1\),
and \(\eta/(\beta-1)\) is not an integer. By Lemma B,
\(\Gamma(v)\ge\eta/(\beta-1)\), hence \(\Gamma(v)\ge m\), and (2.1) gives
\(s\,\#G_{s,j}\ge m\binom sj\).

For the upper bound apply Lemma B and (2.1) to the class
\((s+1,j+1)\), whose height is \(\eta+\beta-1\):
\[
 (s+1)\,\#\{w\in G_{s+1,j+1}:\ w\text{ ends in a one}\}
 \le\Bigl\lfloor\frac{\eta+\beta-1}{\beta-1}\Bigr\rfloor\binom{s+1}{j+1}
 =m\binom{s+1}{j+1}.
\]
A word \(w'1\) of length \(s+1\) with \(j+1\) ones is a survivor exactly
when \(w'\in G_{s,j}\): its prefixes of length at most \(s\) are those of
\(w'\), and \(3^{j+1}>2^{s+1}\) follows from \(3^j>2^s\). So the left side
is \((s+1)\#G_{s,j}\), and \(\binom{s+1}{j+1}/(s+1)=\binom sj/(j+1)\).
\(\square\)

The argument uses only that an up-step raises the height by a fixed
amount and that heights at different indices differ. It applies to any
walk with one kind of up-step \(u\) and one kind of down-step \(d\),
with \(u/d\) irrational and positive total height \(\theta\): the
number of words with \(A\) up-steps and \(B\ge1\) down-steps all of
whose prefixes have positive height lies between
\(m\binom{A+B}A/(A+B)\) and \(m\binom{A+B}A/(A+1)\) with
\(m=\lfloor\theta/u\rfloor+1\). [The decay note](SURVIVOR-DECAY-EVERY-LENGTH.md)
states this as its Theorem 5 and uses it with \(u=1\) and
\(d=\beta-1\), for survivor paths read from their end.

## 3. Consequences

**Corollary 2 (survival probability).** For \(1\le j<s\) with
\(3^j>2^s\), the proportion of the \(\binom sj\) words with \(j\) ones
that are coefficient survivors lies in \([m/s,\ m/(j+1)]\). Also
\[
 \#\{w\in G_{s,j}:\ w\text{ ends in a one}\}\le\frac{m-1}s\binom sj .
\]

*Proof.* The first statement is Theorem 1. The second is (2.1) with
\(\Gamma_1(v)\le\lfloor\eta/(\beta-1)\rfloor=m-1\). \(\square\)

**Corollary 3 (class sizes).** Let \(1\le j<j+r<s\) with \(3^j>2^s\).
Then
\[
 \#G_{s,j+r}\le\beta\,(1+3r)\,(\beta-1)^r\,\#G_{s,j}.
\]

*Proof.* Write \(m_i\) for the number \(m\) of the class \((s,i)\). One
more one raises \(\eta/(\beta-1)\) by \(\beta/(\beta-1)<3\), so
\(m_{j+r}\le m_j+3r\le(1+3r)m_j\). By Theorem 1,
\[
 \frac{\#G_{s,j+r}}{\#G_{s,j}}
 \le\frac{m_{j+r}}{m_j}\cdot\frac{\binom s{j+r}}{\binom sj}\cdot\frac s{j+r+1}.
\]
Since \(j\beta>s\), each factor \((s-j-i)/(j+i+1)\) of the ratio of
binomial coefficients is below \(\beta-1\), and \(s/(j+r+1)<\beta\).
\(\square\)

So the classes more than \(R\) above any class of \(G_s\), apart from
the all-ones class with its single word, carry at most
\(\beta\sum_{r>R}(1+3r)(\beta-1)^r\) times that class, a bound that does
not depend on \(s\). The survivor-count note used
\(p_t(k')\le t'2^\ell(3/5)^{k'-k_{\min}(t')}\), with a factor \(t'\).

**Corollary 4 (the survivor count).** For \(s\ge2\),
\[
 \frac1s\binom s{k_{\min}(s)}\le\#G_s<\frac{97}s\binom s{k_{\min}(s)} .
\]

*Proof.* Let \(k=k_{\min}(s)\). If \(k=s\) (that is, \(s=2\)) then
\(\#G_s=1\). Otherwise \(\eta<\beta\) gives \(m_k\le3\), so
\(\binom sk/s\le\#G_{s,k}\le3\binom sk/(k+1)<3\beta\binom sk/s\) by
Theorem 1. Corollary 3 covers the classes \(k<k+r<s\), and the all-ones
class has one word, which is at most \(\#G_{s,k}\). So
\(\#G_s\le\#G_{s,k}\bigl(2+\beta\sum_{r\ge1}(1+3r)(\beta-1)^r\bigr)\), and
with \(x=\beta-1\) the sum is \(x/(1-x)+3x/(1-x)^2<11.6\), so the
bracket is below \(20.39\). Hence
\(\#G_s<20.39\cdot3\beta\binom sk/s<97\binom sk/s\). \(\square\)

So \(\#G_s\) has the order \(\binom s{k_{\min}(s)}/s\), which is
\(2^{\gamma s}s^{-3/2}\) with \(\gamma=H_2(\log_32)=0.94995\ldots\), up
to a bounded factor that depends on the position of \(s/\beta\) between
integers. The collision note used
\(\#G_s\ge2^{\gamma s}/(4s^2)\).

**What this is for.** Theorem 1 and its version for general steps give,
up to constants, the number of survivor paths with an end near the
barrier.
Together with a bound for point probabilities of hypergeometric laws,
that should control how often the survivor walk touches its barrier, which
is the probabilistic input that
[the lineage note](DIGIT-RUN-LINEAGES.md) names as missing for decay of the
survivor coefficients at every length. That deduction is not written
here and is not claimed.

## 4. Certified data

Every number in this section is in
[the finite checks](../results/survivor-ballot-bounds/finite-checks.json).

- **Theorem 1.** For every \(1\le j<s\le2000\) with \(3^j>2^s\)
  (737,511 classes) the verifier computes \(\#G_{s,j}\) by the recursion
  on prefixes and \(\binom sj\), both as exact integers, and checks
  \(m\binom sj\le s\,\#G_{s,j}\) and \((j+1)\#G_{s,j}\le m\binom sj\). The
  lower bound is an equality in 2,003 classes and the upper bound in
  5,985; leaving out the classes \(j=s-1\), where the bounds coincide,
  the numbers are 5 and 3,987. The largest value of
  \(s\,\#G_{s,j}/(m\binom sj)\) is \(1.481205\), rounded down; it must
  lie below \(\beta\).
- **Single words.** For every word of length \(2\le s\le22\) with
  \(3^j>2^s\) (1,102,093 words, 198,890 of them survivors) the verifier
  finds the good rotations directly and checks: \(\Gamma(v)\ge m\) and
  \(\Gamma_1(v)\le m-1\) (with \(s\) in place of both for the all-ones
  word); the letter after a good index is a one; the gap between
  consecutive good indices is at most \(\beta-1\), with equality exactly
  for adjacent indices; a good index entered by a one has a good
  predecessor; and the two identities (2.1), class by class.
- **The survivor count.** The verifier checks Corollary 4 for every
  \(2\le s\le2000\). Over \(8\le s\le2000\) the ratio
  \(s\,\#G_s/\binom s{k_{\min}(s)}\) lies between \(4.071\) and \(21.020\)
  (rounded down). At
  \(s=50,100,200,500,1000,2000\) it is \(10.342\), \(15.302\), \(16.795\),
  \(16.341\), \(13.386\) and \(14.248\).
- **Class ratios.** For \(64\le s\le2000\) the largest value of
  \(\#G_{s,k_{\min}+r+1}/\#G_{s,k_{\min}+r}\) is \(2.346\), \(1.091\),
  \(0.848\), \(0.763\), \(0.718\) for \(r=0,\dots,4\) and \(0.621\) for
  \(r=11\) (rounded down), against the limit \(\beta-1=0.585\) of the
  ratio of binomial coefficients. Corollary 3 with one step allows
  \(4\beta(\beta-1)\approx3.71\).

## 5. Limits, stated plainly

- Theorem 1 counts words. It does not locate the least starts of the
  survivor classes, so it does not touch the binary horizon.
- The constant 97 of Corollary 4 is crude; the observed ratio stays below
  22 on the range computed.
- The use for the survivor walk sketched at the end of Section 3 is a
  plan, not a result.
- Nothing here concerns individual trajectories, cycles or divergence,
  and nothing separates \(3x+1\) from \(3x-1\).

## 6. Reproduction

```
cargo run --release --locked --bin verify-survivor-ballot-bounds
```

The run takes about one second on ten cores. It writes
`results/survivor-ballot-bounds/finite-checks.json` and
`verification.json`, which pins the SHA-256 digests of this note, of the
verifier and of the finite checks. `--checks-only PATH` writes the finite
checks only, and `--quick PATH` does the same on a smaller range. There is
no Python in this milestone.
