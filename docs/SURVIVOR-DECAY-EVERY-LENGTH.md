# Decay of the survivor coefficients at every length

**Status, 2026-12-01: a written theorem and a corollary, both ineffective,
with exact finite support for the counting steps. Not a Collatz proof.**
Theorem 1 and Corollary 2 are written mathematics without independent
human review. They rest on Lemmas 1 and 3 and Theorem 5 of
[the lineage note](DIGIT-RUN-LINEAGES.md), the last of which uses the
p-adic subspace theorem and is the reason no rate or threshold is known;
on Theorem 1 and Corollary 3 of
[the ballot note](SURVIVOR-BALLOT-BOUNDS.md); on Lemma 3 of
[the continuation note](SURVIVOR-BINARY-CONTINUATION.md) and on (1.2) and
(3.5) of [the survivor-count note](SURVIVOR-COUNT-MOST-LENGTHS.md); and on
two classical inequalities, Robbins' bounds for binomial coefficients and
Hoeffding's bound for sampling without replacement. The counting steps
are checked on finite ranges by a native Rust computation in exact
integer arithmetic; the steps that use the two classical inequalities and
the subspace theorem have no finite check. See
[the verification record](../results/survivor-decay-every-length/verification.json).
An independent model referee (not a human) checked every step, verified
Proposition 3 from the definition for four rules by brute force and
recomputed the lemmas and tables with its own code. It found no error and
no substantive gap, and judged Theorem 1 and Corollary 2 proved by the
text given the cited results; its seven minor findings are fixed in this
version, which it has not re-read.
Three steps are kernel checked, all added after that referee's reading.
Part 1 of Lemma 7 is proved in Lean 4 for all states
([`lean/SurvivorLocalLaw.lean`](../lean/SurvivorLocalLaw.lean)); Theorem 5
is proved for the two walks that are used, the survivor walk and the
walk read backwards; and Lemma 6 is proved from it
([`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean)).
Part 2 of Lemma 7 is kernel checked only in the form of the effective
note, with the constant of that note (`zero_law` in the second file).
Both files use core Lean only, no `sorry`, no native evaluation, and no
axioms other than `propext`, `Classical.choice` and `Quot.sound`. Four
further independent model referees compared the definitions and
statements of these Lean proofs with the notes and with their own brute
force, one part each, and found that they prove part 1 of Lemma 7, the
two cases of Theorem 5, Lemma 6 and the zero law of the effective note
as described. Referees also constructed hostile Lean files against the
program that reads Lean's output: the first ones passed all its checks
of the time, and after the digest of the file was pinned the later ones
passed all its other checks or all its checks of the text. That program
is described in Section 8 as what it is, a check of one recorded file.
Since 2026-12-01 the compiled Lean file is also compared, as kernel
terms, with a challenge file that holds only the definitions and the
statements (Section 8). A referee broke the first version of that
comparison with a file that runs code while it is compiled; the version
changed in answer has not been examined.
Nothing else in this note is kernel checked. The positive-integer
Collatz conjecture remains unresolved.

The continuation note and the survivor-count note proved that the Fourier
coefficients of the binary continuation of coefficient survivors are
small on average over lengths, and left every individual length open.
This note proves that they tend to zero at every length.

- **Written, ineffective.** For every odd \(h\) and \(L\ge1\), the
  coefficients \(F_{t,k}(h;L)\) of the survivor classes that carry almost
  all of \(G_t\) are \(o(\#G_{t,k})\) as \(t\to\infty\), so
  \(E_t(h;L)\to0\) and \(S_t(h;L)\to0\) (Theorem 1). Hence, for every
  fixed \(L\), the number \(M(t,L)\) of starts below \(2^t\) that survive
  \(L\) further steps is asymptotic to the density prediction
  \(\#G_{t+L}/2^L\) at **every** length (Corollary 2), where the earlier
  notes had this outside a set of lengths of density zero.
- **How.** A pairing inequality with an exact product structure
  (Proposition 3); two-sided counts of survivor paths from the ballot
  bounds, which give the local laws of the survivor walk and keep it away
  from its barrier (Lemmas 6 to 8); and the fact that digit runs of
  \(h3^{-n}\) along the corridor are short, from the lineage note
  (Lemmas 9 to 12).
- **Certified, finite.** The counting statements on finite ranges, the
  product structure for every survivor of lengths 14, 18 and 22 at four
  frequencies and two depths, and an explicit certified upper bound for
  \(|F_{t,k}|/\#G_{t,k}\) at lengths up to 800 obtained from
  Proposition 3.
- **Limits.** No rate and no explicit threshold: the proof uses the
  subspace theorem. The depth \(L\) is fixed, not proportional to \(t\), so
  the survivor exponent does not improve. The statements hold verbatim for
  \(3x-1\). No individual trajectory is controlled.

## 1. Statements

Notation is that of the continuation note and the survivor-count note:
\(\beta=\log_23\); \(G_{t,k}\) is the set of coefficient survivors of
length \(t\) with \(k\) ones, \(n_{t,k}=\#G_{t,k}\), and \(k_{\min}(t)\)
the least \(k\) with \(3^k>2^t\); for an integer \(h\) and \(L\ge0\),
\[
 F_{t,k}(h;L)=\sum_{w\in G_{t,k}}e\Bigl(\frac{hX_w}{2^{t+L}}\Bigr),\quad
 S_t=\frac1{\#G_t}\sum_kF_{t,k},\quad
 E_t(h;L)=\frac1{\#G_t}\sum_{k}\frac{|F_{t,k}(h;L)|^2}{n_{t,k}} ;
\]
\(M(t,L)\) is the number of \(0\le N<2^t\) whose parity word of length
\(t+L\) is a survivor, and \(P(t,L)=\#G_{t+L}/2^L\).

**Theorem 1.** Let \(h\) be odd and \(L\ge1\). For every \(R\ge0\),
\[
 \max_{k_{\min}(t)\le k\le k_{\min}(t)+R}\frac{|F_{t,k}(h;L)|}{n_{t,k}}
 \longrightarrow0\qquad(t\to\infty).
\]
Consequently \(E_t(h;L)\to0\) for every integer \(h\) not divisible by
\(2^L\), and \(S_t(h;L)\to0\).

**Corollary 2.** For every fixed \(L\ge1\),
\(M(t,L)/P(t,L)\to1\) as \(t\to\infty\).

*Proof of the consequences, given the first statement.* Let \(h\) be odd.
Since \(|F_{t,k}|\le n_{t,k}\),
\[
 E_t(h;L)\le\max_{k\le k_{\min}(t)+R}\Bigl(\frac{|F_{t,k}|}{n_{t,k}}\Bigr)^2
 +\frac1{\#G_t}\sum_{k>k_{\min}(t)+R}n_{t,k}.
\]
By Corollary 3 of the ballot note the last term is at most
\(\beta\sum_{r>R}(1+3r)(\beta-1)^r+1/\#G_t\), where \(1/\#G_t\) accounts
for the all-ones word; this is small for large \(R\), uniformly in \(t\).
So \(E_t(h;L)\to0\). If \(h=2^ah'\) with \(h'\) odd and \(a<L\), then
\(E_t(h;L)=E_t(h';L-a)\) by (1.2) of the survivor-count note. Finally
\(|S_t|^2\le E_t\). For Corollary 2, inequality (3.5) of the
survivor-count note says, for \(t\ge r+1\),
\[
 \Bigl|\frac{M(t,L)}{P(t,L)}-1\Bigr|\le\frac{2^{L+1}}{\#G_L\,\#G_{r+1}}
 +\Bigl(\frac{2^L}{\#G_L}\sum_{h:\ 2^L\nmid h}\hat K(h)^2E_t(h;L)\Bigr)^{1/2},
\]
where \(\hat K\ge0\) depends on \(L\) and \(r\) only and
\(\sum_h\hat K(h)^2<\infty\). Given \(\delta>0\), fix \(r\) so that the
first term is below \(\delta\). Since \(0\le E_t\le1\), the sum over
\(|h|>H\) is small for large \(H\) uniformly in \(t\), and each of the
finitely many remaining terms tends to zero. \(\square\)

The rest of the note proves the first statement of Theorem 1. Fix an odd
\(h\ge1\) and \(L\ge1\) (the coefficient for \(-h\) is the complex
conjugate), and put \(T_*=t+L\), \(Y_n=h3^{-n}\in\mathbf Z_2\) and
\(\omega(n,D)=e\bigl(-(Y_n\bmod2^D)/2^D\bigr)\), as in the continuation
note.

## 2. The pairing inequality

Write a word as \(w=w_0w_1\cdots w_{t-1}\) and let \(k_p\) be the number of
ones among \(w_0,\dots,w_{p-1}\).

**Scans.** A *rule* is a function \(d\) from finite sequences of symbols
to \(\{\text{single},\text{pair}\}\). The *scan* of \(w\) starts at
\(p=0\) with the empty sequence \(I\). While \(p<t\): if \(p=t-1\) or
\(d(I)\) is single, append the symbol \((\text{single},w_p)\) to \(I\) and
replace \(p\) by \(p+1\); otherwise append
\((\text{pair},w_p+w_{p+1})\) and replace \(p\) by \(p+2\). The final
sequence \(I(w)\) is the *profile* of \(w\). A profile determines the
positions of its singles and pairs and the numbers \(k_p\) at their
starting positions. A pair at positions \((p,p+1)\) with symbol 1 is
*swappable*, and it is *free* if \(3^{k_p}>2^{p+1}\).

**Proposition 3.** For every rule, every \(t\ge2\), every class
\(G_{t,k}\) and every \(h\), \(L\ge1\),
\[
 |F_{t,k}(h;L)|\le\sum_{w\in G_{t,k}}\ \prod_{(p,p+1)}\gamma_p(w),
 \qquad
 \gamma_p=\tfrac12\bigl|\omega(k_p+1,D_p)+\omega(k_p+1,D_p+1)\bigr|,
 \quad D_p=T_*-p-1,
\]
where the product is over the free swappable pairs of the profile of
\(w\). More precisely, let \(I\) be the profile of a word of \(G_{t,k}\).

1. The words of \(G_{t,k}\) with profile \(I\) are exactly those obtained
   from the symbols of \(I\) by writing 10 at every swappable pair that is
   not free and 10 or 01, independently, at every free one. If \(I\) has
   \(f\) free pairs there are \(2^f\) of them.
2. Their coefficients add up to a number of modulus
   \(2^f\prod\gamma_p\).
3. Let \(J\) be an initial segment of \(I\), ending just before position
   \(p\) with \(k_p=k'\). Under the uniform measure on \(G_{t,k}\),
   conditional on the scan beginning with \(J\), the word
   \(w_pw_{p+1}\cdots w_{t-1}\) is uniformly distributed over the
   *completions* from \((p,k')\): the words \(c\) of length \(t-p\) with
   \(k-k'\) ones such that \(3^{k'+m_i}>2^{p+i}\) for every prefix of \(c\)
   of length \(i\ge1\) with \(m_i\) ones.

*Proof.* The number of ones in the prefix of length \(i\) of a word with
profile \(I\) is determined by \(I\), except when \(i=p+1\) for a
swappable pair \((p,p+1)\), where it is \(k_p+1\) for 10 and \(k_p\) for
01. Some word with profile \(I\) is a survivor, so every condition
\(3^{k_i}>2^i\) that \(I\) determines holds. At a swappable pair, 10 needs
\(3^{k_p+1}>2^{p+1}\), which holds because \(3^{k_p}>2^p\) if \(p\ge1\)
and because \(3>2\) if \(p=0\); and 01 needs \(3^{k_p}>2^{p+1}\), which is
freeness. The decisions of the rule depend on the symbols only, so every
word obtained in this way has profile \(I\). This is part 1.

By part 1 of Lemma 3 of the continuation note,
\(e(hX_w/2^{T_*})=\prod_i\omega(i+1,T_*-\tau_i)\) over the ones of \(w\),
the \(i\)-th one being at position \(\tau_i\). For the words of part 1,
the ones outside the swappable pairs have the same index and position.
The one of a swappable pair \((p,p+1)\) has index \(k_p\) and position
\(p\) for 10 and \(p+1\) for 01. So the sum over these words is a
unimodular number times
\(\prod_{\text{free}}\bigl(\omega(k_p+1,T_*-p)+\omega(k_p+1,T_*-p-1)\bigr)\),
which is part 2. Summing the moduli over the profiles gives the
inequality, since a profile with \(f\) free pairs is shared by \(2^f\)
words.

For part 3, a word of \(G_{t,k}\) whose scan begins with \(J\) consists
of a choice at each swappable pair of \(J\) and a word \(c\) of length
\(t-p\). The survival conditions for prefixes of length at most \(p\)
involve the choices only, and those for longer prefixes involve \(k'\)
and \(c\) only; later decisions of the rule depend on symbols, hence on
\(c\) only. So the set is a product, and \(c\) ranges over the
completions. \(\square\)

**Lemma 4 (gain).** If binary digits \(D\) and \(D-1\) of \(Y_n\) differ,
\(D\ge1\), then \(|\omega(n,D)+\omega(n,D+1)|\le\sqrt2\). So a free
swappable pair has \(\gamma_p\le2^{-1/2}\) whenever digits \(D_p\) and
\(D_p-1\) of \(Y_{k_p+1}\) differ.

*Proof.* This is in the proof of Proposition 6 of the continuation note:
with \(\varphi_D=(Y_n\bmod2^D)/2^D\) and \(b\) the digit \(D\),
\(\varphi_{D+1}-\varphi_D=(b-\varphi_D)/2\). If \(b=0\) and digit \(D-1\)
is one then \(\varphi_D\ge\tfrac12\); if \(b=1\) and digit \(D-1\) is zero
then \(\varphi_D<\tfrac12\). In both cases
\(\tfrac14\le|\varphi_{D+1}-\varphi_D|\le\tfrac12\), so the two phases
differ by an angle between \(\pi/2\) and \(\pi\). Here \(D_p\ge L+1\).
\(\square\)

We call a pair \((n,D)\) with \(n\ge1\), \(D\ge1\) a *bottom point* if
digits \(D\) and \(D-1\) of \(Y_n\) differ, that is, if \(D\) is the
bottom of a run of \(Y_n\) in the sense of the lineage note. The *point*
of a scan at position \(p\le t-2\) is \((k_p+1,\ T_*-p-1)\). So a free
swappable pair formed at a bottom point gains the factor \(2^{-1/2}\).

## 3. Counting survivor paths

**Theorem 5 (ballot bounds, general steps).** Let \(u,d>0\) with \(u/d\)
irrational, and let \(A\ge1\), \(B\ge1\) be integers with
\(\theta=Au-Bd>0\). Let \(W_{u,d}(A,B)\) be the number of words with \(A\)
letters U and \(B\) letters D such that every nonempty prefix, with \(a'\)
letters U and \(b'\) letters D, has height \(a'u-b'd>0\). Then, with
\(m=\lceil\theta/u\rceil\),
\[
 \frac m{A+B}\binom{A+B}A\le W_{u,d}(A,B)\le\frac m{A+1}\binom{A+B}A .
\]

*Proof.* This is the proof of Theorem 1 of the ballot note, word for
word, with the up-step \(\beta-1\) replaced by \(u\) and the down-step
\(1\) by \(d\). Heights at different indices of the periodic extension
differ because \(u/d\) is irrational; good indices have gaps at most
\(u\), and a good index entered by a U has a good predecessor at distance
exactly \(u\). So every word has at least \(\theta/u\) good rotations and
at most \(\theta/u\) good rotations ending in U, and \(\theta/u=A-Bd/u\)
is not an integer. The upper bound applies the second statement to the
class \((A+1,B)\), whose words ending in U are the words counted by
\(W_{u,d}(A,B)\) followed by U. \(\square\)

For \(u=\beta-1\), \(d=1\) this is Theorem 1 of the ballot note. We use it
for the survivor walk read backwards, \(u=1\) and \(d=\beta-1\), where the
letters U are the zeros and \(m=\lceil A-B(\beta-1)\rceil\). These two
cases, and no others, are kernel checked in
[`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean), in
integers: the heights are replaced by natural-number weights, and for the
walk read backwards the condition on a prefix with \(a'\) letters U and
\(b'\) letters D is \(3^{b'}<2^{a'+b'}\) and \(m\) is given by
\(2^{m-1}3^B<2^{A+B}<2^m3^B\). In that file a one is the letter U and a
zero the letter D. The Lean statements hold for every \(m\) with these
inequalities; that such an \(m\) exists, is unique and equals
\(\lceil A-B(\beta-1)\rceil\) is not formalised.

**States.** Fix a class \((t,K)\) with end height
\(\eta=K\beta-t>0\), and put \(q=\lceil\eta\rceil\). A *state* is a pair
\((s,k)\), \(0\le s\le t\), that is \((0,0)\) or has \(3^k>2^s\); its
height is \(H=k\beta-s\). Put \(n=t-s\), \(a=K-k\), \(z=n-a\) and
\(\theta=z-a(\beta-1)=H-\eta\). Let \(N(s,k)\) be the number of
completions from \((s,k)\), as in part 3 of Proposition 3.

**Lemma 6 (completions).** Let \((s,k)\) be a state with \(a\ge1\) and
\(z\ge0\). Then
\[
 N(s,k)\le\frac{\lceil\theta\rceil+q}{z+q+1}\binom{n+q}a,
 \qquad\text{and}\qquad
 N(s,k)\ge\frac{\lceil\theta\rceil}n\binom na\ \text{ if }\theta>0 .
\]

*Proof.* A completion is a word \(c\) of length \(n\) with \(a\) ones
whose heights, starting from \(H\), are positive after every letter; the
last one is \(\eta\). Read \(c\) backwards, and write U for a zero, which
now raises the height by one, and D for a one, which lowers it by
\(\beta-1\). The heights met are the same, so \(N(s,k)\) is the number of
words with \(z\) letters U and \(a\) letters D whose prefix heights
\(\sigma_i\), counted from zero, satisfy \(\eta+\sigma_i>0\) for
\(0\le i\le n-1\): these are the heights at the times \(t,t-1,\dots,s+1\).
The last prefix height is \(\sigma_n=\theta\), and \(\eta+\theta=H\) is
the height of the state itself, which is not a condition. The words with
\(\sigma_i>0\) for all \(1\le i\le n\) are among them, which gives the
lower bound by Theorem 5 with \(u=1\), \(d=\beta-1\). Putting \(q\)
letters U in front is an injection into the words with \(z+q\) letters U
and \(a\) letters D all of whose prefix heights are positive: the first
\(q\) heights are \(1,\dots,q\); the next ones are
\(q+\sigma_i>q-\eta>0\) for \(i\le n-1\); and the last is
\(q+\theta=(q-\eta)+H>0\), because \(H\ge0\) and \(q>\eta\), \(\eta\)
being irrational. Theorem 5 bounds their number, and
\(\lceil\theta+q\rceil=\lceil\theta\rceil+q\). \(\square\)

*Lemma 6 in Lean.* [`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean)
proves the two bounds in integers, by the argument above. `Comp s k c`
is the description of a completion by prefixes, `NC s k n a` is the
number of completions from \((s,k)\) with \(n\) letters, \(a\) of them
ones, and `GR A B` is the number of words with \(A\) ones and \(B\) zeros
all of whose nonempty prefixes, of length \(i\) with \(b\) zeros, have
\(3^b<2^i\); in that file a one is the letter U. With \(n=a+z\) it proves
\[
 \texttt{GR}\ z\ a\le\texttt{NC}\ s\ k\ n\ a\ \text{ if }2^{s+n}<3^{k+a},
 \qquad
 \texttt{NC}\ s\ k\ n\ a\le\texttt{GR}\ (z+q)\ a\ \text{ if }2^s\le3^k
 \text{ and }3^{k+a}<2^{s+n+q}
\]
(`GR_le_NC`, `NC_le_GR`): the words with all prefix heights positive are
among the reversed completions, and putting \(q\) letters U in front is
an injection. With the two cases of Theorem 5 this gives
\[
 m\tbinom na\le n\,\texttt{NC}\ s\ k\ n\ a\quad
 \text{if }n>0,\ 2^{s+n}<3^{k+a},\ m\ge1,\ 2^{m-1}3^a<2^n,
\]
\[
 (z+q+1)\,\texttt{NC}\ s\ k\ n\ a\le m\tbinom{n+q}a\quad
 \text{if }2^s\le3^k,\ 3^{k+a}<2^{s+n+q},\ 2^{n+q}<2^m3^a
\]
(`completions_lower`, `completions_upper`). Here \(2^{s+n}<3^{k+a}\) says
that the end height \(\eta\) is positive, \(2^s\le3^k\) that \(H\ge0\),
\(3^{k+a}<2^{s+n+q}\) that \(q>\eta\), \(2^{m-1}3^a<2^n\) that
\(m-1<\theta\), and \(2^{n+q}<2^m3^a\) that \(\theta+q<m\). So the first
line with \(m=\lceil\theta\rceil\) is the lower bound of the lemma and the
second with \(q=\lceil\eta\rceil\) and \(m=\lceil\theta\rceil+q\) is the
upper bound; that these ceilings satisfy the inequalities is not
formalised. They do under the hypotheses of the lemma. The Lean
statements do not assume \(a\ge1\); for \(a=0\) the number \(\theta\) is
an integer, \(m=\lceil\theta\rceil+q\) does not satisfy
\(2^{n+q}<2^m3^a\), and the upper bound of the lemma would be false, so
the hypothesis \(a\ge1\) of the lemma is needed for its formula. The
numbers `NC s k n a` and the numbers `N s k n a` of the other Lean file
count the same words, by `comp_iff` of that file. This comparison across
two files is not kernel checked. Each of the two is evaluated by the
kernel on small states and compared with a native count, by the verifier
that checks its file: two programs and two sets of states, described in
Section 6.

**Lemma 7 (local laws).** Let \((s,k)\) be a state with \(N(s,k)>0\),
\(a\ge1\), and take a uniformly distributed completion.

1. Its first letter is a one with probability at least \(a/n\).
2. If \(H\ge\eta+2\), its first letter is a zero with probability at
   least \(c_0(\eta)=1/(1+C(\eta))\), where
   \(C(\eta)=14\,(4+q)\,(1+\eta)\,(3(1+q))^q\).

*Proof.* Part 1. Turning one of the ones of a completion from
\((s+1,k)\) into a zero gives a completion from \((s+1,k+1)\): the
numbers of ones in its prefixes, counted from \(k+1\), are at least the
old ones counted from \(k\). A completion from \((s+1,k)\) has \(a\) ones
and \(z-1\) zeros, so it has \(a\) images, and each image has at most
\(z\) preimages. So \(N(s+1,k+1)\ge(a/z)N(s+1,k)\), and the probability of
a one, \(N(s+1,k+1)/(N(s+1,k)+N(s+1,k+1))\), is at least \(a/(a+z)\). (If
\((s+1,k)\) is not a state the probability is one.)

Part 2. The probability of a zero is \(1/(1+\rho)\) with
\(\rho=N(s+1,k+1)/N(s+1,k)\). The state \((s+1,k)\) has
\(n'=n-1\) letters left, \(a\) ones, \(z'=z-1\) zeros and
\(\theta'=H-1-\eta\ge1\); the state \((s+1,k+1)\) has \(a-1\) ones, \(z\)
zeros and \(\theta'+\beta\). If \(a=1\), then \(N(s+1,k+1)=1\) and
\(\rho\le1\). Otherwise Lemma 6 gives
\[
 \rho\le\frac{\lceil\theta'+\beta\rceil+q}{z+q+1}\binom{n'+q}{a-1}\cdot
 \frac{n'}{\lceil\theta'\rceil\binom{n'}a}
 \le\frac{\lceil\theta'\rceil+2+q}{\lceil\theta'\rceil}\cdot
 \Bigl(\frac{n'+q}{z'+2}\Bigr)^q\cdot\frac a{z'+1}\cdot\frac{n'}{z+q+1},
\]
because \(\binom{n'+q}{a-1}/\binom{n'}{a-1}\le((n'+q)/(n'-a+2))^q\) and
\(\binom{n'}{a-1}/\binom{n'}a=a/(n'-a+1)\). From \(a\beta=n+\eta-H\) we get
\(z=(n(\beta-1)+H-\eta)/\beta\ge n(\beta-1)/\beta>n/3\) and
\(a\le n(1+\eta)/\beta\). So the four factors are at most \(3+q\),
\((3(1+q))^q\), \(3(1+\eta)/\beta\) and \(3\), and
\(9(3+q)/\beta<14(4+q)\). \(\square\)

*Part 1 in Lean.* [`lean/SurvivorLocalLaw.lean`](../lean/SurvivorLocalLaw.lean)
proves part 1 for every state, with a different argument. It defines the
completions from \((s,k)\) letter by letter, proves that this is the
description by prefixes used above (`comp_iff`), and lets `N s k n a` be
the number of completions from \((s,k)\) with \(n\) letters, \(a\) of
them ones; so \(N(s,k)\) is `N s k (t-s) (K-k)` for \(k\le K\). It proves
the recursion by the first letter (`N_succ_zero`, `N_succ_succ`), that
the first term of that recursion counts the completions that begin with
a one (`N_begin_one`), and, by induction on
the number of letters, a comparison of two states at the same time
(`ratio_adjacent`): if \((s,k)\) has \(a\ge1\) ones and \(z\) zeros left,
so that \((s,k+1)\) has \(a-1\) ones and \(z+1\) zeros left, then
\[
 a\,N(s,k)\le(z+1)\,N(s,k+1).
\]
Applied to the two states reached from \((s,k)\) by a zero and by a one,
this gives \(aN_0\le zN_1\) for the numbers \(N_0,N_1\) of completions
that begin with a zero and with a one, hence
\(a\,N(s,k)\le n\,N_1\) (`one_probability`), which is part 1.

*Part 2 in Lean.* Part 2 is not formalised with the constant
\(C(\eta)\). Lemma 5 of [the effective note](SURVIVOR-DECAY-EFFECTIVE.md)
has the hypotheses \(a\ge1\) and \(H\ge\eta+2\) of part 2, without
\(N(s,k)>0\), which follows from them, and has the constant
\(\rho_0(q)\) of that note in place of \(C(\eta)\); it is proved in Lean
in integer form (`zero_law` in `lean/SurvivorBallotBounds.lean`), as
described there.

**Lemma 8 (the walk stays in the bulk).** Fix \(R\ge0\) and
\(H_0\ge1\). Let \(\mu\) be the uniform measure on \(G_{t,K}\) with
\(K=k_{\min}(t)+r_0\), \(0\le r_0\le R\), and for \(w\in G_{t,K}\) let
\(H_s=k_s\beta-s\). Then, uniformly in \(r_0\),
\[
 \mu\bigl(\exists\,s\in[t/3,2t/3]:\ H_s<H_0\ \text{or}\ H_s>(t-s)/2-2\bigr)
 \longrightarrow0\qquad(t\to\infty).
\]

*Proof.* The words of \(G_{t,K}\) with \(k_s=k\) number
\(\#G_{s,k}N(s,k)\), and \(\#G_{t,K}\ge\binom tK/t\). Let
\(s\in[t/3,2t/3]\), so \(n=t-s\in[t/3,2t/3]\), and note
\(\eta<\beta(R+1)\), \(q\le2R+3\).

*Low states.* Let \(H<H_0\). By Theorem 1 of the ballot note,
\(\#G_{s,k}\le(H/(\beta-1)+1)\binom sk/(k+1)\); by Lemma 6,
\(N(s,k)\le(H+q+1)\binom{n+q}a/(z+q+1)\) and
\(\binom{n+q}a\le((n+q)/(z+1))^q\binom na\). For large \(t\) the
numbers \(k\), \(s-k\), \(a\), \(z\) are all at least \(t/12\), because
\(k\beta=s+H\) and \(a\beta=n+\eta-H\) with \(H<H_0\). So
\[
 \mu(k_s=k)\le C_1\,\frac{\binom sk\binom na}{\binom tK}\cdot\frac1t
\]
with \(C_1\) depending on \(R\) and \(H_0\) only. By Robbins' bounds
\(2^{NH_2(x)}/\sqrt{8Nx(1-x)}\le\binom N{xN}\le2^{NH_2(x)}/\sqrt{2\pi Nx(1-x)}\)
(MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, Chapter
10, Lemma 7) and the concavity of the binary entropy \(H_2\),
\[
 \frac{\binom sk\binom na}{\binom tK}\le
 \frac{\sqrt8}{2\pi}\sqrt{\frac{s\,n\,K(t-K)}{t\,k(s-k)\,a\,z}}\le\frac{C_2}{\sqrt t}.
\]
At each \(s\) fewer than \(H_0+1\) values of \(k\) have \(0<H<H_0\), and
there are at most \(t\) values of \(s\). So the low states have total
probability at most \(C_1C_2(H_0+1)/\sqrt t\).

*High states.* Let \(H>n/2-2\). Then \(\mu(k_s=k)\le
t\binom sk\binom na/\binom tK\), which is \(t\) times the probability that
a uniformly random word with \(K\) ones has \(k\) ones among its first
\(s\) letters. The mean of that number is \(sK/t=s(1+\eta/t)/\beta\), and
\(k=(s+H)/\beta\) exceeds it by at least \((n/2-2-\eta)/\beta\ge t/12\) for
large \(t\). By Hoeffding's inequality for sampling without replacement
(Hoeffding 1963, Section 6) the probability of such a deviation is at
most \(\exp(-2(t/12)^2/s)\le e^{-t/72}\). Summing over at most \(t^2\)
pairs \((s,k)\) gives at most \(t^3e^{-t/72}\). \(\square\)

## 4. The walk among the runs

Runs, numbers \(q\), successors and lineages of \(Y_n=h3^{-n}\) are as in
the lineage note; we write \(q_\rho\) for the number of a run, to keep
\(q\) for \(\lceil\eta\rceil\).

**Lemma 9 (alternation on the whole range).** Let \([a,b]\) be a run of
\(Y_n\), \(n\ge1\), with \(3\nmid q_\rho\). Then the digits of \(Y_{n+1}\)
at the positions \(a,\dots,b\) alternate.

*Proof.* \(Y_{n+1}\equiv q_\rho/3\pmod{2^{b+1}}\). If \(a\ge1\), then
\(|q_\rho|<2^a\): by Lemma 1 of the lineage note \(|q_\rho|\le2^a\), and
\(q_\rho\equiv Y_n\pmod{2^a}\) is odd. So fact (T1) in the proof of Lemma 3
of the lineage note applies with \(N=q_\rho\) and \(p=a\). If \(a=0\) then
\(q_\rho=-1\), and \(-1/3=\sum_j4^j\) has alternating digits from
position 0. \(\square\)

In Lemmas 10 and 11 the columns \(n\) are larger than the exponent of
three in \(h\), so that \(Y_n\) is not an integer and every position lies
in a run with a finite top.

**Lemma 10 (one step).** Let \(D\ge2\), let \([a,b]\) be the
run of \(Y_n\) through position \(D\), and \(r=D-a\).

1. If \(r\ge1\), the position \(D-1\) lies in the same run, at distance
   \(r-1\) from its bottom.
2. If \(r\ge2\) and \(3\mid q_\rho\), the position \(D-1\) lies in the
   successor run of \(Y_{n+1}\), at distance at least \(r\) from its
   bottom.
3. If \(r\ge2\) and \(3\nmid q_\rho\), then \((n+1,D-1)\) is a bottom
   point.

*Proof.* Part 1 is clear. Part 2: the successor is \([a',b]\) with
\(a'\le a-1\) (Lemma 3 of the lineage note), and \(a'<D-1\le b\). Part 3:
by Lemma 9 the digits of \(Y_{n+1}\) at \(D-1\) and \(D-2\), both in
\([a,b]\), differ. \(\square\)

**The rule.** From now on the rule is: *at position \(p\le t-2\) form a
pair if the point \((k_p+1,T_*-p-1)\) is a bottom point, and reveal a
single letter otherwise.* The decision depends on \(p\) and \(k_p\), which
the symbols determine. Call a scan position \(p\le t-2\) with point
\((n,D)\), in the run \([a,b]\) of \(Y_n\), *bottom*, *near* or *deep*
according as \(r=D-a\) is \(0\), \(1\) or at least \(2\).

**Lemma 11 (deep stretches).** Along the scan of any word:

1. after a near position \(p\le t-3\), if the next letter is a zero, the
   next position is bottom;
2. after a deep position the scan reveals one letter, and the next
   position is deep in the same lineage, or near in the same run, or
   bottom;
3. so a maximal sequence of consecutive deep positions stays in one
   lineage, its points have depths \(D,D-1,D-2,\dots\), and if its last
   point lies in the run \([a,b]\) the sequence has at most \(b-a+1\)
   positions.

*Proof.* A single letter \(x\) moves the point from \((n,D)\) to
\((n+x,D-1)\). Parts 1 and 2 are Lemma 10. For part 3, bottoms decrease
and tops are constant along a lineage (lineage note, Section 3), so all
the depths of the sequence lie in \([a,b]\), and they are distinct.
\(\square\)

**Lemma 12 (deep stretches are short).** For every \(\varepsilon>0\)
there is \(t_1\), depending on \(h\), \(L\) and \(\varepsilon\), such that
for \(t\ge t_1\) and every survivor of every class of length \(t\),
every sequence of consecutive deep positions \(p\ge t/3\) has at most
\(\varepsilon t\) positions.

*Proof.* The point of a position \(p\) of a survivor lies in the corridor
region \(R_{t,L}\) of the lineage note, because \(k_p\beta>p\) for
\(p\ge1\). For \(p\ge t/3\) its column \(k_p+1\) exceeds \(t/(3\beta)\),
so for large \(t\) the column is larger than the exponent of three in
\(h\), and \(Y_n\) is not an integer: its runs are finite. Apply Theorem 5
of the lineage note with \(\varepsilon/8\). As in the proof of its
Corollary 6, for large \(t\) no run of the finite exceptional set meets
\(R_{t,L}\), so the run \([a,b]\) of the last point of the sequence
satisfies (4.1) there with column at most \(t\) and \(a\le t+L\). Hence
\(b-a+1\le\varepsilon t\) for large \(t\), and Lemma 11 applies.
\(\square\)

## 5. Proof of Theorem 1

Fix \(R\ge0\) and \(\delta>0\). All constants below depend on \(R\) only,
unless said otherwise. Let \(K=k_{\min}(t)+r_0\) with \(0\le r_0\le R\),
so \(0<\eta<\beta(R+1)\), and let \(\mu\) be the uniform measure on
\(G_{t,K}\). Let \(c_0=1/(1+C(\beta(R+1)))\) with \(C\) from Lemma 7,
which is increasing, and
\[
 p_*=\frac{c_0^2}{2\beta},\qquad \lambda=1-p_*\bigl(1-2^{-1/2}\bigr)<1 .
\]
Choose \(\varepsilon>0\) with
\(\lambda^{\lfloor1/(4\varepsilon)\rfloor-1}<\delta/2\).

**Trials.** Scan with the rule of Section 4. Call a position *middle* if
\(t/3\le p\le2t/3-3\), and *close* if it is middle and bottom or near. For
a close position \(p\) let \(\mathcal G_p\) be the event

- that \(w_p+w_{p+1}=1\), if \(p\) is bottom;
- that \(w_p=0\) and \(w_{p+1}+w_{p+2}=1\), if \(p\) is near.

Say that the state at \(p\) is *in the bulk* if
\(\eta+5\le H_p\le(t-p)/2-2\), and let \(\mathcal S_p\) be the event that
\(\mathcal G_p\) holds or the state at \(p\) is not in the bulk.

*Claim 1.* If \(\mathcal G_p\) holds and the state at \(p\) is in the
bulk, the scan forms a free swappable pair at a bottom point, at
positions \((p,p+1)\) or \((p+1,p+2)\). Indeed, at a bottom position the
rule forms the pair \((p,p+1)\), which is swappable under
\(\mathcal G_p\) and free because \(H_p>1\). At a near position a zero
leads to a bottom position \(p+1\) by Lemma 11, where the rule forms the
pair \((p+1,p+2)\), swappable under \(\mathcal G_p\) and free because
\(H_{p+1}=H_p-1>1\). By Lemma 4 the pair has \(\gamma\le2^{-1/2}\).

*Claim 2.* Conditional on the symbols revealed before a close position
\(p\), the event \(\mathcal S_p\) has probability at least \(p_*\). If
the state is not in the bulk this is trivial. Otherwise the states
\((p,k)\), \((p+1,k)\) and \((p+2,k)\), of heights \(H_p\), \(H_p-1\),
\(H_p-2\), are at least \(\eta+2\), so both parts of Lemma 7 apply, and by part 3
of Proposition 3 the coming letters form a uniform completion. So
\(w_p=0\) has probability at least \(c_0\); given \(w_p=0\), \(w_{p+1}=0\)
has probability at least \(c_0\) and \(w_{p+1}=1\) at least
\(a/n\ge1/(2\beta)\); and given \(w_p=w_{p+1}=0\), \(w_{p+2}=1\) has
probability at least \(1/(2\beta)\). Here \(a/n\ge1/(2\beta)\) because
\(a\beta=n+\eta-H\ge n/2\).

*Claim 3.* For \(t\) large in terms of \(h\), \(L\) and \(\varepsilon\),
the scan of every word of \(G_{t,K}\) has close positions
\(p_1<p_2<\dots<p_M\), \(M=\lfloor1/(4\varepsilon)\rfloor-1\), with
\(p_{i+1}\ge p_i+3\), where \(p_1\) is the first close position and
\(p_{i+1}\) the first close position at or after \(p_i+3\). Indeed every
middle position is bottom, near or deep, and by Lemma 12 at most
\(\varepsilon t\) consecutive positions are deep; positions advance by at
most two; so between \(p_i+3\) and the next close position there are at
most \(\varepsilon t+2\) letters, and the middle range has at least
\(t/3-4\) letters.

**Domination.** The positions \(p_i\) are stopping times for the scan:
whether a position is close, and whether it is at or after \(p_i+3\),
depends on the symbols revealed before it. The event \(\mathcal S_{p_i}\)
depends on \(w_{p_i},w_{p_i+1},w_{p_i+2}\) only, in fact on symbols that
the scan reveals before it reaches \(p_{i+1}\). By Claim 2 and induction,
the number \(X\) of indices \(i\le M\) for which \(\mathcal S_{p_i}\)
holds stochastically dominates a binomial variable with parameters \(M\)
and \(p_*\), so
\(\mathbf E_\mu2^{-X/2}\le\bigl(1-p_*+p_*2^{-1/2}\bigr)^M=\lambda^M\).

**Conclusion.** Let \(\mathcal B\) be the event that the state is in the
bulk at every middle position. On \(\mathcal B\), by Claim 1, the profile
of \(w\) has at least \(X\) free swappable pairs with
\(\gamma\le2^{-1/2}\), distinct because \(p_{i+1}\ge p_i+3\). All factors
\(\gamma\) are at most one. By Proposition 3,
\[
 \frac{|F_{t,K}(h;L)|}{n_{t,K}}\le\mathbf E_\mu\prod\gamma_p
 \le\mu(\mathcal B^c)+\mathbf E_\mu2^{-X/2}\le\mu(\mathcal B^c)+\lambda^M .
\]
By Lemma 8 with \(H_0=\beta(R+1)+5\), \(\mu(\mathcal B^c)<\delta/2\) for
large \(t\), uniformly in \(r_0\le R\), and \(\lambda^M<\delta/2\) by the
choice of \(\varepsilon\). So the left side is below \(\delta\) for all
large \(t\) and all \(r_0\le R\). \(\square\)

The proof gives no rate: \(t\) must exceed the threshold of Lemma 12,
which comes from the subspace theorem. Everything else is explicit. With
an effective bound for the length of the runs of \(h3^{-n}\) along the
corridor, the same argument would give an explicit rate.
(**Update, 2026-12-01:** [the effective note](SURVIVOR-DECAY-EFFECTIVE.md)
does this with Yu's theorem on linear forms in p-adic logarithms. The
bound on runs it gives is weaker, so the argument is rearranged, and
Lemma 7 is replaced by a local law with a polynomial constant. The
resulting bounds are explicit and astronomically weak.)

## 6. Certified data

Every number in this section is in
[the finite checks](../results/survivor-decay-every-length/finite-checks.json).
Probabilities are rounded down to three decimals.

- **Theorem 5 for the reversed walk.** Both bounds, in exact integers,
  for all 113,456 classes with \(A,B\ge1\) and \(A+B\le600\) (equality 609
  times in the lower bound and 1,196 times in the upper), and the counts
  of good rotations, at least \(m\) in all and at most \(m-1\) ending in
  U, for all 1,793,846 words of length 2 to 20 with both letters and
  positive total height.
- **Lemmas 6 and 7.** For \(t\in\{60,120,200,300\}\) and
  \(K=k_{\min}(t)+r_0\), \(r_0=0,\dots,3\), the verifier computes
  \(N(s,k)\) for every state and checks the upper bound of Lemma 6 and
  part 1 of Lemma 7 at every state with \(a\ge1\) (1,134 to 29,442 states
  per class), the lower bound of Lemma 6 wherever \(\theta>0\), and part 2
  of Lemma 7, with \(\lceil\eta\rceil\) for \(\eta\) in the constant, at
  every state with \(H\ge\eta+2\) (1,050 to 27,959 states per class). The
  table gives the least probability of a zero over those states, the least
  probability of a one over the states with \(\eta+2\le H\le n/2\), and
  the exact probability that some middle position is not in the bulk
  \(\eta+5\le H_p\le(t-p)/2-2\) of Section 5.

| \(t\) | \(r_0\) | least \(\Pr(0)\) | least \(\Pr(1)\) | leaves the bulk |
|---:|---:|---:|---:|---:|
| 60 | 0 | 0.258 | 0.329 | 0.948 |
| 60 | 3 | 0.380 | 0.372 | 1.000 |
| 120 | 0 | 0.259 | 0.322 | 0.839 |
| 120 | 3 | 0.355 | 0.344 | 0.991 |
| 200 | 0 | 0.280 | 0.320 | 0.784 |
| 200 | 3 | 0.348 | 0.335 | 0.971 |
| 300 | 0 | 0.272 | 0.318 | 0.662 |
| 300 | 1 | 0.307 | 0.321 | 0.785 |
| 300 | 2 | 0.327 | 0.325 | 0.868 |
| 300 | 3 | 0.340 | 0.328 | 0.921 |

  The local probabilities are bounded below, as Lemma 7 says; the table
  records minima only. The last
  column shows how far these lengths are from the regime of the proof:
  Lemma 8 bounds that probability by a constant over \(\sqrt t\), with a
  large constant, and at \(t=300\) the probability is still 0.66 for the
  lowest class.
- **Scans.** For every survivor of length 14, 18 and 22 (734, 7,495 and
  93,222 words), every \(h\in\{1,3,5,7\}\) and \(L\in\{1,2\}\), scanned
  with the rule of Section 4: each profile has exactly \(2^f\) survivors
  (part 1 of Proposition 3); \(hX_w\) differs from \(hX\) of the word with
  10 at every swappable pair by the sum of \(-h2^p3^{-(k_p+1)}\) over the
  pairs where \(w\) has 01, modulo \(2^{t+L}\) (the congruence behind part
  2); at every free swappable pair the two phases differ by between a
  quarter and a half turn (Lemma 4); every transition between
  consecutive positions obeys Lemmas 10 and 11, a deep position that
  follows a deep position lies in the same run or in its successor, and
  every sequence of deep positions is at most as long as its last run. The
  longest sequence of deep positions has length 7. The inequality of
  Proposition 3 itself is not evaluated here; the referee checked it from
  the definition for lengths up to 14.
- **Lemma 7, part 1, kernel proof.** The verifier checks
  `lean/SurvivorLocalLaw.lean` as described in Section 8: the statements
  of its seven root theorems are the recorded ones, they depend on no
  axiom other than `propext`, `Classical.choice` and `Quot.sound`, and
  the Lean kernel evaluates 82 completion counts `N s k (t-s) (K-k)` to
  the values that the verifier computes itself: one for each of the two
  classes \((t,K)=(8,6)\) and \((9,7)\) and each state \((s,k)\) of that
  class in the sense of Section 3, that is \(0\le s\le t\) and
  \((s,k)=(0,0)\) or \(3^k>2^s\), with \(0\le k\le K\) and
  \(K-k\le t-s\); 36 for the first class and 46 for the second. Such a
  pair may have \(k>s\), and then no survivor path passes through it.
  (The state \((9,6)\) of the class \((9,7)\) is left out by the last
  condition: it has one more one to place and no letter left.)
- **Theorem 5 for the two walks, and Lemma 6, kernel proofs.** These are
  in `lean/SurvivorBallotBounds.lean`, which is checked by the verifier
  of [the ballot note](SURVIVOR-BALLOT-BOUNDS.md) and pinned in
  [its record](../results/survivor-ballot-bounds/verification.json), not
  by the verifier of this note. There the Lean kernel evaluates 383
  completion counts `NC s k (t-s) (K-k)`, one for each class \((t,K)\)
  with \(1\le t\le8\), \(0\le K\le t\) and \(2^t<3^K\) and each pair
  \((s,k)\) given by the same conditions, against a native count of that
  verifier.
- **Lemma 9.** For the sixteen odd \(h\le31\), \(n\le512\) and 1024
  digits: the digits of \(Y_{n+1}\) alternate on the whole range of each of
  the 2,799,031 runs of \(Y_n\) whose number is not divisible by three.
- **An explicit bound from Proposition 3.** With the rule of Section 4 the
  right side of Proposition 3 is a sum over paths of a Markov chain on
  the states. The verifier bounds it from above: it replaces every factor
  \(\gamma\) by \(46341/65536\), which exceeds \(2^{-1/2}\), and uses
  fixed-point arithmetic rounded upwards. (The right side itself, with the
  true factors, is smaller.) For \(L=1\) and \(k=k_{\min}(t)\) it certifies
  \(|F_{t,k}(h;1)|\le2^{-x}\,\#G_{t,k}\) with

| \(t\) | \(k\) | bits of \(\#G_{t,k}\) | \(x\) for \(h=1\) | \(h=3\) | \(h=5\) |
|---:|---:|---:|---:|---:|---:|
| 50 | 32 | 40 | 2 | 3 | 3 |
| 100 | 64 | 86 | 6 | 6 | 6 |
| 200 | 127 | 180 | 13 | 13 | 13 |
| 400 | 253 | 368 | 27 | 27 | 27 |
| 800 | 505 | 746 | 55 | 55 | 55 |

  So on this range the pairing inequality alone certifies decay at the
  rate of about \(2^{-0.069t}\) for the lowest class, where the splitting
  inequality of the continuation note certified about \(2^{-0.043t}\) for
  \(S_t\); the values certified there by the recursion are near
  \(2^{-t/2}\). These are finite certificates. They are not part of the
  proof of Theorem 1, which is asymptotic and has no rate.

## 7. Limits, stated plainly

- Theorem 1 and Corollary 2 are ineffective. The threshold of Lemma 12
  comes from the p-adic subspace theorem, so no length is known from which
  any stated accuracy holds, and no rate. (The effective note cited at
  the end of Section 5 gives explicit bounds by another input.)
- The proof is qualitative, and its constants are far from practical:
  for \(R=0\) the trial probability \(p_*\) of Section 5 is about
  \(10^{-9}\). Its regime is far beyond computation: at length 300 the
  walk still leaves the bulk in the middle range with probability about
  two thirds. The certified bounds of Section 6 come from Proposition 3
  directly, not from the proof.
- The depth \(L\) is fixed. The collision criterion needs a depth
  proportional to \(t\), and the survivor exponent is not improved.
- Only part 1 of Lemma 7, the two cases of Theorem 5 that are used, and
  Lemma 6 have kernel proofs, in integer forms whose translation into the
  statements with logarithms is not formalised. Part 2 of Lemma 7 has a
  kernel proof only in the form of the effective note, with another
  constant. The pairing inequality, the other counting lemmas,
  the lemmas on digits and the probabilistic argument are written
  mathematics.
- The verifier's first check of a Lean file, which reads its text and
  Lean's output, is a check of one recorded file and is not a defence
  against a hostile Lean file. Its second check, the comparison with a
  challenge file (Section 8), does not depend on the text of the Lean
  file, but it is not a defence against a Lean file that runs code of
  its own while it is compiled. The meaning of the formal statements
  rests on reading the definitions.
- The statements hold verbatim for \(3x-1\): its coefficients are complex
  conjugates, and its survivor words are the same.
- The results concern counts of exponentially many starts. They cannot
  see a bounded number of starts, so they say nothing about cycles or
  divergent trajectories, and no individual trajectory is controlled.

## 8. Reproduction

```
cargo run --release --locked --bin verify-survivor-decay-every-length
lean lean/SurvivorLocalLaw.lean
```

Before the comparison with a challenge file was added, the first
command took between three and seven seconds on ten cores and about
240 MB of memory: about two seconds for the finite checks and the rest
for Lean. The first run with the comparison in its present form took 22
seconds. It writes `results/survivor-decay-every-length/finite-checks.json`,
`axioms.txt` (the output of Lean) and `verification.json`, which pins the
SHA-256 digests of this note, of the verifier, of the Lean file, of the
challenge file `lean/challenge/SurvivorLocalLaw.lean`, of the shared
program `src/lean_kernel.rs` that checks them, of the comparison program
`tools/lean-compare/Compare.lean`, of `axioms.txt` and
of the finite checks, and records the statements and axioms of the seven
root theorems. `--checks-only PATH` writes the finite checks only,
without Lean, and `--quick PATH` does the same on a small grid. The
second command runs Lean on the file alone. There is no Python in this
milestone.

**What the check of the Lean file is.** There are two checks, both
described in Section 6 of [the ballot note](SURVIVOR-BALLOT-BOUNDS.md),
by the same programs, and that section says what they do and what they
do not do. The first reads the text of the Lean file and Lean's output.
In short: the verifier accepts only the version of
`lean/SurvivorLocalLaw.lean` whose SHA-256 digest is written in its
source. Lean lets a file change notation, instances, printing and the
meaning of commands, so no inspection of the text or of the compiler's
output is a defence against an arbitrary hostile file, and seven
referees constructed files that passed the checks other than the digest
which the program then had. For the recorded file the verifier also
requires `lean` to be the version named in `lean-toolchain`; scans the
text for the words, characters and shapes listed in that section;
compiles a temporary copy followed by its own `#check`, `#check` with
`pp.all`, `#print axioms` and `#synth` commands and requires Lean to
print nothing else; requires each statement, and the digest of each
statement printed with `pp.all`, to be the recorded one, and no root
theorem to depend on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`; requires the type that Lean prints for the one
instance name which the scan finds to have an application of `Decidable`
as its result, and the instances that Lean finds after the file for
twelve classes of core Lean to be those of core Lean; and has the Lean
kernel evaluate the 82 completion counts to the verifier's own values. A
changed Lean file is refused until its digest and statements are updated
in the verifier; the option `--lean-constants` prints them for the file
as it is. What the statements mean rests on the definitions `lones`,
`Comp`, `wordsK` and `N` in the Lean file and on its one instance
declaration, which says that `Comp` is decidable; they are short and
are meant to be read.

The second check, added on 2026-12-01, compares the compiled Lean file
with the compiled challenge file
[`lean/challenge/SurvivorLocalLaw.lean`](../lean/challenge/SurvivorLocalLaw.lean),
73 lines with those four definitions, the instance declaration and the
statements of the seven root theorems with `sorry` in place of their
proofs. The program `tools/lean-compare/Compare.lean` reads the two
compiled files as data and builds every term of both again from its
parts. In this run the Lean kernel then checked again 76 of
the 80 declarations of the compiled Lean file (the other four are the
compiler's own copies of recursive definitions, marked partial); each
of the seven roots has the same type in both files, as terms; the 17
other declarations of the challenge that are not marked partial are the
same in both; the 51 declarations of the Lean file that the roots
depend on were all checked by the kernel; the axioms, found by
following the terms, are `propext`, `Classical.choice` and
`Quot.sound`; and the kernel rejected the proof of one root offered as
a proof of another. The statement that is compared is therefore the one
that Lean made from the challenge file alone. The comparison is not a
defence against a Lean file that runs code of its own while it is
compiled. Such a file can put another compiled file in the place of its
own, and the sandbox under which the verifier compiles it on macOS does
not prevent that. A referee obtained a pass for false statements in
this way from the first version of the program. Section 6 of the ballot
note says what was changed in answer and what remains; the changed
program has not been examined by a referee.
