# Two-sided ballot bounds for coefficient survivors

**Status, 2026-12-01: one elementary theorem, kernel checked for all
lengths, with exhaustive finite certification, and corollaries. Not a
Collatz proof.** The bounds of Theorem 1 are proved in Lean 4 for all
\(1\le j<s\), in the integer form given at the end of Section 2,
together with the statements about the rotations of single words that
the proof uses, the cycle lemma in a general form, the same bounds for
the walk read backwards, the bounds for the completions of a survivor
path that follow from them, the zero law for two neighbouring states,
Corollary 4 for every length \(s\ge1\) with the constant 30 in
place of 97, and, from [the uniform note](SURVIVOR-DECAY-UNIFORM.md),
the cut formula for the completions from a state with \(3^k>2^s\)
(Lemma 1 there) and the inequality of the zero law with an absolute
constant (Lemma 2 there)
([`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean):
core Lean only, no `sorry`, no native evaluation, no axioms other than
`propext`, `Classical.choice` and `Quot.sound`). Corollaries 2 and 3 are
written mathematics and are not formalised. The theorem and the
statements about single words are also checked by a native Rust
computation in exact integer arithmetic on a finite range; see
[the verification record](../results/survivor-ballot-bounds/verification.json),
which pins the Lean file and what Lean reports about it, and the
challenge file with which the compiled Lean file is compared as kernel
terms (Section 6).

Review, by independent model referees, not by a human. The first
re-derived the written proofs and recomputed every number with its own
code; it found no error, three gaps of wording or scope and minor
issues, all fixed. The second compared the definitions and statements of
the first version of the Lean file with this note, evaluated the
definitions against its own brute force for every word of length at most
10, and found that the file proves the bounds of Theorem 1 as described
and that no statement is vacuous. The Lean file was then reorganised
around a general cycle lemma and extended to the walk read backwards. A
third referee read that version: the statements of the eleven theorems
that the second referee read are unchanged, word for word; the general
cycle lemma is described correctly and holds on its own random periodic
walks; and the file proves the bounds for the walk read backwards as
described, with the definitions equal to its own brute force. A fourth
referee read the part on completions and found that it proves Lemma 6 of
the decay note in the integer form described here, by the argument of
that note, with its own count of completions for every state of every
class of length at most 19. A fifth read the part on the zero law and
found that it proves Lemma 5 of the effective note in the integer form
described there and here, with its own exact count at every state with
\(a\ge1\) and \(H\ge\eta+2\) of every class of length at most 90. A
sixth read the part on the number of survivors of a length and found
that it proves \(\binom s{k_{\min}}\le s\,\#G_s\le30\binom s{k_{\min}}\)
for every \(s\ge1\) as described, with its own count for every
\(s\le3000\). The part on the cut and the zero law with an absolute
constant was added later on 2026-12-01. A seventh referee compared its
statements and definitions with this note and with the uniform note,
using its own transcription of the definitions on every word of length
at most 12. It found no error in the statements and none that is
vacuous, and four sentences that were false as worded, two of them in
the header comment of the Lean file; they are corrected, in versions
that it has not re-read.

The program that checks Lean's output was examined by seven referees,
the second to the sixth above and two more. Each of them constructed
hostile Lean files: the first ones passed all the checks of the time,
and after the digest of the file was pinned the later ones passed all
its other checks or all its checks of the text. Most of them also found
sentences of this note about the check that were false as worded. It is
described in Section 6 as what it is: a check of one recorded file, not
a defence against a hostile one. The last changes to it, made in answer
to the seventh referee, have not been read by a referee. A second check
was added on 2026-12-01: the compiled Lean file is compared, as kernel
terms, with a challenge file that holds only the definitions and the
statements (Section 6). The method is that of Lean's `comparator`; the
program is this project's own, written for the pinned toolchain. A
referee who was asked to break it did so on the same day: a Lean file
that runs code while it is compiled put a forged compiled file in the
place of its own and passed, for false statements too. The program was
changed to defeat that forgery and is described in Section 6 with what
it still does not do. It is not a defence against a hostile file, and
the changed version has not been examined by a referee. On the same day
the consequence of the zero law that is used, a lower bound \(49/505\)
for the proportion of completions that begin with a zero, was added to
the Lean file (`zero_probability_uniform`); no referee has read that
addition. The positive-integer Collatz conjecture remains unresolved.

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
- **Kernel checked.** The bounds of Theorem 1 for all \(1\le j<s\), the
  two statements about the good rotations of a single word, a general
  form of the cycle lemma, the same bounds for the walk read backwards,
  the resulting bounds for the completions of a survivor path, the zero
  law for two neighbouring states,
  \(\binom s{k_{\min}(s)}\le s\,\#G_s\le30\binom s{k_{\min}(s)}\) for
  every \(s\ge1\), and the cut formula for completions with the
  inequality of the zero law with an absolute constant (integer forms of
  Lemmas 1 and 2 of the uniform note), in Lean 4.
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

### The kernel proof

[`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean)
proves the bounds of Theorem 1 for all \(1\le j<s\) in core Lean 4. Its
statements use natural numbers only. The sentence of Theorem 1 about the
class \(j=s\) is not in the file.

- **Definitions.** A word is a list of Booleans. `Surv w` says that every
  nonempty prefix of `w`, of length \(i\) with \(a\) ones, has
  \(2^i<3^a\). `wordsK s j` is the list of all words of length \(s\) with
  \(j\) ones; the file proves that it has no repetitions, that it
  contains exactly those words, and that its length is `choose s j`, the
  binomial coefficient defined by Pascal's rule. `G s j` is the number of
  its members that satisfy `Surv`, so it is \(\#G_{s,j}\). `rot g w` is the
  rotation of `w` that starts at its letter \(g\), or at the letter
  \(g\bmod s\) if \(g\ge s\); only \(g<s\) is used.
- **The number \(m\).** The file does not use logarithms. For \(j<s\) with
  \(2^s<3^j\) it proves that there is exactly one \(m\ge1\) with
  \[
   3^{m-1}2^s<3^j2^{m-1}\qquad\text{and}\qquad3^j2^m<3^m2^s,
  \]
  that is, with \((3/2)^{m-1}<3^j/2^s<(3/2)^m\) (`ballot_bounds`,
  `m_unique`). It also proves that this \(m\) is the largest \(n\ge1\)
  with \(3^{n-1}2^s<3^j2^{n-1}\) (`m_is_largest`), and that for
  \(1\le n\le j+1\) and \(n\le s+1\) this inequality is
  \(2^{s+1-n}<3^{j+1-n}\), the condition of Theorem 1 (`m_note_form`).
  Taking logarithms to base two, the two displayed inequalities say
  \((m-1)(\beta-1)<\eta<m(\beta-1)\), that is
  \(m=\lfloor\eta/(\beta-1)\rfloor+1\). This last sentence is not
  formalised, and neither is the statement that no integer \(n>j+1\)
  satisfies the condition of Theorem 1.
- **The theorem.** `ballot_bounds`: for \(j<s\) with \(2^s<3^j\) and this
  \(m\),
  \[
   m\cdot\texttt{choose}\ s\ j\le s\cdot\texttt{G}\ s\ j
   \qquad\text{and}\qquad(j+1)\cdot\texttt{G}\ s\ j\le m\cdot\texttt{choose}\ s\ j .
  \]
- **Single words.** For every word `w` of length \(s>0\) with \(j\) ones
  and \(2^s<3^j\): if \(\Gamma\) of the \(s\) rotation positions of `w`
  give a survivor, then \(3^j2^\Gamma\le3^\Gamma2^s\) (`goodRot_lower`),
  and if \(\Gamma_1\) of those rotations end in a one, then
  \(3^{\Gamma_1}2^s\le3^j2^{\Gamma_1}\) (`goodRot1_upper`). Positions are
  counted, as in Lemma B, not distinct rotated words. These are the two
  inequalities of Lemma B. The computation of Section 4 checks them for
  words of length at most 22; the kernel proof covers every length.
- **The cycle lemma in general.** The file proves Lemmas A and B once,
  for a sequence of positive natural numbers \(W_0,\dots,W_N\) with
  \(s>0\) and \(N\ge3s\) in which every step is an up-step or a
  down-step, the pattern of up- and down-steps repeats with period
  \(s\), an up-step multiplies the weight by a fixed \(p/q>1\), a
  down-step decreases it, and \(s\) consecutive steps multiply it by a
  fixed \(Q/P>1\) (`Walk`). If \(\Gamma\) indices of a
  period are good, then \(Q\,q^\Gamma\le p^\Gamma P\)
  (`Walk.good_count_lower`); if \(\Gamma_1\) of them are entered by an
  up-step, then \(p^{\Gamma_1}P\le Q\,q^{\Gamma_1}\)
  (`Walk.good1_count_upper`). For the survivor walk the weight of the
  prefix of length \(i\) with \(k_i\) ones is \(3^{k_i}2^{N-i}\), which
  orders the prefixes as the heights \(S_i=k_i\beta-i\) do; then
  \(p/q=3/2\) and \(Q/P=3^j/2^s\).
- **The walk read backwards.** In the same way the file treats the walk
  in which a one raises the height by one and a zero lowers it by
  \(\beta-1\). This is the survivor walk read from its end with ones and
  zeros exchanged: read from the end, a zero of a survivor word raises
  the height by one and a one lowers it by \(\beta-1\). The weights are
  \(2^i3^{N-b_i}\) for a prefix of length \(i\) with \(b_i\) zeros,
  \(p/q=2\) and \(Q/P=2^{A+B}/3^B\). `RSurv w` says
  that every nonempty prefix of `w`, of length \(i\) with \(b\) zeros, has
  \(3^b<2^i\), and `GR A B` is the number of such words with \(A\) ones
  and \(B\) zeros. For \(3^B<2^{A+B}\) and \(m\) with
  \(2^{m-1}3^B<2^{A+B}<2^m3^B\) the file proves
  \[
   m\cdot\texttt{choose}\ (A+B)\ A\le(A+B)\cdot\texttt{GR}\ A\ B
   \qquad\text{and}\qquad(A+1)\cdot\texttt{GR}\ A\ B\le m\cdot\texttt{choose}\ (A+B)\ A
  \]
  (`rballot_lower`, `rballot_upper'`), and the two statements for single
  words (`goodRotR_lower`, `goodRotR1_upper`). This is the theorem for
  general steps stated before this subsection, and as Theorem 5 of the
  decay note, in the case \(u=1\), \(d=\beta-1\) that the decay note
  uses, with \(m=\lceil A-B(\beta-1)\rceil\). The existence and
  uniqueness of this \(m\), and the case of arbitrary real steps, are not
  formalised.
- **Completions.** `Comp s k c` says that when a path of length \(s\)
  with \(k\) ones is continued by the word `c`, the length \(s'\) and the
  number of ones \(k'\) reached after each letter of `c` satisfy
  \(2^{s'}<3^{k'}\); the survivors are the completions from \((0,0)\)
  (`comp_zero`). `NC s k n a` is the number of such words with \(n\)
  letters, \(a\) of them ones. Write \(n=a+z\). Reading a completion from
  its end with the letters exchanged (`flipRev`) the file proves
  \[
   \texttt{GR}\ z\ a\le\texttt{NC}\ s\ k\ n\ a\quad\text{if }2^{s+n}<3^{k+a},
   \qquad
   \texttt{NC}\ s\ k\ n\ a\le\texttt{GR}\ (z+q)\ a\quad
   \text{if }2^s\le3^k\text{ and }3^{k+a}<2^{s+n+q}
  \]
  (`GR_le_NC`, `NC_le_GR`), and with the bounds for the walk read
  backwards
  \[
   m\cdot\texttt{choose}\ n\ a\le n\cdot\texttt{NC}\ s\ k\ n\ a
   \quad\text{if }n>0,\ 2^{s+n}<3^{k+a},\ m\ge1,\ 2^{m-1}3^a<2^n,
  \]
  \[
   (z+q+1)\cdot\texttt{NC}\ s\ k\ n\ a\le m\cdot\texttt{choose}\ (n+q)\ a
   \quad\text{if }2^s\le3^k,\ 3^{k+a}<2^{s+n+q},\ 2^{n+q}<2^m3^a
  \]
  (`completions_lower`, `completions_upper`). This is Lemma 6 of
  [the decay note](SURVIVOR-DECAY-EVERY-LENGTH.md) in integers: there the
  state \((s,k)\) belongs to a class \((t,K)=(s+n,k+a)\) with end height
  \(\eta>0\), which is \(2^{s+n}<3^{k+a}\); its height is not negative,
  which is \(2^s\le3^k\); \(q=\lceil\eta\rceil\) is the least \(q\) with
  \(3^{k+a}<2^{s+n+q}\); and \(m\) is \(\lceil\theta\rceil\) in the first
  line and \(\lceil\theta\rceil+q\) in the second, with
  \(\theta=z-a(\beta-1)\). The Lean statements hold for every \(m\) and
  \(q\) that satisfy the displayed inequalities; that those ceilings do
  is not formalised. They do when \(a\ge1\). For \(a=0\) the number
  \(\theta\) is an integer, \(m=\lceil\theta\rceil+q\) fails the last
  inequality, and the upper bound of Lemma 6 is false, as its hypothesis
  \(a\ge1\) allows. The file also proves
  \(\binom{x+y}x=\binom{x+y}y\) for its binomial coefficient
  (`choose_symm`).
- **The zero law.** The numbers `NC` satisfy the recursion by the first
  letter (`comp_cons`, `NC_succ_zero`, `NC_succ_succ`). From a state from
  which a zero is allowed, \(2^{s+1}<3^k\), a completion with \(a\) ones
  and \(z+1\) zeros consists of \(i\) ones, a zero and a completion from
  the state reached, for exactly one \(0\le i\le a\) (`leading_ones`);
  and if a one is allowed from a state, \(2^{s+1}<3^{k+1}\), the
  completions from the state reached by \(j\) ones are at most as many as
  the completions from the state itself with \(j\) more letters, all of
  them ones (`NC_ones_le`). With the two bounds
  for completions and two estimates for binomial coefficients
  (`choose_up_pow`, `choose_ratio_pow`) the file proves that from a state
  \((S,k)\) with \(j+b\) ones and \(z\) zeros left, \(n=j+b+z>0\),
  \[
   3^j\cdot\texttt{NC}\ (S+j)\ (k+j)\ (b+z)\ b\ \le\
   3(1+j+q)\,(3(1+q))^q\,2^j\cdot\texttt{NC}\ S\ k\ n\ (j+b)
  \]
  if \(2^{S+n}<3^{k+j+b}<2^{S+n+q}\) and
  \(2^{m-1}3^{j+b}<2^n<2^m3^{j+b}\) for some \(m\ge1\) (`tail_bound`),
  and, summing over \(j\), the theorem `zero_law`: if
  \[
   2^{S+a+1+z}<3^{k+a+1}<2^{S+a+1+z+q},\qquad2\cdot3^{a+1}<2^{a+1+z},
   \qquad(3(1+q))^q\,2^{j_0}\le3^{j_0},
  \]
  then
  \[
   \texttt{NC}\ S\ (k+1)\ (a+1+z)\ a\ \le\ (7j_0+6q+25)\cdot
   \texttt{NC}\ S\ k\ (a+1+z)\ (a+1).
  \]
  The two counts belong to the neighbouring states \((S,k+1)\) and
  \((S,k)\) at the same time, with the same number of letters left. This
  is Lemma 5 of [the effective note](SURVIVOR-DECAY-EFFECTIVE.md) in
  integers; that note says how the hypotheses translate, and the
  translation is not formalised.
- **The number of survivors.** `allWords n` is the list of all words of
  length \(n\): it contains exactly the lists of length \(n\)
  (`mem_allWords`), each once (`nodup_allWords`). `GT s` is the sum of
  `G s j` over \(0\le j\le s\), and it is the number of members of
  `allWords s` that satisfy `Surv` (`GT_eq`); so it is \(\#G_s\). The
  file proves that a class with \(3^j\le2^s\) is empty when \(s\ge1\)
  (`G_eq_zero`), that \(2^s<3^j\) implies \(5s<8j\) (`five_lt_eight`),
  that \(5^i\binom s{K+i}\le3^i\binom sK\) when \(5s<8K\)
  (`choose_decay`), a bound for the class \(K+i\) (`class_bound`), and
  the theorem `survivor_count`: for every \(s\ge1\) there is \(K\) with
  \(2^s<3^K\), with \(2^s\ge3^k\) for all \(k<K\), and with
  \[
   \texttt{choose}\ s\ K\le s\cdot\texttt{GT}\ s
   \qquad\text{and}\qquad s\cdot\texttt{GT}\ s\le30\cdot\texttt{choose}\ s\ K .
  \]
  This is Corollary 4 with 30 in place of 97, and also for \(s=1\). That
  this \(K\) is \(\lceil s\log_32\rceil\) is not formalised.
- **The cut and the zero law with an absolute constant.** These are, in
  integer form, Lemma 1 of [the uniform note](SURVIVOR-DECAY-UNIFORM.md)
  for pairs with \(2^s<3^k\) and the inequality of its Lemma 2. That
  note describes the Lean statements at the ends of its Sections 2 and 3
  and says what is not formalised: the state \((0,0)\), where `cutSum`
  is zero; that \(N(s+1,k)>0\); the translation of the hypotheses into
  heights; and the reading as a probability. For
  a word `c` and an index `i`, `DescAt c i` and `SurvAt c i` say, in
  integers, that the path of `c` is above its state at `i` before `i`
  and after `i`. For \(i\le|c|\) the first holds exactly when the first
  \(i\) letters, read backwards with the letters exchanged, satisfy
  `RSurv` (`desc_take_iff`), and the second exactly when the other
  letters satisfy `Surv` (`surv_drop_iff`). Every word has an index
  \(i\le|c|\) with both (`exists_cut`); there are no \(i<j\le|c|\) with
  `SurvAt c i` and `DescAt c j` (`cut_unique`); a word with both at
  \(i\) and \(2^{s+i}<3^{k+o}\), \(o\) the number of ones among its
  first \(i\) letters, satisfies `Comp s k` (`comp_of_cut`); and a word
  that satisfies `Comp s k`, where \(2^s<3^k\), has such an index
  (`cut_of_comp`). The words of a class are counted by their first \(i\)
  letters and their other letters (`countP_split`), which gives
  \(\texttt{NC}\ s\ k\ n\ a=\texttt{cutSum}\ s\ k\ n\ a\) for
  \(2^s<3^k\) (`NC_eq_cutSum`); `cutSum s k n a` is the sum over
  \(i\le n\) and \(j\le a\) of `cutTerm s k n a i j`, the number of
  words with \(j\) ones of length \(i\) whose reversal with the letters
  exchanged satisfies `RSurv`, if \(2^{s+i}<3^{k+j}\), and zero
  otherwise, times `G (n - i) (a - j)`; that number of words is
  `GR (i - j) j` for \(j\le i\) (`desc_count`). The file proves that
  \(2\cdot3^y<2^x\) implies \(12+19y<12x\) (`twelve_nineteen`), that
  \(2\cdot3^{B+1}<2^{A+1+B}\) implies
  \(49\,\texttt{GR}\,(A+1)\,B\le456\,\texttt{GR}\,A\,(B+1)\)
  (`GR_shift`), and the theorem `zero_law_uniform`: if
  \(2^{S+a+1+z}<3^{k+a+1}\) and \(2\cdot3^{a+1}<2^{a+1+z}\), then
  \[
   49\cdot\texttt{NC}\ S\ (k+1)\ (a+1+z)\ a\ \le\ 456\cdot\texttt{NC}\ S\ k\ (a+1+z)\ (a+1).
  \]
  These are the hypotheses of `zero_law` without the two that name \(q\)
  and \(j_0\). The same as a proportion: `NC_begin_zero` says that the
  words of length \(n+1\) with \(a+1\) ones that satisfy `Comp s k` and
  begin with a zero number \(\texttt{NC}\ (s+1)\ k\ n\ (a+1)\) if
  \(2^{s+1}<3^k\), and zero otherwise; and `zero_probability_uniform`
  says that if \(2^{s+1+a+1+z}<3^{k+a+1}\) and
  \(2\cdot3^{a+1}<2^{a+1+z}\), then among the words of length
  \(a+z+2\) with \(a+1\) ones those that satisfy `Comp s k` and begin
  with a zero number at least one, and 505 times their number is at
  least \(49\cdot\texttt{NC}\ s\ k\ (a+z+2)\ (a+1)\). It follows from
  `zero_law_uniform` at \(S=s+1\), from `NC_succ_succ`, and from
  `completions_lower` with \(m=1\), which gives that the number is
  positive.
- **How it differs from the text.** Heights are replaced by natural
  numbers as above, so that comparing heights is comparing natural
  numbers. The next good index after a good index is found as the last
  minimiser of the weights on an interval, and Lemma B is obtained by
  multiplying the inequalities \(qW_{g'}\le pW_g\) along the good indices
  of one period. The double counting (2.1) is proved by showing that a
  rotation permutes the list of words of a class, and the passage to the
  class with one more one by showing that appending a one is a bijection
  onto the words of that class that have the property and end in a one.
  The identity \((s+1)\binom sj=(j+1)\binom{s+1}{j+1}\) is proved from
  Pascal's rule.
- **What it rests on.** The fifty-seven root theorems depend on no axioms
  other than `propext`, `Classical.choice` and `Quot.sound`. What the
  statements mean rests on the definitions in the file (`lones`,
  `lzeros`, `Surv`, `RSurv`, `ext`, `rot`, `cnt`, `goodRot`, `goodRot1`,
  `goodRotR`, `goodRotR1`, `wordsK`, `choose`, `G`, `GR`, `Comp`, `NC`,
  `flipRev`, `gsum`, `allWords`, `GT`, `Walk`, `Good`, `Good1`, `DescAt`,
  `SurvAt`, `cutTerm`, `cutSum`) and on
  its five instance
  declarations, each of which says that one of these properties is
  decidable; they are short and are meant to be read. As a check of the
  definitions against an independent computation, the verifier has the
  Lean kernel evaluate `G s j` and `choose s j` for all
  \(0\le j\le s\le9\), `GR A B` for all \(A,B\ge0\) with \(A+B\le9\),
  `GT s` for all \(0\le s\le9\), and 383 values `NC s k (t-s) (K-k)`: one for every class \((t,K)\)
  with \(1\le t\le8\), \(0\le K\le t\) and \(2^t<3^K\) and every pair
  \((s,k)\) with \(0\le s\le t\), \(0\le k\le K\), \(K-k\le t-s\), and
  \((s,k)=(0,0)\) or \(3^k>2^s\). It compares them with its own exact
  counts. (These pairs are the states of the class in the sense of the
  decay note that leave room for the remaining ones; \(k\) may exceed
  \(s\).) The kernel also evaluates `cutSum` at the same 383 arguments,
  and the verifier compares the values with its own sum over the cuts,
  computed from its counts of survivors and of words that are positive
  for the walk read backwards. At the 17 arguments with \((s,k)=(0,0)\)
  that sum is zero and differs from `NC`; at the others the two agree.
  The file itself evaluates a few small values in the kernel.
  Section 6 says what the verifier checks about the file and what it
  does not.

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

*Corollary 4 in Lean.* [`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean)
proves, for every \(s\ge1\) and with \(K\) the least integer with
\(2^s<3^K\), which is \(k_{\min}(s)\),
\[
 \binom sK\ \le\ s\cdot\#G_s\ \le\ 30\binom sK
\]
(`survivor_count`). The constant is smaller than 97 because the proof
does not pass through Corollary 3. It bounds the number \(m\) of the
class \(K+i\) directly by \(3i+3\), uses \(5s<8j\) for every class
\(j\) with \(2^s<3^j\), which holds because \(3^5<2^8\), so that
\(s/(j+1)<8/5\) and \(\binom s{K+i}\le(3/5)^i\binom sK\), and sums
\(\tfrac85\sum_{i\ge0}(3i+3)(3/5)^i=30\). It treats the all-ones class
like the others: the Lean inequality `ballot_upper'` behind the upper
bound of Theorem 1 has no hypothesis \(j<s\), and for \(j=s\) it is used
with \(m=s+1\), where it says \((s+1)\cdot1\le(s+1)\cdot1\). That is not
a case of Theorem 1: the largest \(m\) with \(3^{j+1-m}>2^{s+1-m}\), by
which Section 2 defines \(m\), would be \(s\) there, and the upper bound
with that \(m\) is false for the all-ones class. On the lengths \(s\le2000\) the ratio
\(s\,\#G_s/\binom sK\) stays below \(21.03\) (Section 4).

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
- The kernel proof covers the bounds of Theorem 1, the two statements
  about single words, the same for the walk read backwards, the bounds
  for completions, the zero law and Corollary 4 with the constant 30.
  Corollaries 2 and 3, the descriptions of \(m\) and of \(k_{\min}\) by
  logarithms and the version for arbitrary real steps are not formalised.
- The verifier's check of the Lean file is a check of one recorded file.
  It is not a defence against a hostile Lean file, and the meaning of the
  formal statements rests on reading the definitions and the instance
  declarations.
- The constants 97 and 30 of Corollary 4 are not sharp; the observed
  ratio stays below 22 on the range computed.
- The use for the survivor walk sketched at the end of Section 3 is a
  plan, not a result.
- Nothing here concerns individual trajectories, cycles or divergence,
  and nothing separates \(3x+1\) from \(3x-1\).

## 6. Reproduction

```
cargo run --release --locked --bin verify-survivor-ballot-bounds
lean lean/SurvivorBallotBounds.lean
cargo test --release --locked --lib lean_kernel
cargo run --release --locked --bin verify-lean-comparison
```

The first command takes about two minutes: one second for the finite
checks and the rest for Lean, which uses little more than one core. The
runs made before the comparison with the challenge file was added took
between half a minute and two minutes, and before the kernel
evaluations of `cutSum` were added between fifteen and twenty-five
seconds. The first two runs with the comparison in its present form
took two minutes each. It writes
`results/survivor-ballot-bounds/finite-checks.json`, `axioms.txt` (the
output of Lean) and `verification.json`, which pins the SHA-256 digests
of this note, of the verifier, of the Lean file, of the challenge file
`lean/challenge/SurvivorBallotBounds.lean`, of the shared program
`src/lean_kernel.rs` that checks them, of the comparison program
`tools/lean-compare/Compare.lean`, of `axioms.txt` and of the finite
checks, and records the statements and the axioms of the fifty-seven
root theorems and the outcome of the comparison. `--checks-only PATH`
writes the finite checks only, without Lean, and `--quick PATH` does the
same on a smaller range. The second command runs Lean on the file alone
and prints the axioms of the root theorems. The third runs the tests of
the checking program. The fourth is described at the end of this
section. There is no Python in this milestone.

The Lean file is checked in two ways. The first reads the text of the
file and what Lean prints about it. The second, added on 2026-12-01,
compares the compiled file with a separate challenge file as kernel
terms. They are described in turn.

**The first check: the text of the Lean file and Lean's output.** The
verifier accepts only the version of the Lean file whose SHA-256 digest
is written in its source. That is the check which everything else in
this first part depends on. Lean lets a
file change notation, instances, printing and the meaning of commands,
so no inspection of the text or of the compiler's output is a defence
against an arbitrary hostile file, and seven referees showed it in
practice. Each constructed hostile files. The first ones passed all the
checks of the time; after the digest was pinned, the later ones passed
every other check, or every check of the text. They used: a `sorry`
whose warning can be switched off, with forged output; comment markers
hidden in strings; an instance that redefines \(\le\) on the natural
numbers; a printing rule that makes a trivial predicate look like
\(\le\); a namespace left open; four ways of writing a rogue instance
so that its text looked like an instance of `Decidable`; and words
hidden from the program's scan behind a comment or a number, where Lean
still reads them. For the recorded file the verifier also does the
following.

- It requires `lean` to be the version named in `lean-toolchain`.
- It scans the text. The scan replaces comments by spaces and looks for
  words in its own way, which is not Lean's way of reading a file. On
  the text as the scan reads it: there is no string, no quoted name, no
  `#` command, no attribute, not the letters `native`, and none of the
  words `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `opaque`,
  `set_option`, `import`, `open`, `local`, `notation`, `macro`,
  `syntax`, `elab`, `class`, `inductive`, `abbrev`, `_root_` and the
  others listed in `src/lean_kernel.rs`; no `variable` command has `:=`
  or `[`; the header of every `instance` (the text up to its first
  `:=`, or to the first `|` before that which begins a line and is not
  followed by `>`) contains no bracket, brace, `|`, `$` or semicolon and
  none of the words `let`, `have`, `fun`, `match`, `show`, `by` and the
  others listed there, and outside parentheses it reads: a name, groups
  in parentheses, a colon, groups in parentheses each followed by `→`,
  the word `Decidable`, and one last group in parentheses; the word
  `Decidable` occurs only applied to an argument; the code is one
  namespace block; and after it there are only `#print axioms` lines
  for the root theorems.
- It compiles a temporary copy followed by commands of its own and
  requires Lean to print nothing but the answers to them. For each root
  theorem the commands are `#check`, `#check` with `pp.all`, which shows
  every instance and implicit argument and uses no notation, and
  `#print axioms`. For each instance name that the scan found the
  command is `#check` with `pp.all`. For each of twelve classes of core
  Lean that the definitions use for arithmetic, order, lists and the
  reading of a Boolean as a proposition, the command is `#synth` with
  `pp.all`.
- Each statement must be the one recorded in the verifier, the digest of
  each statement printed with `pp.all` the recorded one, and each root
  theorem may depend on no axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- The type that Lean prints for each of those instance names, read after
  its last arrow outside parentheses and brackets, must begin with the
  word `Decidable`: its result is an application of `Decidable`.
- The instance that Lean finds for each of the twelve classes after the
  file must be the one of core Lean, for example `instLTNat` for `<` on
  the natural numbers.
- The Lean kernel evaluates 165 values of `G`, `choose` and `GR`, 10
  values of `GT`, 383 values of `NC` and 383 values of `cutSum`, the
  ones named in Section 2, to the values that the verifier computes
  itself.

The scan of the text proves nothing about what Lean makes of the text,
and every version of it so far has been passed by a hostile file. The
two checks that ask Lean about instances see only an instance that is
in force at the end of the file or whose name the scan found; none of
the checks sees a local instance inside the body of a definition, or any
other way of writing a definition that means something other than it
seems to. So the checks are no substitute for reading the definitions
and the instance declarations of a changed file. A changed Lean file is
refused until its digest, statements and statement digests are updated
in the verifier, which is the moment to read it again; the option
`--lean-constants` prints them for the file as it is, without comparing
anything.

The nineteen hostile files of the referees are kept unchanged in
`tests/lean-hostile`. The tests of `src/lean_kernel.rs` check that the
scan of the text rejects each of them, for the reason listed in the
test, and accepts the two Lean files that this program checks. This is
not a claim that no other hostile file exists.

**The second check: the comparison with a challenge file.** This check
does not read the text of the Lean file and does not read anything that
Lean prints about it. It is not a defence against a hostile Lean file
either; what it is good for and where it fails are both stated below.
The file
[`lean/challenge/SurvivorBallotBounds.lean`](../lean/challenge/SurvivorBallotBounds.lean)
has the one structure, the twenty-seven definitions and the five
instance declarations that the statements of the root theorems use,
copied from the Lean file, and the statement of each of the fifty-seven
root theorems with `sorry` in place of its proof. It proves nothing.
The verifier requires it to be the version whose SHA-256 digest is
written in the verifier's source, compiles the Lean file and the
challenge file separately, and runs the program
[`tools/lean-compare/Compare.lean`](../tools/lean-compare/Compare.lean)
on the two compiled files. The program reads them as data, so that no
notation, macro, attribute, option or instance of either file is in
force in it. It does the following, and the verifier requires every
step to succeed.

- It builds every name, universe level and term of both compiled files
  again from its parts, and uses only the new objects. The reason is
  given below.
- The two files import the same modules with the same options, here
  only `Init` of core Lean; no declaration of the Lean file has the name
  of a declaration of those modules; and no name of the Lean file
  contains a control character.
- Every declaration of the Lean file that is not marked unsafe or
  partial is sent to the Lean kernel, on top of the imported modules, so
  that the kernel checks each of them again in this run. These are 873
  of the 883 declarations of the compiled file. The other ten are the
  copies of recursive definitions that Lean's compiler makes for running
  code, with names ending in `_unsafe_rec`.
- Each root theorem is a theorem in the environment that the kernel
  built, and it has the same universe parameters and the same type as
  the root of that name in the challenge. Types are compared as terms,
  up to the names and the annotations (explicit, implicit and so on) of
  bound variables.
- Every other declaration of the challenge that is not marked unsafe or
  partial is in that environment and is the same there: its kind, its
  universe parameters, its type, its value and the other data of its
  kind. These are 65 declarations: the thirty-three written ones and
  what Lean generates from them. None of them is an axiom or uses
  `sorry`, and no root statement uses a declaration that is marked
  unsafe or partial.
- Every declaration of the Lean file that a root depends on, found by
  following the terms, is in the environment that the kernel built;
  there are 806 of them. The kernel would already have refused a
  declaration that refers to a missing one, so this is a second look and
  not a separate guarantee.
- The axioms that the roots depend on, found in the same way, are among
  `propext`, `Classical.choice` and `Quot.sound`.
- Two tests of the program itself. It replaces the proof of one root by
  the proof of another root with a different statement, and the kernel
  must reject the result. And it builds the forged term described
  below, which the kernel must accept as a proof of `False` as it is and
  must reject after it was built again.

What this is good for. The statement that is compared is the one that
Lean made from the challenge file alone. A rogue instance, a notation,
a macro, a printing rule or an option in the Lean file can make the
comparison fail; it cannot change what the root theorems are compared
with. Tricks of that kind are how referees passed the first check. To
know what is proved, one reads the challenge file: 374 lines, of which
the definitions and instance declarations are the part that needs care.

Where it fails. A referee who was asked to break the comparison broke
the version of that day. A Lean file can run code of its own while it
is compiled: one `#eval` is enough, and the file needs to import
nothing but `Init`. The referee's file used that to compile itself a
second time, to replace the proof of a lemma `bad : False` in the
compiled result by a forged term, and to put the result where Lean had
been asked to write the compiled file. The forged term was a free
variable whose stored data said that it was not one. A compiled file
stores such facts inside its terms, and the Lean kernel believes them;
so the kernel, inside the comparison program, accepted the forged proof
of `False`, and the comparison passed. Against a challenge of the
referee's own with the roots `1 = 2` and `2 = 3` it passed too, with no
axiom reported. The sandbox under which the verifier compiles the Lean
file on macOS (no network, file writes only in the directory of the
compiled file) was no obstacle, because that directory is where the
forged file goes; the profile also lets the file run other programs.

Since then the program builds every term again before the kernel sees
it, which is the first step above, and a free variable or a
metavariable in a declaration is a failure. This defeats the referee's
file. That file is kept as `tests/lean-hostile/forged-compiled-file.lean`
and is compiled and compared in every run of the fourth command, and
the program's own test builds the same forged term. It does not make
the comparison a defence against a file that runs code while it is
compiled. Such a file chooses the compiled file that the comparison
judges. The program reads the objects of that file in order to build
new ones, and a compiled file that is malformed as a file (wrong sizes,
wrong tags, pointers to the wrong place) could still mislead or take
over the program while it is read. Lean's own tool for this purpose,
`comparator`, writes the compiled file out as text in one process and
checks the text in another, and can use a second kernel; according to
its documentation it is part of Lean from version 4.35, which is newer
than the toolchain pinned here, and it is not used. No referee has
examined the program as it is now.

So the two checks lean on each other. The scan of the first check
rejects, in the text of the recorded Lean file as that scan reads it,
every `#` command and the words `import`, `macro`, `syntax`, `elab`,
`run_cmd`, `initialize`, `unsafe`, `implemented_by` and `extern`. The
referee reports that a file which imports only `Init` and has no `#`
command, no `unsafe` and no `implemented_by` could not do input or
output while it is compiled; that is a finding by trial, not a proof.
The scan is not Lean's reading of the file, and referees have hidden
words from earlier versions of it. The comparison also trusts the Lean
kernel of the pinned toolchain and its compiled files of `Init`, and it
says nothing about what the definitions of the challenge mean.

The fourth command above, `verify-lean-comparison`, runs the comparison
for both Lean files of the survivor lane, and it compares each of the
twenty-one hostile files with the challenge of the Lean file that it
imitates. Each of them fails. Twelve fail only because roots and
definitions of the challenge are missing in them: those files were
written against the scan of the text and do not contain the roots, so
their failure says little about the comparison. In five the statement
of a root differs from the challenge (the rogue order instance, the
printing rule, the two files with decoys in the outer namespace, and
the instance with a `let` in its type); in one a definition differs
(`Surv`, in `comment-splits-keyword-definition.lean`); in one a root is
an axiom; in the file with the forged compiled file the forged
declaration has a free variable; and in the last a name contains line
breaks, with which it wrote lines of its own into the output of the
earlier version of the program (they changed numbers in the record, not
the result). The command also checks the text of the two challenge
files: cut at blank lines, every theorem ends in `:= sorry` and the
rest of it stands exactly once in the Lean file, followed by `:=`, and
every other part stands in the Lean file word for word. It takes about
three minutes and writes `results/lean-comparison/verification.json`.
One of the hostile files runs programs while it is compiled, inside the
sandbox; they write only into the temporary folder of that run. This is
a test of these twenty-one files and of the two Lean files, not a claim
that no hostile file can pass the comparison.
