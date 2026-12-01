# A zero law with an absolute constant, and a rate at every length beyond every power of the logarithm

**Status, 2026-12-01: two lemmas, kernel checked in the integer forms
described below, and written theorems with explicit constants that follow
from them and from the effective note. Not a Collatz proof.** Theorems 3 and 4 and
Corollaries 5 and 6 are written mathematics without independent human
review. They rest on Lemma 2 of this note, on
[the effective note](SURVIVOR-DECAY-EFFECTIVE.md) (cited below with an E:
Theorem E1, Lemma E5) and, through it, on the notes it rests on and on
K. Yu's theorem on linear forms in p-adic logarithms, as quoted there.
Lemma 1 is self-contained. Lemma 2 rests on Lemma 1 and on the two
ballot bounds for the survivor walk read backwards (Theorem 5 of
[the decay note](SURVIVOR-DECAY-EVERY-LENGTH.md), cited as Theorem D5).
Lemma 1, for states \((s,k)\) with \(3^k>2^s\), and the inequality
\(49\,N(s+1,k+1)\le456\,N(s+1,k)\) of Lemma 2 are proved in Lean 4 in
integer form (`NC_eq_cutSum` and `zero_law_uniform` in
[`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean),
core Lean only; see the ends of Sections 2 and 3). So is the form in
which Lemma 2 is used: under its hypotheses some completion from
\((s,k)\) begins with a zero, and the completions that begin with a
zero number at least \(49/505\) of all (`zero_probability_uniform`,
added later on 2026-12-01 and not read by a referee). The bound with
real numbers and the translation of the hypotheses into heights are not
formalised. That file is checked by the verifier of the ballot note, not
by the verifier of this note.
The counting steps are also checked on finite ranges by a native Rust
computation in exact integer arithmetic; see
[the verification record](../results/survivor-decay-uniform/verification.json).
An independent model referee (not a human) read the written proofs line
by line, recomputed every constant, and tested Lemmas 1 and 2 with its
own exact code on ranges beyond the verifier's (Lemma 2 at every state of
every class of length at most 215 and in 50 classes of length up to
1000). It found no mathematical error and judged every result proved by
the text given the cited results; its findings were one false sentence
in the limits section, a missing hypothesis in part 2 of Lemma 1 and
points of wording. All are corrected here, in a version that it has not
re-read. The Lean proof was written after that review. A second referee
compared the Lean statements and definitions with this note and with the
ballot note, using its own transcription of the definitions on every
word of length at most 12. It found no error in the statements and none
that is vacuous, and four sentences that were false as worded, two of
them in the header comment of the Lean file and two in this note; they
and its looser points are corrected, in versions that it has not
re-read. The positive-integer Collatz conjecture remains unresolved.

The effective note bounds the Fourier coefficients of the binary
continuation of coefficient survivors at every length, with the rate
\(\exp(-(\log t)^{1/3}/(30\log\log t))\). The exponent \(1/3\) there does
not come from Yu's theorem. It comes from the local law for zeros
(Lemma E5), whose constant \(\rho_0(q)\) grows with the survivor class,
like \(q\log q\). This note proves that law with one constant for all
classes. The proof uses an exact formula for the number of completions
from a state.

- **Kernel checked.** Every word is cut in exactly one way at the minimum
  of its heights, into a word that descends to that minimum and a
  survivor word, and this gives an exact formula for the number of
  completions from a state (Lemma 1; in Lean for states with
  \(3^k>2^s\)). At a state with a one left and height at least
  \(\eta+2\), the completions that begin with a one are at most
  \(456/49\) times those that begin with a zero, in every class (the
  inequality of Lemma 2, in Lean in integers).
- **Written.** So a uniform completion from such a state begins with a
  zero with probability at least \(49/505\), the bound of Theorem E1
  holds with one constant \(\lambda_*\) in place of \(\lambda_R\)
  (Theorem 3), the bound for \(E_t(h;L)\) at every length becomes
  \(\exp(-\log t/(1250(\log\log t+25.5)))\) for \(\log t\ge10^7\)
  (Theorem 4), and the two corollaries of the effective note hold with
  this rate (Corollaries 5 and 6).
- **How.** A completion after a one and a completion after a zero can
  share their part after the minimum. Their parts before the minimum are
  then descending words of the same length, and those of the second kind
  have one zero fewer and one one more. The two ballot bounds compare
  the numbers of such words, and the hypothesis \(H\ge\eta+2\) makes the
  comparison uniform.
- **Checked by computation.** Lemma 1 for all 2,097,151 words of length
  at most 20, and as a formula at all 762,495 states of the 800 classes
  of length at most 64; Lemma 2 at all 18,792,419 states with a one left
  and height at least \(\eta+2\) of the 4,834 classes of length at most
  160, and in 20 larger classes up to length 600; and each step of the
  proof of Lemma 2 for 76,011 pairs.
- **Not claimed.** No power saving, no statement at a depth proportional
  to \(t\), nothing about a single trajectory. The first length at which
  Theorem 4 says anything has \(\log t\) about \(2.8\times10^5\).

## 1. Statements

Notation is that of the effective note and of the decay note:
\(\beta=\log_23\); a class \((t,K)\) with end height
\(\eta=K\beta-t>0\) and \(q=\lceil\eta\rceil\); states \((s,k)\) with
height \(H=k\beta-s\); \(n=t-s\), \(a=K-k\), \(z=n-a\),
\(\theta=H-\eta=n-a\beta\); the number \(N(s,k)\) of completions; the
coefficients \(F_{t,k}(h;L)\), \(S_t(h;L)\), \(E_t(h;L)\); the count
\(M(t,L)\), the prediction \(P(t,L)\), and the constants \(C_1\) and
\(c_1(R)\). Here \(\log\) is the natural logarithm.

**Words.** A word is a finite sequence of zeros and ones; \(|w|\) is its
length and \(o(w)\) its number of ones. A word is a *survivor word* if
every nonempty prefix \(p\) of it has \(3^{o(p)}>2^{|p|}\), and
*descending* if every nonempty suffix \(u\) of it has
\(3^{o(u)}<2^{|u|}\). The empty word is both. Let \(\#G_{m,b}\) be the
number of survivor words of length \(m\) with \(b\) ones, as in the
ballot note, and let \(\mathrm{GR}(A,B)\) be the number of descending
words with \(A\) zeros and \(B\) ones; so
\(\#G_{0,0}=\mathrm{GR}(0,0)=1\), and \(\#G_{m,b}=0\) unless
\(0\le b\le m\). Read backwards, the descending words with \(A\) zeros
and \(B\) ones are the words counted by \(W_{1,\beta-1}(A,B)\) in
Theorem D5, where the letter U is a zero; read backwards with zeros and
ones exchanged, they are the words counted by `GR A B` in the Lean file.

**Lemma 1 (the cut at the minimum).**

1. Every word \(c\) is, in exactly one way, a descending word \(u\)
   followed by a survivor word \(v\).
2. Let \(s,k\ge0\) be integers with \((s,k)=(0,0)\) or \(3^k>2^s\), and
   let \(c=uv\) be as in part 1. Then \(3^{k+o(p)}>2^{s+|p|}\) for every
   nonempty prefix \(p\) of \(c\) if and only if \(u\) is empty or
   \(3^{k+o(u)}>2^{s+|u|}\).
3. For every state \((s,k)\) of a class \((t,K)\),
   \[
    N(s,k)=\sum_{A,B\ge0}\bigl[(s+A+B,\,k+B)\text{ is a state}\bigr]\;
    \mathrm{GR}(A,B)\;\#G_{\,n-A-B,\;a-B}.
   \]

**Lemma 2 (zeros, with an absolute constant).** Let \((s,k)\) be a state
of a class \((t,K)\) with \(a\ge1\) and \(H\ge\eta+2\). Then
\(N(s+1,k)>0\) and
\[
 \frac{N(s+1,k+1)}{N(s+1,k)}<\frac{2\beta}{(\beta-1)^2}=9.2638\ldots
 <\rho_*=\frac{456}{49}.
\]
So the first letter of a uniformly distributed completion from \((s,k)\)
is a zero with probability at least \(c_*=1/(1+\rho_*)=49/505\).

Lemma E5 has the same hypotheses and the constant \(\rho_0(q)\) in place
of \(\rho_*\); \(\rho_0(2)=114\), and \(\rho_0(q)\) grows like
\(q\log q\).

**Theorem 3.** Let
\[
 \lambda_*=1-\bigl(1-2^{-1/2}\bigr)\frac{c_*^2}{2\beta},\qquad
 1-\lambda_*=8.699\ldots\times10^{-4}.
\]
Let \(R\ge0\), and let \(n_0\) and \(t\) be integers with
\(n_0\ge50(R+3)\) and \(t\ge8n_0\). Let \(h\) be an odd integer with
\(|h|\le2^{n_0}\), let \(1\le L\le n_0\), and let \(K=k_{\min}(t)+r_0\)
with \(0\le r_0\le R\). Then
\[
 \frac{|F_{t,K}(h;L)|}{n_{t,K}}\le\frac{c_1(R)}{\sqrt{n_0-1}}
 +21\,t\,e^{-n_0/21}+\lambda_*^{\,J},\qquad
 J=\Bigl\lfloor\frac{\log\bigl((t-1)/(6n_0)\bigr)}
 {\log\bigl(C_1\log(t+2)\bigr)}\Bigr\rfloor .
\]

This is Theorem E1 with \(\lambda_*\) in place of \(\lambda_R\). For
\(R=0\), \(1-\lambda_0=6.98\ldots\times10^{-6}\).

**Theorem 4.** For an integer \(t\ge49\) let
\[
 J_t=\Bigl\lfloor\frac{\log(\sqrt t/7)}{\log\bigl(C_1\log(t+2)\bigr)}\Bigr\rfloor,
\]
and, if \(J_t\ge310\), let \(R_t=\lfloor J_t/310\rfloor-1\). Then for
every integer \(L\) with \(1\le L\le\sqrt t\) and every integer \(h\) with
\(|h|\le2^{\sqrt t}\) that is not divisible by \(2^L\),
\[
 |S_t(h;L)|^2\le E_t(h;L)\le\varepsilon_t,\qquad
 \varepsilon_t=40\,(R_t+1)\,(\beta-1)^{R_t+1}.
\]
As \(t\to\infty\),
\(\log(1/\varepsilon_t)=(1+o(1))\,\log\frac1{\beta-1}\cdot
\frac{\log t}{620\log\log t}\), and \(620/\log\frac1{\beta-1}=1156.26\ldots\)
For \(\log t\ge10^7\),
\[
 \varepsilon_t\le\exp\Bigl(-\frac{\log t}{1250\,(\log\log t+25.5)}\Bigr).
\]

In this note \(\varepsilon_t\) is the number of Theorem 4. The number
\(\varepsilon_t\) of Theorem E2 is defined with a different \(R_t\), the
largest \(R\) with \(10^4(R+1)^3\log^2(6R+9)\le J_t\), and is of the size
\(\exp(-(\log t)^{1/3}/(30\log\log t))\). The bound of Theorem 4 is
smaller than every fixed power of \(1/\log t\), and smaller than
\(\exp(-(\log t)^{c})\) for every fixed \(c<1\), for all sufficiently
large \(t\). It is not a power of \(t\).

**Corollary 5.** Let \(t\) be such that \(R_t\) is defined and
\(\varepsilon_t\le2^{-10}\). Then for every integer \(L\) with
\(1\le L\le\tfrac1{10}\log_2(1/\varepsilon_t)\),
\[
 \Bigl|\frac{M(t,L)}{P(t,L)}-1\Bigr|\le6\,\varepsilon_t^{1/10}.
\]
For \(\log t\ge10^7\) this holds for every
\(1\le L\le\log t/(8700(\log\log t+25.5))\), with relative error at most
\(6\exp\bigl(-\log t/(12500(\log\log t+25.5))\bigr)\).

**Corollary 6 (below the sieve count at every larger depth).** Let
\(M(t,\infty)\), \(\gamma\) and \(\#G_t\) be as in Corollary E4. Let \(t\)
be such that \(R_t\) is defined and \(\varepsilon_t\le2^{-10}\), and put
\(L_t=\lfloor\tfrac1{10}\log_2(1/\varepsilon_t)\rfloor\). Then for every
\(1\le L\le\infty\),
\[
 M(t,L)\le760\cdot2^{-(1-\gamma)\min(L,L_t)}\,\#G_t .
\]
In particular \(M(t,L)\le800\,\varepsilon_t^{1/200}\,\#G_t\) for every
\(L\ge L_t\), which for \(\log t\ge10^7\) is at most
\(800\exp\bigl(-\log t/(250000(\log\log t+25.5))\bigr)\,\#G_t\).

**Sizes.** These are effective statements with constants far outside any
computation. The table gives the least values of \(\log t\). Those of
this note are computed in floating point by the verifier, to three
digits (Section 5); those of the effective note are the ones stated
there.

| Statement | this note | effective note |
|---|---|---|
| \(R_t\) is defined | \(2.20\times10^4\) (\(J_t\ge310\)) | \(3.9\times10^6\) (\(J_t\ge48278\)) |
| \(\varepsilon_t<1\) | \(2.83\times10^5\) (\(R_t\ge11\)) | about \(3\times10^{10}\) |
| \(\varepsilon_t\le2^{-10}\), so that Corollary 5 applies | \(6.26\times10^5\) (\(R_t\ge25\)) | about \(5\times10^{11}\) |
| the bound of Corollary 6 is below \(\#G_t\) for \(L\ge L_t\) | \(6.76\times10^7\) (\(L_t=192\)) | about \(2\times10^{18}\) |

## 2. The cut at the minimum

*Proof of Lemma 1.* Let \(c\) be a word of length \(N\), let \(c_i\) be
its prefix of length \(i\), and put \(h_i=o(c_i)\beta-i\) for
\(0\le i\le N\). For \(i<j\) the letters \(i+1,\dots,j\) of \(c\) form a
word \(w\) with \(h_j-h_i=o(w)\beta-|w|\). This number is not zero,
because \(3^x\ne2^y\) for integers \(x\ge0\), \(y\ge1\); it is positive
if and only if \(3^{o(w)}>2^{|w|}\) and negative if and only if
\(3^{o(w)}<2^{|w|}\). So the numbers \(h_0,\dots,h_N\) are distinct.

*Part 1.* Let \(0\le i\le N\), let \(u=c_i\), and let \(v\) be the rest
of \(c\). The nonempty suffixes of \(u\) are the words formed by the
letters \(j+1,\dots,i\) with \(0\le j<i\), so \(u\) is descending if and
only if \(h_i<h_j\) for all \(j<i\). The nonempty prefixes of \(v\) are
the words formed by the letters \(i+1,\dots,j\) with \(i<j\le N\), so
\(v\) is a survivor word if and only if \(h_i<h_j\) for all \(j>i\). So
\(c=uv\) is a factorisation as in part 1 if and only if \(h_i\) is the
least of \(h_0,\dots,h_N\). There is exactly one such \(i\).

*Part 2.* Let \(i\) be that index and \(H=k\beta-s\), so \(H\ge0\). For
\(1\le j\le N\), \(3^{k+o(c_j)}>2^{s+j}\) if and only if \(H+h_j>0\). If
\(i\ge1\), then \(H+h_j>0\) for all \(1\le j\le N\) if and only if
\(H+h_i>0\), because \(h_i\) is the least; and \(H+h_i>0\) says that
\(3^{k+o(u)}>2^{s+|u|}\). If \(i=0\), then \(u\) is empty, and
\(H+h_j>H\ge0\) for all \(j\ge1\), because \(h_j>h_0=0\).

*Part 3.* A completion from \((s,k)\) is a word \(c\) of length \(n\)
with \(a\) ones such that, for every nonempty prefix \(p\) of \(c\), the
pair \((s+|p|,\,k+o(p))\) is a state. These pairs have first coordinate
at most \(t\) and are not \((0,0)\), so they are states exactly when they
satisfy the inequality of part 2. By parts 1 and 2 the completions
correspond one to one to the pairs \((u,v)\) of a descending word \(u\)
and a survivor word \(v\) with \(|u|+|v|=n\), \(o(u)+o(v)=a\), and
\((s+|u|,k+o(u))\) a state: for nonempty \(u\) this is the inequality of
part 2, and for empty \(u\) it is the pair \((s,k)\), a state. Sorting by
the number \(A\) of zeros and the number \(B\) of ones of \(u\) gives the
formula. \(\square\)

In terms of heights: a one raises the height by \(\beta-1\) and a zero
lowers it by one; a word is descending if all its earlier heights are
above its last one, and a survivor word if all its later heights are
above its first one. The state after \(u\) is the lowest state on the
path, and the path is a survivor path exactly when that state is.

The two counts satisfy
\(\mathrm{GR}(A,B)=[3^B<2^{A+B}]\,(\mathrm{GR}(A-1,B)+\mathrm{GR}(A,B-1))\)
for \(A+B\ge1\), because a word is descending if and only if the word
without its first letter is descending and the whole word has
\(3^{o}<2^{\text{length}}\); and
\(\#G_{m,b}=[3^b>2^m]\,(\#G_{m-1,b-1}+\#G_{m-1,b})\) for \(m\ge1\), by
the last letter. The verifier computes them in this way.

*Lemma 1 in Lean.* [`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean)
proves the lemma in integers, for pairs with \(2^s<3^k\). For a word `c`
and an index `i`, with \(o_l\) the number of ones among the first \(l\)
letters, `DescAt c i` says that \(3^{o_i}<3^{o_l}2^{i-l}\) for all
\(l<i\), and `SurvAt c i` that \(2^{l-i}3^{o_i}<3^{o_l}\) for all
\(i<l\le|c|\); these say that \(h_i<h_l\). For \(i\le|c|\), `DescAt c i`
holds exactly when the first \(i\) letters, read backwards with the
letters exchanged, satisfy `RSurv`, that is, form a descending word
(`desc_take_iff`), and `SurvAt c i` exactly when the other letters
satisfy `Surv` (`surv_drop_iff`). Every word has an index \(i\le|c|\)
with both (`exists_cut`, by the last minimiser of the weights
\(3^{o_l}2^{|c|-l}\)), and there are no \(i<j\le|c|\) with `SurvAt c i`
and `DescAt c j` (`cut_unique`). A word with both at \(i\) and
\(2^{s+i}<3^{k+o_i}\) satisfies `Comp s k` (`comp_of_cut`), and a word
that satisfies `Comp s k`, where \(2^s<3^k\), has such an \(i\)
(`cut_of_comp`). The words with \(a\) ones of length \(i+m\) are counted
by their first \(i\) letters and their other letters (`countP_split`).
With `cutTerm s k n a i j` the number of words with \(j\) ones of length
\(i\) whose reversal with the letters exchanged satisfies `RSurv`, if
\(2^{s+i}<3^{k+j}\), and zero otherwise, times `G (n - i) (a - j)`, and
`cutSum s k n a` the sum of these over \(i\le n\) and \(j\le a\), the
file proves
\[
 \texttt{NC}\ s\ k\ n\ a=\texttt{cutSum}\ s\ k\ n\ a\qquad\text{if }2^s<3^k
\]
(`NC_eq_cutSum`), and that the number of those words is
`GR (i - j) j` for \(j\le i\) (`desc_count`). This is part 3 with
\(i=A+B\) and \(j=B\), for states other than \((0,0)\). For \((0,0)\)
part 3 reads \(N(0,0)=\#G_{n,a}\); there `cutSum 0 0 n a` is zero: its
term for the empty left part asks for \(2^0<3^0\), and its other terms
vanish because a descending word \(u\) has \(3^{o(u)}<2^{|u|}\). So the
Lean statement does not apply at \((0,0)\). Parts 1 and 2 are formalised in the forms
just described, for prefixes and suffixes given by indices; the
description by heights and the formula with the word "state" are not.

## 3. The zero law

Theorem D5, for the walk read backwards, and the two Lean statements for
it give, in the present words: if \(A\ge1\), \(B\ge0\) and
\(D=A-B(\beta-1)>0\), then
\[
 \frac m{A+B}\binom{A+B}A\le\mathrm{GR}(A,B)\le\frac{m'}{A+1}\binom{A+B}A
 \qquad\text{for all integers }1\le m<D+1\text{ and }m'>D.           \tag{3.1}
\]
In integers the conditions are \(2^{m-1}3^B<2^{A+B}\) and
\(2^{A+B}<2^{m'}3^B\), and these are the statements `rballot_lower` and
`rballot_upper'` of the Lean file, which have no hypothesis on \(B\).
Theorem D5 states them for \(B\ge1\) with \(m=m'=\lceil D\rceil\); the
bounds for other \(m\) and \(m'\) are weaker, and for \(B=0\) there is
one descending word.

*Proof of Lemma 2.* As in the proof of Lemma E5: \(\theta=n-a\beta\) is
irrational because \(a\ge1\), so \(\theta>2\) and \(n\ge4\);
\((s+1,k)\) and \((s+1,k+1)\) are states, of heights \(H-1\) and
\(H+\beta-1\), with \(n'=n-1\) letters left, of which \(a\) and \(a-1\)
are ones; and the probability of a zero is \(1/(1+\rho)\) with
\(\rho=N(s+1,k+1)/N(s+1,k)\). Here \(N(s+1,k)>0\), because \(a\) ones
followed by \(z-1\) zeros form a completion from \((s+1,k)\): the
heights rise from \(H-1>0\) and then fall to \(\eta>0\). Put
\(\theta'=\theta-1=H-1-\eta>1\).

*The cuts after a one.* By Lemma 1 a completion from \((s+1,k+1)\) is a
pair \((u,v)\): \(u\) is descending with \(A\) zeros and \(B\) ones, \(v\)
is a survivor word of length \(n'-A-B\) with \(a-1-B\) ones, and
\(\sigma=(s+1+A+B,\,k+1+B)\) is a state. Let \(\mu>0\) be the height of
\(\sigma\). The heights along \(v\) start at \(\mu\), stay above it and
end at \(\eta\), so \(\mu\le\eta\). The heights along \(u\) go from
\(H+\beta-1\) to \(\mu\), so
\[
 A-B(\beta-1)=H+\beta-1-\mu .
\]

*The partner.* Put
\(D_0=(A-1)-(B+1)(\beta-1)=H-1-\mu\ge\theta'>1\). In particular
\(A\ge3\). Let \(u'\) be any descending word with \(A-1\) zeros and
\(B+1\) ones. The word \(u'v\) has \(n'\) letters and \(a\) ones, and the
pair reached from \((s+1,k)\) after \(u'\) is
\((s+1+(A-1)+(B+1),\,k+B+1)=\sigma\), a state. By part 2 of Lemma 1,
\(u'v\) is a completion from \((s+1,k)\), and by part 1 different pairs
\((u',v)\) give different words. Summing over the pairs \((u,v)\) by the
numbers \(A\), \(B\) and the word \(v\),
\[
 N(s+1,k+1)=\sum_{(A,B,v)}\mathrm{GR}(A,B),\qquad
 N(s+1,k)\ge\sum_{(A,B,v)}\mathrm{GR}(A-1,B+1),                       \tag{3.2}
\]
with the same index set in both sums: the triples for which \(v\) is a
survivor word of length \(n'-A-B\) with \(a-1-B\) ones and \(\sigma\) is
a state.

*The ratio.* Fix such a triple, and let \(m_0=\lceil D_0\rceil\ge2\). By
(3.1) for the pair \((A-1,B+1)\) with \(m=m_0\), and for the pair
\((A,B)\) with \(m'=m_0+2\), which exceeds \(A-B(\beta-1)=D_0+\beta\),
\[
 \mathrm{GR}(A-1,B+1)\ge\frac{m_0}{A+B}\binom{A+B}{A-1},\qquad
 \mathrm{GR}(A,B)\le\frac{m_0+2}{A+1}\binom{A+B}A .
\]
Since \(\binom{A+B}A=\frac{B+1}A\binom{A+B}{A-1}\),
\[
 \frac{\mathrm{GR}(A,B)}{\mathrm{GR}(A-1,B+1)}\le
 \frac{m_0+2}{m_0}\cdot\frac{A+B}{A+1}\cdot\frac{B+1}A .               \tag{3.3}
\]
The first factor is at most 2. From \(D_0>1\),
\((B+1)(\beta-1)<A-2\). So \((B+1)/A<1/(\beta-1)\), and
\(A+B<A+(A-2)/(\beta-1)-1<(A+1)\beta/(\beta-1)\). Hence the right side of
(3.3) is less than \(2\beta/(\beta-1)^2\), and by (3.2) so is \(\rho\).

*The rational constant.* \(3^{12}>2^{19}\), so \(\beta>19/12\). In
integers \(D_0>1\) is \(2^{A+B}>2\cdot3^{B+1}\), which gives
\(12(A+B)>12+19(B+1)\), that is \(12A>7B+31\). So \((B+1)/A<12/7\) and
\((A+B)/(A+1)<19/7\), and the right side of (3.3) is less than
\(2\cdot\frac{12}7\cdot\frac{19}7=\frac{456}{49}\). \(\square\)

The bound is not sharp, and this proof cannot give a smaller constant.
The largest ratio \(\rho\) found by the verifier is 3.31, and the largest
ratio \(\mathrm{GR}(A,B)/\mathrm{GR}(A-1,B+1)\) is 3.39 (Section 5); the
referee found 3.346 in a class of length 1000 and 3.402 for
\(A\le700\). The proof loses the factor between the two bounds of (3.1),
which is \((A+B)/(A+1)\), and the factor \((m_0+2)/m_0\); the right side
of (3.3) reaches 9.12 for \(A\le300\), and its supremum is
\(2\beta/(\beta-1)^2\). The referee also observed that for
\(\eta+1<H<\eta+2\) the same proof, with \(m_0\ge1\), gives the constant
\(3\beta/(\beta-1)^2=13.89\ldots\), and that there are states with
\(H<\eta+1\) from which no completion begins with a zero. This is not
used here and is not checked by the verifier.

*Lemma 2 in Lean.* The same file proves the inequality of the lemma in
integers, with the constant \(456/49\), by the argument above. `GR_shift` is the comparison of the two kinds of left
parts: if \(2\cdot3^{B+1}<2^{A+1+B}\), then
\(49\,\texttt{GR}\,(A+1)\,B\le456\,\texttt{GR}\,A\,(B+1)\); it uses
`rballot_lower`, `rballot_upper'`, the identity for the two binomial
coefficients and `twelve_nineteen`, which says that \(2\cdot3^y<2^x\)
implies \(12+19y<12x\). Write \(S=s+1\), and let the state \((S,k)\) have
\(a'+1\) ones and \(z'\) zeros left, so that \(a=a'+1\) and
\(n'=a'+1+z'\). The theorem `zero_law_uniform` says: if
\[
 2^{S+n'}<3^{k+a}\qquad\text{and}\qquad2\cdot3^{a}<2^{n'},
\]
then
\[
 49\cdot\texttt{NC}\ S\ (k+1)\ n'\ a'\ \le\ 456\cdot\texttt{NC}\ S\ k\ n'\ (a'+1).
\]
The two numbers are \(N(s+1,k+1)\) and \(N(s+1,k)\). The hypotheses are
the first and the third of `zero_law`: the first says that the end
height \(\eta\) is positive, the second that \(\theta'>1\), that is
\(H>\eta+2\). The proof applies the cut formula to both sides and
compares the terms with the same right part (`cutTerm_shift`).

The form in which the lemma is used is the theorem
`zero_probability_uniform`, stated for the state \((s,k)\) before the
zero step. Let \(n'=a+1+z\) as above, so that \((s,k)\) is followed by
\(n'+1\) letters, \(a+1\) of them ones. If
\[
 2^{s+1+n'}<3^{k+a+1}\qquad\text{and}\qquad2\cdot3^{a+1}<2^{n'},
\]
then, with \(Z\) the number of words of length \(n'+1\) with \(a+1\)
ones that are completions from \((s,k)\) and begin with a zero,
\[
 Z\ge1\qquad\text{and}\qquad 49\cdot\texttt{NC}\ s\ k\ (n'+1)\ (a+1)\ \le\ 505\cdot Z .
\]
So under the uniform measure on the completions from \((s,k)\) the
next letter is a zero with probability at least \(49/505=c_*\). The
theorem `NC_begin_zero` identifies \(Z\) as \(N(s+1,k)\) when
\(2^{s+1}<3^k\), and as zero otherwise. The proof takes
`zero_law_uniform` at \(S=s+1\), the recursion `NC_succ_succ`, and
`completions_lower` with \(m=1\) for \(N(s+1,k)\ge1\); the two
hypotheses imply \(2^{s+1}<3^k\). Not formalised: the translation of
the hypotheses into heights, and the bound \(2\beta/(\beta-1)^2\) with
real numbers.

## 4. Proofs of the theorems

*Proof of Theorem 3.* This is the proof of Theorem E1 with one change. In
Claim 2 there, Lemma E5 gives the probability \(c_0(R)\) for a zero at a
state of the class with \(a\ge1\) and \(H\ge\eta+2\). Lemma 2 gives
\(c_*\) at the same states, for every class. So both cases of the event
\(\mathcal G_p\) have probability at least \(c_*^2/(2\beta)\), the number
\(X\) dominates a binomial variable with parameters \(J\) and
\(c_*^2/(2\beta)\), and
\(\mathbf E_\mu2^{-X/2}\le\lambda_*^{\,J}\). Lemmas E6 and E7 and the
rest of the proof are unchanged. \(\square\)

*Proof of Theorem 4.* Let \(n_0=\lceil\sqrt t\rceil\), \(R=R_t\) and
\(x=\beta-1\).

*Sizes.* Since \(\log(C_1\log(t+2))>25.4\) and \(J_t\ge310\),
\(\log t>2\cdot25.4\cdot310=15748\), and
\(R+1\le J_t/310\le\log t/15748\). In particular \(n_0\ge50(R+3)\) and
\(t\ge8n_0\), and the number \(J\) of Theorem 3 is at least \(J_t\),
because \((t-1)/(6\lceil\sqrt t\rceil)\ge\sqrt t/7\) for \(t\ge49\).

*The last term.* By the definition of \(R_t\), \(J_t\ge310(R+1)\), so
\[
 \lambda_*^{\,J}\le\exp\bigl(-J_t(1-\lambda_*)\bigr)
 \le\exp\bigl(-310(1-\lambda_*)(R+1)\bigr)\le x^{(R+1)/2},
\]
because \(310(1-\lambda_*)>0.2696>\tfrac12\log(1/x)=0.2681\ldots\)

*The other terms.* \(c_1(R)\le25521\,(R+1)^3\,25^{R+1}\), as in the
effective note, and here \((R+1)^3\le(\log t)^3\) and
\(25^{R+1}\le t^{\log25/15748}<t^{0.00021}\); also
\(\sqrt{n_0-1}\ge t^{1/4}/2\). So the first term of Theorem 3 is at most
\(51042\,(\log t)^3\,t^{0.00021-1/4}\le t^{-1/8}\), and the second is at
most \(1/t\), for \(\log t>15748\). Their sum is at most
\(2t^{-1/8}\le t^{-0.0000171}\le x^{(R+1)/2}\), because
\(\tfrac12\log(1/x)/15748<0.0000171\).

So by Theorem 3, for every odd \(h\) with \(|h|\le2^{\sqrt t}\), every
\(1\le L\le\sqrt t\) and every \(k\) with
\(k_{\min}(t)\le k\le k_{\min}(t)+R\),
\(|F_{t,k}(h;L)|/n_{t,k}\le2x^{(R+1)/2}\). The rest is as in the proof of
Theorem E2:
\[
 E_t(h;L)\le\max_{k\le k_{\min}(t)+R}\Bigl(\frac{|F_{t,k}|}{n_{t,k}}\Bigr)^2
 +\beta\sum_{r>R}(1+3r)x^r+\frac1{\#G_t}
 \le(4+31.5+1)(R+1)x^{R+1}\le\varepsilon_t,
\]
where \(1/\#G_t\le2^{-\lfloor t/3\rfloor}\le x^{R+1}\); the case of an
even \(h\) not divisible by \(2^L\) reduces to an odd one as there; and
\(|S_t|^2\le E_t\).

*Asymptotics.* As \(t\to\infty\), \(J_t\sim\log t/(2\log\log t)\),
\(R_t+1\sim J_t/310\) and
\(\log(1/\varepsilon_t)=(R_t+1)\log(1/x)-\log(40(R_t+1))
\sim(R_t+1)\log(1/x)\).

*The explicit bound.* Let \(\tau=\log t\ge10^7\) and
\(\Lambda=\log\tau+25.5\). Then \(\log(C_1\log(t+2))\le\Lambda\), because
\(\log C_1<25.49\) and \(\log(t+2)\le1.0000001\,\tau\). So
\(J_t\ge(\tau/2-\log7)/\Lambda-1\) and
\[
 m:=R_t+1\ge\frac{J_t}{310}-1\ge\frac{\tau/2-\log7}{310\Lambda}-1-\frac1{310}.
\]
The right side increases with \(\tau\) and is at least 386 at
\(\tau=10^7\). For \(m\ge386\), \(\log(40m)/m<0.025\), so
\[
 \log\frac1{\varepsilon_t}=m\log\frac1x-\log(40m)
 \ge\Bigl(\log\frac1x-0.025\Bigr)m
 \ge\frac{\tau}{1212.9\,\Lambda}-0.52 ,
\]
because \((\log(1/x)-0.025)/620>1/1212.9\) and
\((\log(1/x)-0.025)(1+\frac1{310}+\frac{\log7}{310\cdot25.5})<0.52\).
Finally \((\frac1{1212.9}-\frac1{1250})\,\tau/\Lambda>0.52\), because
\(\tau/\Lambda\) increases and the left side exceeds 0.52 at
\(\tau=10^7\). \(\square\)

*Proof of Corollary 5.* This is the proof of Corollary E3 with the
\(\varepsilon_t\) of this note. That proof uses Theorem E2 only through
the bound \(E_t(h;L)\le\varepsilon_t\) for \(|h|\le2^{\lfloor\sqrt t\rfloor}\)
and \(L\le\sqrt t\), and through two facts about sizes, which here read:

- \(L+r+1\le0.7\log_2(1/\varepsilon_t)\le0.7\log_2(1/x)\,(R_t+1)
  <0.55\,\log t/15748<\log t/28000\), which is below
  \(\tfrac12\lfloor\sqrt t\rfloor\);
- \(2^{(L-\sqrt t)/2}\le2^{-\sqrt t/4}\le\varepsilon_t^{1/10}\), because
  \(L\le\sqrt t/2\) and
  \(\varepsilon_t\ge x^{R_t+1}\ge t^{-\log(1/x)/15748}\).

For \(\log t\ge10^7\): \(R_t\ge385\), so \(\varepsilon_t\le2^{-10}\); and
by Theorem 4,
\(\tfrac1{10}\log_2(1/\varepsilon_t)\ge\log t/(12500\log2\,(\log\log t+25.5))
\ge\log t/(8700(\log\log t+25.5))\) and
\(\varepsilon_t^{1/10}\le\exp(-\log t/(12500(\log\log t+25.5)))\).
\(\square\)

*Proof of Corollary 6.* This is the proof of Corollary E4, which uses
Corollary E3, Lemma E8 and \(t\ge500\). The last sentence follows from
Theorem 4. \(\square\)

## 5. Certified data

`cargo run --release --locked --bin verify-survivor-decay-uniform` checks
the following in exact integer arithmetic, and writes
[`finite-checks.json`](../results/survivor-decay-uniform/finite-checks.json)
and [the record](../results/survivor-decay-uniform/verification.json).

- **Lemma 1 on words.** Each of the 2,097,151 words of length at most 20
  has exactly one index \(i\) such that its first \(i\) letters form a
  descending word and its other letters a survivor word.
- **Lemma 1 as a formula.** At each of the 762,495 states \((s,k)\) with
  \(s<t\) and \(a\le n\) of the 800 classes of length \(t\le64\), the
  number \(N(s,k)\), computed by the recursion over the next letter,
  equals the sum of part 3, with \(\mathrm{GR}\) and \(\#G\) computed by
  the recursions of Section 2.
- **Lemma 2.** At each of the 18,792,419 states with \(a\ge1\) and
  \(H\ge\eta+2\) of the 4,834 classes of length \(t\le160\):
  \(N(s+1,k)>0\) and \(49\,N(s+1,k+1)\le456\,N(s+1,k)\). The largest
  ratio is 3.219269, at the state \((9,7)\) of the class \((160,101)\).
  The same at every such state of 20 larger classes
  \((t,k_{\min}(t)+r_0)\) with \(t\in\{200,300,450,600\}\) and
  \(r_0\in\{0,1,3,10\}\) and one large \(r_0\) for each \(t\) (40, 60,
  100, 150, where \(q\) is 65, 97, 159, 239). The largest ratio there is
  3.309841, in the class \((450,k_{\min}(450))\), and in the four classes
  with large \(r_0\) it is at most 1.6937.
- **The steps of the proof of Lemma 2.** For each of the 76,011 pairs
  \((A,B)\) with \(1\le A\le300\) and \(2^{A+B}>2\cdot3^{B+1}\): the
  integer \(m_0\) with \(2^{m_0-1}3^{B+1}<2^{A+B}<2^{m_0}3^{B+1}\) is at
  least 2; the least \(m'\) with \(2^{A+B}<2^{m'}3^B\) is at most
  \(m_0+2\); \(12A>7B+31\); the lower bound of (3.1) for \((A-1,B+1)\)
  with \(m_0\), and the upper bound for \((A,B)\) with that least
  \(m'\), which implies the one with \(m_0+2\); the inequality
  \(49(m_0+2)(B+1)(A+B)\le456\,m_0A(A+1)\); and
  \(49\,\mathrm{GR}(A,B)\le456\,\mathrm{GR}(A-1,B+1)\). The largest value
  of the right side of (3.3) is 9.120289 and the largest ratio is
  3.386006, both at \((A,B)=(298,505)\).
- **Constants, in floating point.** \(2\beta/(\beta-1)^2=9.26388\),
  \(1-\lambda_*=8.69901\times10^{-4}\), \(310(1-\lambda_*)=0.26967\),
  \(\tfrac12\log(1/(\beta-1))=0.26810\). The inequalities between
  constants in Section 4 that depend on \(R\) are checked for
  \(R\le200\), and those that depend on \(t\) at
  \(\log t\in\{15748,10^5,10^6,10^9,10^{12},10^{20}\}\). The explicit
  bound of Theorem 4 is checked at 5,323 values of \(\log t\) from
  \(10^7\) to \(10^{30}\); on this grid \(\log(1/\varepsilon_t)\) is at
  least 1.0293 times the bound. The sizes in the tables are computed with
  \(\log(t+2)\) replaced by \(\log t\). \(3^{12}>2^{19}\) is checked
  exactly.

The verifier of this note does not run Lean, and it does not check
Theorems 3 and 4 or the corollaries at any length. The Lean file is
checked by the verifier of the ballot note
(`cargo run --release --locked --bin verify-survivor-ballot-bounds`),
which records the statements of `NC_eq_cutSum`, `zero_law_uniform` and
ten more theorems of this part, and has the Lean kernel evaluate
`cutSum` at 383 small arguments against its own count; see
[the ballot note](SURVIVOR-BALLOT-BOUNDS.md) for what that check does
and does not establish.

| \(\log t\) | \(J_t\) | \(R_t\) | \(\log_{10}\varepsilon_t\) |
|---|---|---|---|
| \(10^5\) | 1,351 | 3 | 1.27 |
| \(10^6\) | 12,722 | 40 | \(-6.33\) |
| \(10^7\) | 120,182 | 386 | \(-85.93\) |
| \(10^8\) | 1,138,793 | 3,672 | \(-850.17\) |
| \(10^{10}\) | 103,068,789 | 332,478 | \(-77{,}417.92\) |
| \(10^{12}\) | 9,413,277,760 | 30,365,411 | \(-7{,}071{,}244.34\) |

## 6. Limits, stated plainly

- **No power saving.** For \(\log t\ge10^7\) the bound of Theorem 4 is at
  most \(t^{-1/(1250(\log\log t+25.5))}\). It tends to zero faster than
  every power of \(1/\log t\) and slower than every power of \(1/t\).
  The sieve count \(\#G_t\) is of the order \(2^{\gamma t}t^{-3/2}\), and
  Corollary 6 improves it by the factor \(800\,\varepsilon_t^{1/200}\)
  only, which for \(\log t\ge10^7\) is at most
  \(800\,t^{-1/(250000(\log\log t+25.5))}\).
- **Where the rate now comes from.** The proof gives one trial for each
  scale, and Yu's theorem gives about
  \(\log t/(2(\log\log t+25.5))\) scales between depth \(t/2\) and depth
  \(\sqrt t\). With Lemma 2 each trial succeeds with a probability that
  does not depend on the class, so the rate is the number of scales
  times a constant. A better rate by this argument needs a better bound
  for the runs of \(h3^{-n}\). This note does not improve Lemma E4 or
  Lemma E7.
- **The constants are far beyond computation.** Theorem 4 says nothing
  below \(\log t\) about \(2.8\times10^5\), that is, below lengths with
  about 120,000 decimal digits.
- **The same holds for \(3x-1\).** As in the earlier notes, every
  statement here holds verbatim for the map \(3x-1\), which has starts
  that survive at every depth. So nothing here separates the two maps.
- **Depth.** Corollary 5 covers depths \(L\) up to a constant times
  \(\log t/\log\log t\). Nothing is said at a depth proportional to
  \(t\), and nothing about any individual trajectory, cycle or divergent
  orbit.
- **What is kernel checked.** Lemma 1 for states with \(3^k>2^s\) and
  the inequality of Lemma 2 with the constant \(456/49\), in the integer
  forms of Sections 2 and 3; not that \(N(s+1,k)>0\), and not the bound
  with real numbers. Theorems 3 and 4 and the corollaries are written
  proofs; they use Lemma 2 through its reading as a probability, and the
  results of the effective note.

## 7. Reproduction

```sh
cargo run --release --locked --bin verify-survivor-decay-uniform
cargo run --release --locked --bin verify-survivor-ballot-bounds
```

The first run takes a few seconds; with `--quick FILE` it runs smaller
ranges and writes the checks to `FILE` without touching the record. The
second checks the Lean file and takes about a minute.
