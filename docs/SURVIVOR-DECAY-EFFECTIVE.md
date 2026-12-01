# An effective rate for the survivor coefficients at every length

**Status, 2026-12-01: written theorems with explicit constants, resting on
Yu's theorem on linear forms in p-adic logarithms, with exact finite
support for the new counting steps. Not a Collatz proof.** Theorems 1 and
2 and Corollaries 3 and 4 are written mathematics without independent
human review. They rest on [the decay note](SURVIVOR-DECAY-EVERY-LENGTH.md)
(Proposition 3, Theorem 5 and Lemmas 4, 6, 7, 9, 10 and 11 there, cited
below with a D), on Lemmas 1, 2 and 3 of
[the lineage note](DIGIT-RUN-LINEAGES.md), on Theorem 1 and Corollaries 3
and 4 of [the ballot note](SURVIVOR-BALLOT-BOUNDS.md), on (1.2), (3.2) and (3.5) of
[the survivor-count note](SURVIVOR-COUNT-MOST-LENGTHS.md), on part 4 of
Lemma 9 of [the continuation note](SURVIVOR-BINARY-CONTINUATION.md), on
Robbins' bounds for binomial coefficients and Hoeffding's inequality, and
on one external theorem: K. Yu's bound for linear forms in p-adic
logarithms. The subspace theorem is not used. Yu's theorem is quoted from
a secondary source (Section 2); the original paper was not consulted, and
the numerical value of the constant \(C_1\) depends on that quotation,
while the form of every statement does not. The new counting steps are
checked on finite ranges by a native Rust computation in exact integer
arithmetic; see
[the verification record](../results/survivor-decay-effective/verification.json).
An independent model referee (not a human) checked every step, compared
the quoted form of Yu's theorem with the source of the paper it is quoted
from, verified Lemmas 5 and 6 with its own exact code on classes and
ranges outside the verifier's grid, and simulated the mechanism of
Lemma 7 on actual digits. It found no error and no substantive gap, and
judged Theorems 1 and 2 and Corollary 3 proved by the text given the
cited results and the quoted form of Yu's theorem; its ten minor
findings are fixed in this version, which it has not re-read. Lemma 8 and
Corollary 4 were added after that review and checked by a second
independent model referee with its own exact computation. It found both
proved, one false sentence in the limits section and four minor points;
all are corrected here.
One step is kernel checked: an integer form of Lemma 5 is proved in
Lean 4 (`zero_law` in
[`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean),
core Lean only; see the end of Section 3). That file is checked by the
verifier of the ballot note, not by the verifier of this note. A further
independent model referee compared the Lean statements with this section
and with its own exact count, and found that the file proves Lemma 5 in
the integer form described here; its count confirmed the lemma at every
state with \(a\ge1\) and \(H\ge\eta+2\) of every class of length at
most 90. A later note, [the uniform note](SURVIVOR-DECAY-UNIFORM.md),
proves Lemma 5 with a constant that does not depend on the class and
obtains Theorem 2 and Corollaries 3 and 4 with a better rate; the
statements of this note are unchanged. The positive-integer Collatz
conjecture remains unresolved.

The decay note proved that the Fourier coefficients of the binary
continuation of coefficient survivors tend to zero at every length, for a
fixed frequency and depth and without a rate, because it bounded digit
runs of \(h3^{-n}\) with the p-adic subspace theorem. This note bounds
the runs with Yu's theorem instead. The bound is weaker but effective and
uniform in \(h\), and it gives explicit inequalities.

- **Written, effective.** An explicit bound for the coefficients of the
  main survivor classes at every length \(t\), uniform over odd
  frequencies \(|h|\le2^{n_0}\) and depths \(L\le n_0\) (Theorem 1); an
  explicit bound for \(E_t(h;L)\) and \(S_t(h;L)\), of the size
  \(\exp(-(\log t)^{1/3}/(30\log\log t))\) for large \(t\), uniform over
  \(|h|\le2^{\sqrt t}\) and \(L\le\sqrt t\) (Theorem 2); and hence
  \(M(t,L)/P(t,L)\to1\) at every length with an explicit rate, uniformly
  for depths \(L\) up to a constant times
  \((\log t)^{1/3}/\log\log t\) (Corollary 3). Since the count can only
  fall as the depth grows, this bounds it at every larger depth as well:
  at every large length the number of starts below \(2^t\) with no
  coefficient drop through time \(t+L\), for any \(L\) beyond that small
  depth and also for \(L=\infty\), is smaller than the residue-sieve
  count \(\#G_t\) by a factor that tends to zero (Corollary 4). The
  exponent of the count is not improved.
- **How.** Yu's theorem bounds the top of every run of \(h3^{-n}\) by
  \(C_1\log n\) times the largest of its bottom, \(\log_2h\) and one
  (Lemma 4). So, at depths above \(\log_2h\), a stretch of deep positions
  cannot lower the depth of the scan by more than the factor
  \(C_1\log t\), and for large \(t\) every survivor has at least
  \(\log t/(3\log(C_1\log t))\) trial positions between depth \(t/2\)
  and depth \(\sqrt t\) (Lemma 7). The other changes are a local law whose constant is
  polynomial in the class offset (Lemma 5) and a bound for the walk
  leaving the bulk on a long range, with explicit constants (Lemma 6).
- **Certified, finite.** Lemma 5 at every state of 22 classes, the
  counting inequalities of Lemma 6 on six ranges, and the constants. The
  theorems themselves cannot be tested: their first nontrivial lengths
  are far beyond computation.
- **Limits.** The constants are astronomically weak:
  \(C_1=1.17\times10^{11}\), and the first length at which Theorem 2 says
  anything is about \(\exp(3\times10^{10})\). There is no power saving.
  The depth in Corollary 3 is at most about \((\log t)^{1/3}\); the
  collision criterion needs a depth proportional to \(t\). The statements hold verbatim for
  \(3x-1\). No individual trajectory is controlled.

## 1. Statements

Notation is that of the decay note: \(\beta=\log_23\); \(G_{t,k}\),
\(n_{t,k}=\#G_{t,k}\), \(k_{\min}(t)\); the coefficients
\(F_{t,k}(h;L)\), \(S_t(h;L)\) and \(E_t(h;L)\); the count \(M(t,L)\) and
the prediction \(P(t,L)=\#G_{t+L}/2^L\). Here \(\log\) is the natural
logarithm. Results of the decay note carry a D: Proposition D3, Lemma D6.

**Constants.**

- \(C_1=1.17\times10^{11}\) (Lemma 4).
- For an integer \(q\ge1\) let \(j_0(q)\) be the least integer \(j\ge0\)
  with \((3/2)^j\ge(3(1+q))^q\), and \(\rho_0(q)=7j_0(q)+6q+25\).
- For an integer \(R\ge0\),
  \[
   c_0(R)=\frac1{1+\rho_0(2R+2)},\qquad p_*(R)=\frac{c_0(R)^2}{2\beta},
   \qquad\lambda_R=1-\bigl(1-2^{-1/2}\bigr)p_*(R),
  \]
  \[
   c_1(R)=57\,(R+5.2)\,(2.71R+12.3)\,(2R+7)\,25^{R+1}.
  \]
  For \(R=0\): \(j_0(2)=11\), \(\rho_0(2)=114\), \(c_0=1/115\),
  \(1-\lambda_0=6.98\ldots\times10^{-6}\) and \(c_1(0)<6.4\times10^5\).

**Theorem 1.** Let \(R\ge0\), and let \(n_0\) and \(t\) be integers with
\(n_0\ge50(R+3)\) and \(t\ge8n_0\). Let \(h\) be an odd integer with
\(|h|\le2^{n_0}\), let \(1\le L\le n_0\), and let \(K=k_{\min}(t)+r_0\)
with \(0\le r_0\le R\). Then
\[
 \frac{|F_{t,K}(h;L)|}{n_{t,K}}\le\frac{c_1(R)}{\sqrt{n_0-1}}
 +21\,t\,e^{-n_0/21}+\lambda_R^{\,J},\qquad
 J=\Bigl\lfloor\frac{\log\bigl((t-1)/(6n_0)\bigr)}
 {\log\bigl(C_1\log(t+2)\bigr)}\Bigr\rfloor .
\]

With \(h\), \(L\) and \(R\) fixed and \(n_0=\lceil\sqrt t\rceil\), the
right side tends to zero. So Theorem 1 gives a second proof of Theorem 1
of the decay note, with Yu's theorem in place of the subspace theorem.

**Theorem 2.** For an integer \(t\ge49\) let
\[
 J_t=\Bigl\lfloor\frac{\log(\sqrt t/7)}{\log\bigl(C_1\log(t+2)\bigr)}\Bigr\rfloor,
\]
and, if \(J_t\ge48278\), let \(R_t\) be the largest integer \(R\ge0\) with
\(10^4(R+1)^3\log^2(6R+9)\le J_t\). Then for every integer \(L\) with
\(1\le L\le\sqrt t\) and every integer \(h\) with \(|h|\le2^{\sqrt t}\)
that is not divisible by \(2^L\),
\[
 |S_t(h;L)|^2\le E_t(h;L)\le\varepsilon_t,\qquad
 \varepsilon_t=40\,(R_t+1)\,(\beta-1)^{R_t+1}.
\]
As \(t\to\infty\), \(R_t=(c+o(1))(\log t)^{1/3}/\log\log t\) with
\(c=(9/(2\cdot10^4))^{1/3}=0.0766\ldots\), so
\(\varepsilon_t\le\exp\bigl(-(\log t)^{1/3}/(30\log\log t)\bigr)\) for all
sufficiently large \(t\).

**Corollary 3.** Let \(t\) be such that \(R_t\) is defined and
\(\varepsilon_t\le2^{-10}\). Then for every integer \(L\) with
\(1\le L\le\tfrac1{10}\log_2(1/\varepsilon_t)\),
\[
 \Bigl|\frac{M(t,L)}{P(t,L)}-1\Bigr|\le6\,\varepsilon_t^{1/10}.
\]
So the number of starts below \(2^t\) that survive \(L\) further steps is
asymptotic to the density prediction at every length, uniformly for
\(L\le(\log t)^{1/3}/(210\log\log t)\) and all sufficiently large \(t\),
with relative error at most
\(6\exp\bigl(-(\log t)^{1/3}/(300\log\log t)\bigr)\).

**Corollary 4 (below the sieve count at every larger depth).** Let
\(M(t,\infty)\) be the number of \(0\le N<2^t\) all of whose parity words
are coefficient survivors, and let \(\gamma=H_2(1/\beta)=0.94995\ldots\)
Let \(t\) be such that \(R_t\) is defined and \(\varepsilon_t\le2^{-10}\),
and put \(L_t=\lfloor\tfrac1{10}\log_2(1/\varepsilon_t)\rfloor\). Then for
every \(1\le L\le\infty\),
\[
 M(t,L)\le760\cdot2^{-(1-\gamma)\min(L,L_t)}\,\#G_t .
\]
In particular \(M(t,L)\le800\,\varepsilon_t^{1/200}\,\#G_t\) for every
\(L\ge L_t\), and \(M(t,L)/\#G_t\to0\) as \(t\) and \(L\) tend to
infinity in any way. The residue sieve gives \(M(t,L)\le\#G_t\) for every
\(L\) and nothing more, and \(\#G_t\) is of the order
\(2^{\gamma t}t^{-3/2}\) (Lemma 8).

**Sizes.** These are effective statements with constants far outside any
computation. \(J_t\ge48278\) needs \(\log t\ge3.9\times10^6\). For
\(R=0\), the last term of Theorem 1 is below one half once \(J\) is about
\(10^5\), which needs \(\log t\) about \(8\times10^6\). The bound
\(\varepsilon_t\) of Theorem 2 is below one only when \(R_t\ge11\), which
needs \(\log t\) about \(3\times10^{10}\); Corollary 3 applies from
\(\log t\) about \(5\times10^{11}\); and the bound of Corollary 4 is
below the sieve count, for \(L\ge192\), from \(\log t\) about
\(2\times10^{18}\). Section 7 has a table.

## 2. Runs of \(h3^{-n}\): the effective bound

Let \(h\ge1\) be odd and \(Y_n=h3^{-n}\in\mathbf Z_2\). Runs \([a,b]\) of
binary digits of \(Y_n\) and their numbers are as in the lineage note; a
run has a finite top \(b\).

**Yu's theorem, in the form used.** Let \(\alpha_1,\dots,\alpha_m\) be
nonzero rational numbers, \(b_1,\dots,b_m\) integers with
\(B=\max|b_i|\ge3\), and
\(\Lambda=\alpha_1^{b_1}\cdots\alpha_m^{b_m}-1\ne0\). Then for every
prime \(p\)
\[
 v_p(\Lambda)<(16e)^{2m+2}\,m^{5/2}\,\log(2m)\,\log2\cdot
 \frac p{(\log p)^2}\cdot h_1\cdots h_m\cdot\log B,\qquad
 h_i=\max\Bigl(h(\alpha_i),\frac1{16e^2}\Bigr),
\]
where \(h(x/y)=\log\max(|x|,|y|)\) for coprime integers \(x,y\). This is
the case of the rational field of the consequence of the Main Theorem of
K. Yu, *p-adic logarithmic forms and group varieties III*, Forum Math. 19
(2007), 187–280, stated on its page 190. It is quoted here from A. Gherga
and S. Siksek, *Efficient resolution of Thue–Mahler equations*
(arXiv:2207.14492), Section 5.1, Theorem 5.4 and its proof, where the
field has degree \(D\), the ramification index and residue degree of the
prime are \(e(\mathfrak P|p)\) and \(f(\mathfrak P|p)\), and the bound is
\(\operatorname{ord}_{\mathfrak P}(\Lambda)<c_1c_2\,(f\log p)^{-1}
h_1\cdots h_m\log B\) with
\(c_1=(16eD)^{2m+2}m^{5/2}\log(2mD)\log(2D)\) and
\(c_2=e(\mathfrak P|p)^mp^f/(f\log p)\). The theorem needs no
multiplicative independence and allows \(p=2\).

**Lemma 4 (runs).** Let \(h\ge1\) be odd, \(n\ge3\), and let \([a,b]\) be
a run of \(Y_n\). Then
\[
 b+1<C_1\,\max(a,\log_2h,1)\,\log n,\qquad C_1=1.17\times10^{11}.
\]

*Proof.* By Lemmas 1 and 2 of the lineage note the number \(q_\rho\) of
the run is an integer with \(|q_\rho|\le2^a\), \(3^nq_\rho\ne h\) and
\(v_2(3^nq_\rho-h)=b+1\). Since \(h\) is odd,
\(b+1=v_2(\Lambda)\) for \(\Lambda=3^n(q_\rho/h)-1\ne0\). Apply Yu's
theorem with \(m=2\), \(p=2\), \(\alpha_1=3\), \(b_1=n\),
\(\alpha_2=q_\rho/h\), \(b_2=1\), so \(B=n\). The constant is
\((16e)^6\,2^{5/2}\,\log4\,\log2\cdot2/(\log2)^2=(16e)^6\,2^{9/2}
<1.5316\times10^{11}\). Further \(h_1=\log3\), and
\(h(q_\rho/h)\le\log\max(|q_\rho|,h)\le\log2\cdot\max(a,\log_2h)\), so
\(h_2\le\log2\cdot\max(a,\log_2h,1)\). Finally
\(1.5316\times10^{11}\cdot\log3\cdot\log2<1.17\times10^{11}\).
\(\square\)

Lemma 4 has no exceptional runs and is uniform in \(h\). Theorem 5 of the
lineage note gives \(b-a\le\varepsilon(n\beta+a)+O_{h,\varepsilon}(1)\)
outside a finite set that depends on \(h\) and cannot be computed;
Lemma 4 is weaker for large \(a\) and useful only when \(a\) is small
compared with \(b/\log n\).

## 3. A local law with a polynomial constant

States, heights \(H\), the numbers \(n,a,z,\theta\), \(q=\lceil\eta\rceil\)
and \(N(s,k)\) are as in Section 3 of the decay note, for a class
\((t,K)\) with end height \(\eta=K\beta-t>0\).

**Lemma 5 (zeros).** Let \((s,k)\) be a state with \(a\ge1\) and
\(H\ge\eta+2\). Then the first letter of a uniformly distributed
completion from \((s,k)\) is a zero with probability at least
\(1/(1+\rho_0(q))\).

*Proof.* As in the proof of Lemma D7,
\(z=(n(\beta-1)+H-\eta)/\beta>n/3\), so \(z\ge1\), and \((s+1,k)\) is a
state with \(n'=n-1\ge1\) letters left, \(a\) ones, \(z'=z-1\ge0\) zeros
and \(\theta'=H-1-\eta\ge1\). By Lemma D6,
\(N(s+1,k)\ge\lceil\theta'\rceil\binom{n'}a/n'>0\). The probability of a
zero is \(1/(1+\rho)\) with \(\rho=N(s+1,k+1)/N(s+1,k)\).

*An identity.* A completion from \((s+1,k+1)\) has \(z\ge1\) zeros. If
its first zero comes after \(i\ge0\) ones, the letters after that zero
form a completion from \((s+2+i,k+1+i)\), a state of height
\(H-1+(i+1)(\beta-1)>0\); conversely every completion from that state
arises once. So \(N(s+1,k+1)=\sum_{j=1}^aN(s+1+j,k+j)\). On the other
hand \(N(s+1+j,k+j)\) is the number of completions from \((s+1,k)\) whose
first \(j\) letters are ones, because the heights increase along those
ones.
Hence
\[
 \rho=\sum_{j=1}^a\pi_j,\qquad
 \pi_j=\frac{N(s+1+j,k+j)}{N(s+1,k)}\le1,                          \tag{3.1}
\]
where \(\pi_j\) is the probability that a uniform completion from
\((s+1,k)\) begins with at least \(j\) ones. So \(\rho\) is the expected
number of leading ones.

*The tail.* Let \(1\le j\le a-1\). The state \((s+1+j,k+j)\) has
\(n'-j\) letters left, \(a-j\ge1\) ones, \(z'\) zeros and
\(\theta_j=\theta'+j(\beta-1)\), so by Lemma D6
\[
 \pi_j\le\frac{\lceil\theta_j\rceil+q}{z'+q+1}\binom{n'-j+q}{a-j}\cdot
 \frac{n'}{\lceil\theta'\rceil\binom{n'}a}.
\]
Here \(\lceil\theta_j\rceil\le\lceil\theta'\rceil+j\), so
\((\lceil\theta_j\rceil+q)/\lceil\theta'\rceil\le1+j+q\); and
\(n'/(z'+q+1)<n/z<3\). Next
\(\binom{n'-j+q}{a-j}=\binom{n'-j+q}{z'+q}
=\binom{n'-j}{z'}\prod_{i=1}^q\frac{n'-j+i}{z'+i}
\le\binom{n'-j}{z'}\bigl(\frac{n'+q}{z'+1}\bigr)^q\), with
\((n'+q)/(z'+1)=(n-1+q)/z<3(1+q)\), and
\(\binom{n'-j}{z'}/\binom{n'}{z'}=\prod_{i=0}^{j-1}\frac{a-i}{n'-i}
\le(a/n')^j\). Finally \(a\beta=n+\eta-H\le n-2\), so
\(a/n'<1/\beta<2/3\). Altogether
\[
 \pi_j\le3\,(1+j+q)\,(3(1+q))^q\,(2/3)^j\qquad(1\le j\le a-1).      \tag{3.2}
\]

*The sum.* Put \(j_0=j_0(q)\), so that \((3(1+q))^q(2/3)^{j_0}\le1\).
Bound \(\pi_j\) by one for \(j\le j_0\) and for \(j=a\), and by (3.2)
otherwise. Since \(\sum_{i\ge1}(2/3)^i=2\) and \(\sum_{i\ge1}i(2/3)^i=6\),
\[
 \rho\le j_0+1+3\sum_{i\ge1}(1+q+j_0+i)(2/3)^i=j_0+1+6(1+q+j_0)+18
 =\rho_0(q).\qquad\square
\]

*Lemma 5 in Lean.* [`lean/SurvivorBallotBounds.lean`](../lean/SurvivorBallotBounds.lean)
proves the lemma in integers, by the argument above. Write \(S=s+1\) for
the length after the first letter, and let the state \((S,k)\) have
\(a'+1\) ones and \(z'\) zeros left, so that \(a=a'+1\), \(z=z'+1\) and
\(n'=a'+1+z'\). With `NC S k n a` the number of completions from
\((S,k)\) with \(n\) letters, \(a\) of them ones, the theorem `zero_law`
says: if
\[
 2^{S+n'}<3^{k+a}<2^{S+n'+q},\qquad 2\cdot3^{a}<2^{n'},\qquad
 (3(1+q))^q\,2^{j_0}\le3^{j_0},
\]
then
\[
 \texttt{NC}\ S\ (k+1)\ n'\ a'\ \le\ (7j_0+6q+25)\cdot\texttt{NC}\ S\ k\ n'\ (a'+1).
\]
The two numbers are \(N(s+1,k+1)\) and \(N(s+1,k)\), so this is
\(\rho\le7j_0+6q+25\). The first two inequalities say that the end
height \(\eta\) is positive and less than \(q\); the third says
\(\theta'>1\), that is \(H>\eta+2\), which is \(H\ge\eta+2\) because
\(\theta'\) is irrational for \(a\ge1\); the fourth says
\((3(1+q))^q\le(3/2)^{j_0}\). With \(q=\lceil\eta\rceil\) and
\(j_0=j_0(q)\) the bound is \(\rho_0(q)\). The Lean statement holds for
every \(q\) and \(j_0\) that satisfy the inequalities. It has no
hypothesis saying that \((s,k)\) is a state: for \(S\ge1\) that follows
from the other hypotheses, and for \(S=0\), which corresponds to no
\(s\), the statement holds as well but is not a case of the lemma. It is
the inequality between the two counts, without a division: it does not
say that \(N(s+1,k)>0\), which the written proof takes from Lemma D6
before it forms \(\rho\). The steps are the same: the recursion by the first letter (`NC_succ_zero`,
`NC_succ_succ`); the identity behind (3.1), which sorts the completions
from a state by their number of leading ones (`leading_ones`), and
\(\pi_j\le1\) (`NC_ones_le`); the two bounds of Lemma D6
(`completions_lower`, `completions_upper`); the two estimates for
binomial coefficients (`choose_up_pow`, `choose_ratio_pow`); inequality
(3.2) in the form \(3^jN(s+1+j,k+j)\le3(1+j+q)(3(1+q))^q\,2^jN(s+1,k)\)
(`tail_bound`); and the sum. Two differences: Lean proves (3.2) for
every \(j\le a\), since its form of Lemma D6 does not need a one to be
left, so it does not treat \(j=a\) separately and obtains
\(7j_0+6q+24\), which it weakens to the constant of the lemma; and the
reading of \(\rho\le\rho_0\) as a probability, the description of
\(\rho\) as an expected number of leading ones, and the translation of
the hypotheses into heights are not formalised.

Lemma D7 had the constant \(14(4+q)(1+\eta)(3(1+q))^q\) in place of
\(\rho_0(q)\), which is exponential in \(q\); here
\(\rho_0(q)\le7q\log(3(1+q))/\log(3/2)+6q+32\). The identity (3.1) is
exact and holds whenever \(H>1\), \(a\ge1\) and \(N(s+1,k)>0\).

## 4. The bulk on a long range

**Lemma 6.** Let \(R\ge0\), and let \(n_0\), \(t\) be integers with
\(n_0\ge50(R+3)\) and \(t\ge2n_0\). Let \(\mu\) be the uniform measure on
\(G_{t,K}\), \(K=k_{\min}(t)+r_0\) with \(0\le r_0\le R\), and
\(H_s=k_s\beta-s\). Then
\[
 \mu\bigl(\exists\,s,\ t/2\le s\le t-n_0:\ H_s<\eta+5\ \text{ or }\
 H_s>(t-s)/2-2\bigr)\le\frac{c_1(R)}{\sqrt{n_0-1}}+21\,t\,e^{-n_0/21}.
\]

*Proof.* The words of \(G_{t,K}\) with \(k_s=k\) number
\(\#G_{s,k}N(s,k)\), and \(\#G_{t,K}\ge\binom tK/t\) by Theorem 1 of the
ballot note. As in the decay note \(0<\eta<\beta(R+1)\) and
\(q\le2R+2\). Fix \(s\) in the range and put \(n=t-s\), so
\(n_0\le n\le t/2\le s\).

*Low states.* Let \(0<H<\eta+5\), so \(\theta=H-\eta<5\). From
\(a\beta=n+\eta-H\) and \(k\beta=s+H\):

- \(a>(n-5)/\beta\ge n/2\), because \(n\ge25\);
- \(z=n-a>(n(\beta-1)-\eta)/\beta\ge n/4\), because
  \((\beta-1-\beta/4)n\ge0.188\cdot50(R+3)>\beta(R+1)\);
- \(k>s/\beta\ge t/(2\beta)\) and
  \(s-k>(s(\beta-1)-\eta-5)/\beta\ge s/4\), for the same reason.

By Theorem 1 of the ballot note
\(\#G_{s,k}\le\bigl(\frac{\eta+5}{\beta-1}+1\bigr)\binom sk/k\). By Lemma
D6, \(N(s,k)\le\frac{5+q}{z}\binom{n+q}a\), and
\(\binom{n+q}a=\binom na\prod_{i=1}^q\frac{n+i}{z+i}\le5^q\binom na\)
because \((n+q)/z\le4+4q/n<4.16\). With \(t/(kz)\le8\beta/n\),
\[
 \mu(k_s=k)\le\Bigl(\frac{\eta+5}{\beta-1}+1\Bigr)(5+q)\,5^q\cdot
 \frac{8\beta}n\cdot\frac{\binom sk\binom na}{\binom tK}.
\]
By Robbins' bounds and the concavity of the binary entropy, as in the
proof of Lemma D8,
\[
 \frac{\binom sk\binom na}{\binom tK}\le\frac{\sqrt8}{2\pi}
 \sqrt{\frac{s\,n\,K(t-K)}{t\,k(s-k)\,a\,z}}\le\frac{2.21}{\sqrt n}.  \tag{4.1}
\]
For the last step: \(s/k<\beta\); \(K(t-K)/t<(t+\eta)(\beta-1)/\beta^2
<0.2366\,t\), because \(\eta/t<0.016\); \(1/(s-k)\le8/t\); and
\(n/(az)\le8/n\). So
\[
 \mu(k_s=k)\le28.03\,\Bigl(\frac{\eta+5}{\beta-1}+1\Bigr)(5+q)\,5^q\,
 n^{-3/2}.                                                           \tag{4.2}
\]
At each \(s\) at most \((\eta+5)/\beta+1\) values of \(k\) have
\(0<H<\eta+5\), and \(\sum_{n\ge n_0}n^{-3/2}\le2/\sqrt{n_0-1}\). Since
\((\eta+5)/\beta+1<R+5.2\), \((\eta+5)/(\beta-1)+1<2.71R+12.3\),
\(5+q\le2R+7\) and \(5^q\le25^{R+1}\), the low states have total
probability at most \(c_1(R)/\sqrt{n_0-1}\).

*High states.* The states with \(H>n/2-2\) are those with
\(a<a^*=(n/2+\eta+2)/\beta\). For each of them
\(\mu(k_s=k)\le t\binom sk\binom na/\binom tK\), which is \(t\) times the
probability that a uniformly random word of length \(t\) with \(K\) ones
has exactly \(a\) ones among its last \(n\) letters. So, for a fixed
\(s\), the high states together have probability at most \(t\) times the
probability that this number of ones is below \(a^*\). Its mean is
\(nK/t\ge n/\beta\), which exceeds \(a^*\) by at least
\((n/2-\eta-2)/\beta\ge n/(4\beta)\). By Hoeffding's inequality for
sampling without replacement the probability of such a deviation below
the mean is at most
\(\exp(-2(n/(4\beta))^2/n)=\exp(-n/(8\beta^2))<e^{-n/20.1}\). This is one
bound for each \(s\), and summing over \(n\ge n_0\) gives at most
\(21\,t\,e^{-n_0/21}\). \(\square\)

## 5. Trial positions

The rule, the point \((k_p+1,\,T_*-p-1)\) of a scan position \(p\le t-2\),
with \(T_*=t+L\), and the words bottom, near and deep are as in Section 4
of the decay note. The *depth* of the position \(p\) is \(D(p)=T_*-p-1\).

**Lemma 7.** Let \(h\ge1\) be odd, \(L\ge1\), and let \(n_0\), \(t\) be
integers with \(n_0\ge\max(L,\log_2h,8)\) and \(t\ge8n_0\). Put
\(\Lambda=C_1\log(t+2)\) and
\(J=\lfloor\log((t-1)/(6n_0))/\log\Lambda\rfloor\). Call a scan position
\(p\) *close* if \(\lceil t/2\rceil\le p\le t-n_0-3\) and it is bottom or
near. Then the scan of every survivor of length \(t\) has close positions
\(p_1<p_2<\dots<p_J\), where \(p_1\) is the first close position and
\(p_{i+1}\) is the first close position at or after \(p_i+3\).

*Proof.* Fix a survivor. A position \(p\ge\lceil t/2\rceil\) has column
\(k_p+1>p/\beta\ge4n_0/\beta\), which is at least 3 and larger than
\(\log_3h\), and at most \(t\). So in these columns \(Y_n\) is not an
integer, every position \(p\) with \(\lceil t/2\rceil\le p\le t-2\) is
bottom, near or deep, and Lemmas D10, D11 and 4 apply. Put
\(x_0=D(\lceil t/2\rceil)=L+\lfloor t/2\rfloor-1\) and
\(x_e=D(t-n_0-3)=L+n_0+2\).

*Step 1.* Consider consecutive deep positions, all at least
\(\lceil t/2\rceil\), with first depth \(D_1\) and last depth \(D_2\). By
Lemma D11 they lie in one lineage, whose runs have the same top; so if
\([a,b]\) is the run of the last point, then \(D_1\le b\) and
\(a+2\le D_2\). By Lemma 4,
\[
 D_1+1\le b+1<C_1\max(a,\log_2h,1)\log t\le\Lambda\max(D_2,n_0).      \tag{5.1}
\]

*Step 2.* Let \(p'\ge\lceil t/2\rceil\) be a scan position of depth
\(y'\) with \(y'+1>\Lambda(x_e+1)\). Then there is a close position
\(p''\ge p'\) of depth at least \((y'+1)/\Lambda-1\). Indeed \(y'>x_e\),
so \(p'<t-n_0-3\); if \(p'\) is bottom or near, take \(p''=p'\).
Otherwise let \(p',p'+1,\dots,p'+m\) be the longest sequence of
consecutive deep positions starting at \(p'\); these are scan positions,
because a deep position reveals a single letter. Its last depth is
\(D_2=y'-m\). If \(D_2\le x_e+1\), then
\(\max(D_2,n_0)\le x_e+1\) and (5.1) contradicts the assumption on
\(y'\). So \(D_2\ge x_e+2\), and (5.1) gives \(D_2\ge(y'+1)/\Lambda\).
The scan position \(p''=p'+m+1\) has depth \(D_2-1>x_e\), so it is less
than \(t-n_0-3\); it is not deep; so it is close.

*Step 3.* Let \(y_i=D(p_i)\). Scan positions advance by one or two. So
the first scan position at or after \(\lceil t/2\rceil\) has depth at
least \(x_0-1\), and by Step 2, if \(x_0>\Lambda(x_e+1)\), the position
\(p_1\) exists and \(y_1\ge x_0/\Lambda-1\). Likewise the first scan
position at or after \(p_i+3\) has depth at least \(y_i-4\), and if
\(y_i-3>\Lambda(x_e+1)\) the position \(p_{i+1}\) exists and
\(y_{i+1}\ge(y_i-3)/\Lambda-1\). By induction
\(y_i\ge x_0/\Lambda^i-2\), because \(\Lambda>5\). The two conditions
hold for all \(i<J\) if \(x_0\ge\Lambda^J(x_e+2)\), and this holds:
\(x_0\ge(t-1)/2\), \(x_e+2\le3n_0\), and
\(\Lambda^J\le(t-1)/(6n_0)\). \(\square\)

## 6. Proofs of the theorems

*Proof of Theorem 1.* The coefficient for \(-h\) is the complex
conjugate, so let \(h\ge1\). Fix \(R\), \(n_0\), \(t\), \(L\) and
\(K=k_{\min}(t)+r_0\) as in the statement, and let \(\mu\) be the uniform
measure on \(G_{t,K}\). Then \(q\le2R+2\), and \(\rho_0\) is
nondecreasing, so by Lemma 5 the first letter of a uniform completion
from a state with \(a\ge1\) and \(H\ge\eta+2\) is a zero with probability
at least \(c_0(R)\).

Scan with the rule of the decay note. We follow Section 5 there, with
the middle range replaced by \(\lceil t/2\rceil\le p\le t-n_0-3\) and
close positions as in Lemma 7. For a close position \(p\) let
\(\mathcal G_p\) be the event that \(w_p+w_{p+1}=1\), if \(p\) is bottom,
and that \(w_p=0\) and \(w_{p+1}+w_{p+2}=1\), if \(p\) is near. The state
at \(p\) is *in the bulk* if \(\eta+5\le H_p\le(t-p)/2-2\), and
\(\mathcal S_p\) is the event that \(\mathcal G_p\) holds or the state at
\(p\) is not in the bulk.

*Claim 1.* If \(\mathcal G_p\) holds and the state at \(p\) is in the
bulk, the scan forms a free swappable pair at a bottom point, at
\((p,p+1)\) or \((p+1,p+2)\), and by Lemma D4 it has
\(\gamma\le2^{-1/2}\). The proof is that of Claim 1 of the decay note; it
uses \(p\le t-3\), \(H_p>2\) and part 1 of Lemma D11.

*Claim 2.* Conditional on the symbols revealed before a close position
\(p\), the event \(\mathcal S_p\) has probability at least
\(p_*(R)\). If the state is not in the bulk this is trivial. Otherwise
the states \((p,k)\), \((p+1,k)\), \((p+2,k)\) have heights at least
\(\eta+3\), and \(a\beta=n+\eta-H\ge n/2\), so \(a\ge1\) and
\(a/n\ge1/(2\beta)\). By part 3 of Proposition D3 the coming letters
form a uniform completion. So by Lemma 5 and part 1 of Lemma D7,
\(w_p=0\) has probability at least \(c_0(R)\); given \(w_p=0\),
\(w_{p+1}=0\) has probability at least \(c_0(R)\) and \(w_{p+1}=1\) at
least \(1/(2\beta)\); and given \(w_p=w_{p+1}=0\), \(w_{p+2}=1\) has
probability at least \(1/(2\beta)\). Both cases of \(\mathcal G_p\) have
probability at least \(c_0(R)^2/(2\beta)\).

*Trials.* The hypotheses of Lemma 7 hold, so every word of \(G_{t,K}\)
has the close positions \(p_1<\dots<p_J\). They are stopping times for
the scan, \(p_{i+1}\ge p_i+3\), and \(\mathcal S_{p_i}\) depends on
symbols revealed before the scan reaches \(p_{i+1}\). By Claim 2 and
induction the number \(X\) of indices \(i\le J\) for which
\(\mathcal S_{p_i}\) holds dominates a binomial variable with parameters
\(J\) and \(p_*(R)\), so
\(\mathbf E_\mu2^{-X/2}\le\lambda_R^{\,J}\).

*Conclusion.* Let \(\mathcal B\) be the event that the state is in the
bulk at every position \(p\) with
\(\lceil t/2\rceil\le p\le t-n_0-3\). On \(\mathcal B\), by Claim 1, the
profile has at least \(X\) distinct free swappable pairs with
\(\gamma\le2^{-1/2}\). By Proposition D3 and Lemma 6,
\[
 \frac{|F_{t,K}(h;L)|}{n_{t,K}}\le\mu(\mathcal B^c)+\mathbf E_\mu2^{-X/2}
 \le\frac{c_1(R)}{\sqrt{n_0-1}}+21\,t\,e^{-n_0/21}+\lambda_R^{\,J}.
 \qquad\square
\]

*Proof of Theorem 2.* Let \(n_0=\lceil\sqrt t\rceil\) and \(R=R_t\).

*Sizes.* Since \(\log(C_1\log(t+2))>25.4\) and \(J_t\ge48278\), we have
\(\log t>2.4\times10^6\). Since \(10^4\log^29>48277\),
\((R+1)^3\le J_t/48277\le\log t/(2.4\times10^6)\), so
\(R+1\le(\log t)^{1/3}/133\). In particular \(n_0\ge50(R+3)\) and
\(t\ge8n_0\), and for \(t\ge49\) the number \(J\) of Theorem 1 is at
least \(J_t\), because \((t-1)/(6\lceil\sqrt t\rceil)\ge\sqrt t/7\).

*The last term.* From \(j_0(q)\le1+q\log(3(1+q))/\log(3/2)\) and
\(\log(6R+9)\ge\log9\),
\[
 1+\rho_0(2R+2)\le\Bigl(\frac{14}{\log(3/2)}+\frac{45}{\log9}\Bigr)
 (R+1)\log(6R+9)<55.01\,(R+1)\log(6R+9).
\]
So \(1-\lambda_R=(1-2^{-1/2})/(2\beta)\cdot c_0(R)^2
\ge\bigl(32751\,(R+1)^2\log^2(6R+9)\bigr)^{-1}\), and by the definition
of \(R_t\)
\[
 \lambda_R^{\,J_t}\le\exp\bigl(-J_t(1-\lambda_R)\bigr)
 \le\exp\bigl(-10^4(R+1)/32751\bigr)\le(\beta-1)^{(R+1)/2},
\]
because \(10^4/32751>0.305>\tfrac12\log(1/(\beta-1))=0.268\ldots\)

*The other terms.* \(c_1(R)\le57\cdot5.2\cdot12.3\cdot7\,(R+1)^3\,25^{R+1}
<25521\,\log t\cdot25^{(\log t)^{1/3}}\) and
\(\sqrt{n_0-1}\ge t^{1/4}/2\), so the first term of Theorem 1 is at most
\(t^{-1/8}\), and the second is at most \(1/t\), for
\(\log t>2.4\times10^6\). Their sum is below
\((\beta-1)^{(R+1)/2}\ge\exp(-0.27(\log t)^{1/3})\).

So by Theorem 1, for every odd \(h\) with \(|h|\le2^{\sqrt t}\), every
\(1\le L\le\sqrt t\) and every \(k\) with
\(k_{\min}(t)\le k\le k_{\min}(t)+R\),
\(|F_{t,k}(h;L)|/n_{t,k}\le2(\beta-1)^{(R+1)/2}\). As in the decay note,
\[
 E_t(h;L)\le\max_{k\le k_{\min}(t)+R}\Bigl(\frac{|F_{t,k}|}{n_{t,k}}\Bigr)^2
 +\beta\sum_{r>R}(1+3r)(\beta-1)^r+\frac1{\#G_t},
\]
and \(\beta\sum_{r>R}(1+3r)x^r=\beta x^{R+1}\bigl(\frac{3R+4}{1-x}
+\frac{3x}{(1-x)^2}\bigr)<31.5\,(R+1)\,x^{R+1}\) for \(x=\beta-1\). Also
\(1/\#G_t\le2^{-\lfloor t/3\rfloor}\le x^{R+1}\), because \(\#G_3=2\) and
the survivor counts are supermultiplicative (part 4 of Lemma 9 of the
continuation note). So \(E_t(h;L)\le(4+31.5+1)(R+1)x^{R+1}
\le\varepsilon_t\). If \(h=2^ah'\) with \(h'\) odd and \(a<L\), then
\(E_t(h;L)=E_t(h';L-a)\) by (1.2) of the survivor-count note, with
\(|h'|\le2^{\sqrt t}\) and \(1\le L-a\le\sqrt t\). Finally
\(|S_t|^2\le E_t\).

*Asymptotics.* As \(t\to\infty\),
\(J_t\sim\log t/(2\log\log t)\) and
\(\log(6R_t+9)\sim\tfrac13\log\log t\), so
\((R_t+1)^3\sim9\log t/(2\cdot10^4(\log\log t)^3)\). Since
\(\tfrac12\cdot0.0766>1/30\) and
\(40(R+1)x^{R+1}\le e^{-(R+1)/2}\) for large \(R\), the last claim
follows. \(\square\)

*Proof of Corollary 3.* Let \(\rho'=\lfloor\tfrac15\log_2(1/\varepsilon_t)
\rfloor\ge2\), \(r=3\rho'-1\) and \(\delta=2^{-(L+r+1)}\), and let
\(\hat K(h)=(\sin\pi h\delta/(\pi h\delta))^2\) be the kernel of the
survivor-count note. Inequality (3.5) there says, for \(t\ge r+1\),
\[
 \Bigl|\frac{M(t,L)}{P(t,L)}-1\Bigr|\le\frac{2^{L+1}}{\#G_L\,\#G_{r+1}}
 +\Bigl(\frac{2^L}{\#G_L}D_t\Bigr)^{1/2},\qquad
 D_t=\sum_{h:\ 2^L\nmid h}\hat K(h)^2E_t(h;L),
\]
and \(\sum_h\hat K(h)^2=2/(3\delta)\). Here
\(L+r+1\le0.7\log_2(1/\varepsilon_t)\le0.7\log_2(1/(\beta-1))\,(R_t+1)
<(\log t)^{1/3}\), which is far below \(\tfrac12\lfloor\sqrt t\rfloor\).
Let \(X=2^{\lfloor\sqrt t\rfloor}\). For \(|h|\le X\), Theorem 2 gives
\(E_t(h;L)\le\varepsilon_t\). For \(|h|>X\) use \(E_t\le1\) and
\(\hat K(h)^2\le(\pi h\delta)^{-4}\):
\(\sum_{|h|>X}\hat K(h)^2\le2/(3\pi^4\delta^4X^3)\le2/(3\pi^4X)
<2^{-\sqrt t}\), because \(\delta^{-4}=2^{4(L+r+1)}\le X^2\). So
\(D_t\le\varepsilon_t2^{L+r+2}/3+2^{-\sqrt t}\). Now \(\#G_L\ge1\) and
\(\#G_{r+1}=\#G_{3\rho'}\ge2^{\rho'}\), and
\(\varepsilon_t^{-1/5}/2<2^{\rho'}\le\varepsilon_t^{-1/5}\). Hence
\[
 \Bigl|\frac{M(t,L)}{P(t,L)}-1\Bigr|\le2^{L+2}\varepsilon_t^{1/5}
 +\frac{2^{L+1}}{\sqrt6}\,\varepsilon_t^{1/2-3/10}+2^{(L-\sqrt t)/2}
 \le5\cdot2^L\varepsilon_t^{1/5}+2^{(L-\sqrt t)/2}\le6\,\varepsilon_t^{1/10},
\]
because \(2^L\le\varepsilon_t^{-1/10}\), and because
\(2^{(L-\sqrt t)/2}\le2^{-\sqrt t/4}\le\varepsilon_t^{1/10}\): here
\(L<(\log t)^{1/3}\) and
\(\varepsilon_t\ge(\beta-1)^{R_t+1}\ge\exp(-(\log t)^{1/3})\). The last sentence of the
corollary follows from the last sentence of Theorem 2, since
\(\tfrac1{10}\log_2(1/\varepsilon_t)\ge(\log t)^{1/3}/(210\log\log t)\)
when \(\varepsilon_t\le\exp(-(\log t)^{1/3}/(30\log\log t))\).
\(\square\)

**Lemma 8 (the prediction against the sieve count).** For \(s\ge500\),
\[
 0.4266\,\frac{2^{\gamma s}}{s^{3/2}}\le\#G_s\le80.3\,\frac{2^{\gamma s}}{s^{3/2}},
\]
and hence, for \(t\ge500\) and \(L\ge0\),
\(P(t,L)=\#G_{t+L}/2^L\le190\cdot2^{-(1-\gamma)L}\,\#G_t\).

*Proof.* Let \(k=k_{\min}(s)\) and \(x=k/s\), so
\(1/\beta<x\le1/\beta+1/s\). By Corollary 4 of the ballot note,
\(\binom sk/s\le\#G_s<97\binom sk/s\). By Robbins' bounds,
\(2^{sH_2(x)}/\sqrt{8sx(1-x)}\le\binom sk\le2^{sH_2(x)}/\sqrt{2\pi sx(1-x)}\).
The entropy is concave with \(H_2(1/\beta)=\gamma\) and
\(H_2'(1/\beta)=\log_2(\beta-1)=-0.7735\ldots\), so \(sH_2(x)\le\gamma s\).
For \(s\ge500\) the point \(x\) lies in \([1/\beta,1/\beta+0.002]\), where
\(0.2323\le x(1-x)\le0.23286\) and
\(|H_2''|=1/(x(1-x)\log2)\le6.22\); so by Taylor's formula
\(sH_2(x)\ge\gamma s-0.7736\,s(x-1/\beta)-3.11\,s(x-1/\beta)^2
\ge\gamma s-0.78\), because \(0<s(x-1/\beta)\le1\) and
\(s(x-1/\beta)^2\le1/s\le1/500\). Hence
\(0.4266\cdot2^{\gamma s}/\sqrt s\le\binom sk\le0.8278\cdot2^{\gamma s}/\sqrt s\),
because \(2^{-0.78}/\sqrt{8\cdot0.23286}>0.4266\) and
\(1/\sqrt{2\pi\cdot0.2323}<0.8278\). This gives the two bounds for
\(\#G_s\), with \(97\cdot0.8278<80.3\). Their quotient gives
\(\#G_{t+L}/\#G_t\le(80.3/0.4266)\,(t/(t+L))^{3/2}\,2^{\gamma L}
<190\cdot2^{\gamma L}\). \(\square\)

*Proof of Corollary 4.* A start whose parity word of length \(t+L\) is a
survivor has a survivor word of every smaller length, so \(M(t,L)\) is
nonincreasing in \(L\), and \(M(t,\infty)\le M(t,L)\) for every finite
\(L\). Here \(L_t\ge1\), and \(t\ge500\) because \(R_t\) is defined. For
\(1\le L\le L_t\), Corollary 3 and \(\varepsilon_t^{1/10}\le\tfrac12\)
give \(M(t,L)\le4\,P(t,L)\), and Lemma 8 gives
\(P(t,L)\le190\cdot2^{-(1-\gamma)L}\,\#G_t\). For \(L>L_t\) use
\(M(t,L)\le M(t,L_t)\). This is the displayed bound. For \(L\ge L_t\),
\(L_t>\tfrac1{10}\log_2(1/\varepsilon_t)-1\) gives
\(2^{-(1-\gamma)L_t}<2^{1-\gamma}\varepsilon_t^{(1-\gamma)/10}
\le1.04\,\varepsilon_t^{1/200}\), because \((1-\gamma)/10>1/200\) and
\(\varepsilon_t<1\); and \(760\cdot1.04<800\). Finally
\(\varepsilon_t\to0\) and \(L_t\to\infty\) as \(t\to\infty\), so the bound
tends to zero when \(t\) and \(L\) both tend to infinity. \(\square\)

The corollary uses the first \(t+L_t\) steps only. For \(L\) beyond
\(L_t\) it is far from the density prediction \(\#G_{t+L}/2^L\), which by
Lemma 8 lies between \(0.005\,(t/(t+L))^{3/2}\,2^{-(1-\gamma)L}\,\#G_t\)
and \(190\cdot2^{-(1-\gamma)L}\,\#G_t\) for every \(L\).

## 7. Certified data

Every number in this section is in
[the finite checks](../results/survivor-decay-effective/finite-checks.json).
The arithmetic is exact, in integers, except in the four places marked
as floating point.

- **Constants.** The values of \(j_0(q)\) and \(\rho_0(q)\) for
  \(q\le24\), for instance \((5,66)\), \((11,114)\), \((19,176)\),
  \((46,383)\), \((87,694)\) and \((256,1961)\) for
  \(q=1,2,3,6,10,24\); and \(\rho_0\) is nondecreasing for \(q\le402\).
  In floating point: the numerical inequalities between constants that
  the proofs of Lemma 4, Lemma 6, Theorem 2 and Corollary 3 use, those
  that depend on \(R\) for \(R\le200\) and those that depend on \(t\) at
  \(\log t=2.4\times10^6\) and four larger values; the largest value of
  \((1+\rho_0(2R+2))/((R+1)\log(6R+9))\) there is 52.34.
- **Lemma 5.** For the 22 classes with \(t\in\{60,120,200\}\),
  \(r_0\in\{0,1,2,3,6,10\}\) and \(t=300\), \(r_0\le3\), at every state
  with \(H\ge\eta+2\) (218,336 states): \(z>n/3\), \(a/n'<2/3\), the
  identity (3.1), inequality (3.2) for every \(1\le j\le a-1\)
  (10,694,560 inequalities) and \(\rho\le\rho_0(q)\). The largest value
  of \(\rho\) in a class, rounded up to three decimals, is far below the
  bound:

| \(t\) | \(r_0\) | \(q\) | \(\rho_0(q)\) | largest \(\rho\) |
|---:|---:|---:|---:|---:|
| 60 | 0 | 1 | 66 | 2.863 |
| 60 | 10 | 17 | 1303 | 1.546 |
| 120 | 0 | 1 | 66 | 2.856 |
| 120 | 10 | 17 | 1303 | 1.629 |
| 200 | 0 | 2 | 114 | 2.565 |
| 200 | 10 | 18 | 1393 | 1.665 |
| 300 | 0 | 2 | 114 | 2.666 |
| 300 | 3 | 6 | 383 | 1.940 |

  So on these classes a zero has probability at least \(1/3.863>0.258\)
  at every such state, where the lemma proves \(1/67\) to \(1/1394\).
- **Lemma 6.** On six ranges that satisfy the hypotheses of the lemma,
  with \(r_0=R\): \(\#G_{t,K}\ge\binom tK/t\); at every low state the size
  conditions, both inequalities of (4.1), the first with \(1013/5000\) in
  place of the larger number \(2/\pi^2\), and inequality (4.2) with the
  constants
  \(2.71R+12.3\), \(2R+7\) and \(25^{R+1}\) of the lemma; at every \(s\)
  the high states have probability at most \(t\,2^{-\lceil n/13\rceil}\),
  which is below \(t\,e^{-n/20.1}\); and the exact probability of leaving
  the bulk. The largest value of \(\sqrt n\) times the ratio in (4.1) is
  below 1.17 on every range, against 2.21. Sums and probabilities are
  rounded down.

| \(t\) | \(R\) | \(n_0\) | low states | largest \(n^{3/2}\mu(k_s=k)\) | bound in (4.2) | sum over low states | leaves the bulk |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1200 | 0 | 150 | 1,821 | 310.7 | \(6.0\times10^4\) | 21.11 | 0.491 |
| 1200 | 0 | 300 | 1,215 | 310.7 | \(6.0\times10^4\) | 11.06 | 0.313 |
| 1600 | 1 | 200 | 2,805 | 411.9 | \(2.4\times10^6\) | 27.56 | 0.490 |
| 2400 | 0 | 150 | 4,124 | 317.2 | \(6.0\times10^4\) | 22.69 | 0.485 |
| 2400 | 0 | 600 | 2,358 | 317.2 | \(6.0\times10^4\) | 7.56 | 0.202 |
| 2400 | 2 | 250 | 5,634 | 648.8 | \(8.5\times10^7\) | 49.68 | 0.549 |

  The column with \(n^{3/2}\mu\) is the square root of the recorded
  integer part of \(n^3\mu^2\). The sum over the low states is the union
  bound that the proof uses, before the constants are applied; it exceeds
  one on all six ranges, so the lemma says nothing there. The exact
  probability of leaving the bulk is below one and falls like a constant
  over \(\sqrt{n_0}\): for \(R=0\) its product with \(\sqrt{n_0}\) is 6.02
  and 5.43 for \(t=1200\) and \(n_0=150\), 300, and 5.95 and 4.95 for
  \(t=2400\) and \(n_0=150\), 600. The high states have total
  probability at most \(2^{-38}\) on every range.
- **Lemma 8.** From the exact survivor counts \(\#G_s\) for
  \(s\le2000\), which are not recorded one by one: in bit lengths,
  \(\operatorname{bits}(\#G_{t+L})\le\operatorname{bits}(\#G_t)
  +6+\lfloor0.9499L\rfloor\) for all \(500\le t\le t+L\le2000\)
  (1,127,251 pairs, with at least 4 bits to spare). Since \(2^7<190\) and
  \(0.9499<\gamma\), this implies \(\#G_{t+L}\le190\cdot2^{\gamma L}\#G_t\)
  on that range. In floating point, \(\#G_s\,s^{3/2}/2^{\gamma s}\) lies
  between 9.66 and 10.97 for \(500\le s\le2000\), where the lemma proves
  0.4266 to 80.3; on this range the constant 190 could be 1.14. The
  numerical constants in the proofs of Lemma 8 and Corollary 4 are also
  checked in floating point.
- **Runs (floating point; data, not a check of Lemma 4).** For the
  sixteen odd \(h\le31\), columns \(3\le n\le512\) and 1024 digits there
  are 4,176,593 runs whose top lies inside the window. The largest value
  of \((b+1)/(\max(a,\log_2h,1)\log n)\) is 2.885, for \(h=1\), \(n=4\)
  and the run \([1,3]\); over the columns \(n\ge64\) it is 1.924, for
  \(h=1\), \(n=64\) and the run \([1,7]\). So on this grid the inequality
  of Lemma 4 holds with 3 in place of \(C_1=1.17\times10^{11}\).
- **Sizes (floating point).** With \(\tau=\log t\), and \(\log(t+2)\)
  replaced by \(\tau\):

| \(\log t\) | \(J_t\) | \(R_t\) | \(\log_{10}\varepsilon_t\) | \(\log_{10}\lambda_0^{J_t}\) |
|---:|---:|---:|---:|---:|
| \(10^7\) | 120,182 | 0 | 1.37 | −0.36 |
| \(10^8\) | 1,138,793 | 1 | 1.44 | −3.46 |
| \(10^9\) | 10,820,471 | 3 | 1.27 | −32.83 |
| \(10^{10}\) | 103,068,789 | 7 | 0.64 | −312.74 |
| \(10^{11}\) | 983,983,197 | 15 | −0.92 | −2985.64 |
| \(10^{12}\) | 9,413,277,760 | 31 | −4.34 | −28562.18 |
| \(10^{15}\) | \(8.33\times10^{12}\) | 248 | −53.99 | \(-2.53\times10^7\) |
| \(10^{20}\) | \(6.99\times10^{17}\) | 8,414 | −1954.09 | \(-2.12\times10^{12}\) |

  The last column is an upper bound for the last term of Theorem 1 for
  \(R=0\) and \(n_0=\lceil\sqrt t\rceil\), where \(J\ge J_t\). The least
  \(\log t\) with
  \(J_t\ge48278\) is \(3.93\times10^6\); with
  \(\lambda_0^{J_t}\le\tfrac12\), \(8.22\times10^6\); with
  \(\varepsilon_t<1\), \(3.20\times10^{10}\); with
  \(\varepsilon_t\le2^{-10}\), \(4.73\times10^{11}\); and with
  \(760\cdot2^{-(1-\gamma)L_t}<1\), where Corollary 4 is below the sieve
  count for every \(L\ge L_t\), \(1.96\times10^{18}\); there
  \(L_t=192\).

## 8. Limits, stated plainly

- The theorems are effective and explicit, and useless at any length that
  can be written down in full: the first length at which Theorem 2 gives
  a bound below one has about \(1.4\times10^{10}\) decimal digits. No
  computation can test them, and the computations of Section 7 test the
  counting lemmas only.
- The rate is slower than any power of \(1/t\) and faster than any power
  of \(1/\log t\). There is no power saving, and nothing here improves
  the survivor exponent.
- The bottleneck is the number of trials, about
  \(\log t/\log\log t\). It comes from using Lemma 4 for the worst
  possible arrangement of runs. On the grid of Section 7 runs are far
  shorter than Lemma 4 allows, and the walk meets a bottom point every
  few steps; no proof of that is known.
- Only Lemma 5 has a kernel proof, in an integer form. Lemma 4, which
  is the application of Yu's theorem, Lemmas 6 to 8, the pairing
  inequality and the proofs of the theorems are written mathematics.
- The value of \(C_1\) depends on a theorem quoted from a secondary
  source. With a different admissible constant in Lemma 4, every
  statement holds with that constant in place of \(C_1\).
- The depth in Corollary 3 is at most about \((\log t)^{1/3}\). The
  collision criterion needs a depth proportional to \(t\).
- Corollary 4 improves the residue-sieve count by a factor that tends to
  zero, and by nothing more: for every depth beyond \(L_t\) it uses only
  the first \(t+L_t\) steps. The factor is
  \(760\cdot2^{-(1-\gamma)L_t}\le800\,\varepsilon_t^{1/200}\), which is at
  most \(800\exp(-(\log t)^{1/3}/(6000\log\log t))\) for all sufficiently
  large \(t\) and never below \(760\exp(-(\log t)^{1/3}/199)\), because
  \(\varepsilon_t\ge\exp(-(\log t)^{1/3})\); so it is larger than every
  negative power of \(t\). The exponent \(\gamma\) of the count is
  unchanged. The statement is about
  coefficient survivors; it is a statement about actual stopping times
  only where the coefficient-stopping correspondence is known. No
  comparison with the literature is claimed.
- The statements hold verbatim for \(3x-1\), whose coefficients are
  complex conjugates and whose survivor words are the same.
- The results concern counts of exponentially many starts. They say
  nothing about cycles or divergent trajectories, and no individual
  trajectory is controlled.

## 9. Reproduction

```
cargo run --release --locked --bin verify-survivor-decay-effective
```

The run takes about one second on ten cores and about 400 MB of memory.
It writes `results/survivor-decay-effective/finite-checks.json` and
`verification.json`, which pins the SHA-256 digests of this note, of the
verifier and of the finite checks. `--checks-only PATH` writes the finite
checks only, and `--quick PATH` does the same on a small grid. There is no
Python in this milestone. The Lean proof of Lemma 5 is checked by
`cargo run --release --locked --bin verify-survivor-ballot-bounds`; see
Section 6 of [the ballot note](SURVIVOR-BALLOT-BOUNDS.md) for what that
check is.
