# Digit-run lineages of h·3^(-n) along the survivor corridor

**Status, 2026-11-30: four elementary lemmas with exhaustive finite
certification, one written theorem that uses the p-adic subspace theorem,
and an outline of what decay at every length would still need. Not a
Collatz proof.** Lemmas 1 to 4 are written mathematics, checked by a native
Rust computation in exact integer arithmetic on a finite grid; see
[the verification record](../results/digit-run-lineages/verification.json).
Theorem 5 and Corollary 6 are written mathematics whose only external input
is Schlickewei's p-adic subspace theorem (in two variables, Ridout's
theorem); they are ineffective. Section 6 is an outline, not a proof. An
independent model referee (not a human) reviewed two versions, with its
own brute-force computations. In the first it found Theorem 5 correct as
written and two errors (runs that start at position 0 were excluded, which
broke the successor statement for \(q=-3\); one step in the proof of
Corollary 6 was invalid, although the statement is true), one false claim
and two gaps in the outline, and minor issues. In the revised version it
confirmed Lemmas 1 to 4, Theorem 5, Corollary 6 and every number of
Section 7, and found two new false statements, one in the outline of
Section 6 and one in the explanation of the walk data, with minor issues.
All are fixed in this version; the last fixes have not been re-read.
Nothing here is kernel checked. The positive-integer Collatz conjecture
remains unresolved.

The [continuation note](SURVIVOR-BINARY-CONTINUATION.md) writes the Fourier
coefficients of the binary continuation of coefficient survivors as sums
over lattice paths whose phases are read from the binary digits of the
2-adic integers \(Y_n=h3^{-n}\) (its Lemma 3). A local factor gains where
two consecutive digits differ (its Proposition 6), runs of equal digits are
triangles whose hypotenuse has slope \(\log_23\) (its Proposition 7), and
the survivor walk moves parallel to those hypotenuses, so a single long run
can silence a long stretch of the walk. Its Section 10 says what a proof of
an exponential rate along those lines would need: a lower bound for the
probability that an odd site sits at a digit change, and control of long
digit runs along the corridor. For the second it expected a qualitative
statement for all large \(t\) from Ridout's theorem. This note writes out that qualitative
statement, with the exact structure of the runs.

- **Exact, elementary.** A maximal run of digits \([a,b]\) of \(Y_n\) is a
  congruence \(3^nq\equiv h\pmod{2^{b+1}}\) with \(|q|\le2^a\) (Lemma 1),
  so \(b-a\le n\log_23+\log_2(h+1)-1\) (Lemma 2). Runs persist under
  division by three exactly while \(3\mid q\), forming *lineages* with a
  constant top; a lineage whose last run is \([a_R,b]\) spans at most
  \((b-a_R+1)/\log_23+1\) columns, the column after it alternates, and the
  one after that has no four equal consecutive digits (Lemma 3). Two runs
  of different lineages in columns \(n_1\le n_2\) overlap in depth by at
  most \((n_2-n_1)\log_23\) (Lemma 4).
- **Written, external, ineffective.** For every \(\varepsilon>0\) all but
  finitely many runs satisfy \(b-a\le\varepsilon(n\log_23+a)+O_h(1)\)
  (Theorem 5). Hence for every \(\varepsilon>0\) and all large \(t\), every
  lineage that meets the survivor corridor of length \(t\) spans at most
  \(\varepsilon t\) of its columns (Corollary 6). Lemma 2 alone allows
  lineages that span a fixed proportion of the corridor.
- **Certified, finite.** Lemmas 1 to 3 for every run of \(h3^{-n}\) with
  \(h\) odd and at most 31, \(n\le512\) and digits below 1024, and Lemma 4
  for all pairs of such runs at column distance at most 24. Exact laws of
  the survivor walk at four lengths, as illustrations.
- **Open when this note was written; since settled by another route.**
  The probabilistic half. Section 6 names three properties of the survivor
  walk, none of them proved, and outlines how, together with Corollary 6,
  they would give decay of the coefficients at every length,
  qualitatively. **Update, 2026-12-01:**
  [the decay note](SURVIVOR-DECAY-EVERY-LENGTH.md) proves that decay, with
  a different splitting that needs none of the three properties in the
  form stated here; it uses Lemma 3 and Theorem 5 of this note and
  [the ballot bounds](SURVIVOR-BALLOT-BOUNDS.md). No rate follows, because
  Theorem 5 is ineffective.

## 1. Setting

Let \(\beta=\log_23\). Throughout \(h\) is an odd positive integer. For
\(n\ge0\) let \(Y_n=h3^{-n}\in\mathbf Z_2\), so \(Y_{n+1}=Y_n/3\) and every
\(Y_n\) is odd. A *run* of \(Y_n\) is a maximal interval \([a,b]\) of
positions, \(0\le a\le b\), on which the binary digits of \(Y_n\) are all
equal to some \(c\): digit \(b+1\) differs from \(c\), and so does digit
\(a-1\) if \(a\ge1\). A run with \(a=0\) has \(c=1\), because \(Y_n\) is
odd. We call \(n\) the column of the run, \(a\) its bottom and \(b\) its
top.

In the coefficient \(F_t(h;L)\) of the continuation note, the \(i\)-th one
of a survivor word, at position \(\tau_i\), contributes the phase
\(e\bigl(-(Y_{i+1}\bmod2^{D_i})/2^{D_i}\bigr)\) with depth
\(D_i=t+L-\tau_i\). Survival means \(\tau_0=0\) and \(\tau_i<i\beta\) for
\(i\ge1\), so the walk \(i\mapsto D_i\) visits column \(i+1\) at a depth of
at least \(t+L-i\beta\). We call
\[
 R_{t,L}=\{(n,D):\ 1\le n\le t,\ t+L-(n-1)\beta-1\le D\le t+L\}
\]
the *corridor region*. Every phase of every survivor of length \(t\) is
read at a point of \(R_{t,L}\), and so is the digit just below it, which
the splitting inequality of the continuation note also uses.

## 2. Runs as congruences

**Lemma 1.** Let \([a,b]\) be a run of \(Y_n\) with digit \(c\). Put
\(q=Y_n\bmod2^a\) if \(c=0\) and \(q=(Y_n\bmod2^a)-2^a\) if \(c=1\). Then
\[
 2^{a-1}\le q<2^a\ \ (c=0),\qquad -2^a\le q<-2^{a-1}\ \ (c=1,\ a\ge1),
 \qquad q=-1\ \ (a=0),
\]
so \(|q|\le2^a\), and
\[
 Y_n\equiv q+2^{b+1}\pmod{2^{b+2}},\qquad
 3^nq\equiv h\pmod{2^{b+1}},\qquad v_2(3^nq-h)=b+1.              \tag{2.1}
\]
The pair \((n,q)\) determines the run: \(c\) is the sign of \(q\), the
bounds fix \(a\), and (2.1) fixes \(b\).

*Proof.* Digits \(a,\dots,b\) of \(Y_n\) equal \(c\), so
\(Y_n\equiv(Y_n\bmod2^a)+c(2^{b+1}-2^a)=q+c\,2^{b+1}\pmod{2^{b+1}}\), and
digit \(b+1\) of \(Y_n\) is \(1-c\), while the integer \(q\) has the digit
\(c\) at every position from \(a\) on. Hence
\(Y_n\equiv q+2^{b+1}\pmod{2^{b+2}}\). If \(a\ge1\) and \(c=0\), digit
\(a-1\) is one, so \(2^{a-1}\le q<2^a\). If \(a\ge1\) and \(c=1\), digit
\(a-1\) is zero, so \(Y_n\bmod2^a<2^{a-1}\). If \(a=0\) then \(c=1\) and
\(q=-1\). Multiplying the congruence by the odd number \(3^n\) gives
\(h\equiv3^nq+2^{b+1}\pmod{2^{b+2}}\). \(\square\)

**Lemma 2.** For every run, \(3^nq\ne h\) and
\(2^{b+1}\le|3^nq-h|\le3^n2^a+h\). In particular
\[
 b-a\le n\beta+\log_2(h+1)-1 .                                  \tag{2.2}
\]

*Proof.* By (2.1) the integer \(3^nq-h\) has a finite 2-adic valuation,
so it is not zero, and \(2^{b+1}\) divides it. Also
\(|3^nq-h|\le3^n|q|+h\le3^n2^a+h\le(h+1)3^n2^a\). \(\square\)

The bound (2.2) allows a run of length close to \(n\beta\) in every
column, which is the length of the corridor's depth range at column
\(n\). So Lemma 2 cannot keep a single run from silencing a fixed
proportion of the corridor.

## 3. Lineages

**Lemma 3.** Let \([a,b]\) be a run of \(Y_n\) with digit \(c\) and
number \(q\) as in Lemma 1.

1. If \(n\ge1\), digits \(a+2,\dots,b\) of \(Y_{n-1}=3Y_n\) equal \(c\).
2. If \(3\mid q\), then \(Y_{n+1}\) has a run \([a',b]\) with the same top
   \(b\), the same digit \(c\), bottom \(a'\le a-1\) and number \(q/3\).
3. If \(3\nmid q\), digits \(a+1,\dots,b\) of \(Y_{n+1}\) alternate.
4. If \(3\nmid q\), no four consecutive positions in \([a+1,b]\) carry
   equal digits of \(Y_{n+2}\).

*Proof.* Three facts about tails. Let \(N\) be an integer and \(2^p>|N|\).
(T0) The digits of \(N\) at positions \(p\) and above are all 0 if
\(N\ge0\) and all 1 if \(N<0\). Now let \(3\nmid N\), \(d\in\{3,9\}\),
\(x=N/d\in\mathbf Z_2\), and \(N_p=(N-d\,(x\bmod2^p))/2^p\). The digits of
\(x\) at positions \(p\) and above are the digits of the 2-adic integer
\((x-(x\bmod2^p))/2^p=N_p/d\). The number \(N-d(x\bmod2^p)\) is an integer
divisible by \(2^p\) in \(\mathbf Z_2\), so \(N_p\) is an integer, and
\(N/2^p-d<N_p\le N/2^p\) with \(|N|<2^p\) gives \(-d\le N_p\le0\). Since
\(N_p2^p\equiv N\pmod d\), three does not divide \(N_p\). So
\(N_p/d=-m/d\) with \(0<m<d\) and \(3\nmid m\). (T1) For \(d=3\):
\(-1/3=\sum_j4^j\) and \(-2/3=2\sum_j4^j\), whose digits alternate. (T2)
For \(d=9\): \(-m/9=7m\sum_j64^j\), the six-digit block of
\(7m\in\{7,14,28,35,49,56\}\) repeated for ever. These blocks are the
rotations of \(000111\), so among these digits no four consecutive ones
are equal.

Part 1: \(Y_{n-1}\equiv3q\pmod{2^{b+1}}\) and \(|3q|<2^{a+2}\); apply (T0)
with \(p=a+2\). Part 2: here \(a\ge1\), because \(q=-1\) is not divisible
by three. By (2.1) and since \(3^{-1}\) is odd,
\(Y_{n+1}\equiv q/3+2^{b+1}\pmod{2^{b+2}}\), and
\(|q/3|\le2^a/3<2^{a-1}\). By (T0) with \(p=a-1\), digits
\(a-1,\dots,b\) of \(Y_{n+1}\) equal the sign digit \(c\) of \(q/3\), and
digit \(b+1\) is \(1-c\). So \(Y_{n+1}\) has a run with top \(b\), digit
\(c\) and bottom \(a'\le a-1\). Its number \(q'\) satisfies
\(q'\equiv Y_{n+1}\equiv q/3\pmod{2^{b+1}}\) and
\(|q'-q/3|<2^{a'}+2^{a-1}\le2^a\le2^{b+1}\), so \(q'=q/3\). Parts 3 and 4:
\(Y_{n+1}\equiv q/3\) and \(Y_{n+2}\equiv q/9\) modulo \(2^{b+1}\), and
\(|q|\le2^a<2^{a+1}\); apply (T1) and (T2) with \(N=q\) and \(p=a+1\).
\(\square\)

Call the run of part 2 the *successor* of \([a,b]\). A **lineage** is a
maximal chain of runs in consecutive columns \(n_L,\dots,n_R\), each the
successor of the previous one. By part 2 a run has a successor exactly
when three divides its number, so a lineage ends at a run whose number
\(q_R\) is not divisible by three, its numbers are \(3^{n_R-m}q_R\) in
column \(m\), all its runs have the same top \(b\), and its bottoms
decrease strictly to the right. By parts 3 and 4, in the column after the
last run the digits alternate on \([a_R+1,b]\), and in the column after
that no four consecutive positions of \([a_R+1,b]\) carry equal digits.
The **width** of the lineage is \(n_R-n_L+1\). In the plane of columns and
depths a lineage is the triangle of the continuation note: a horizontal
top, a vertical right side, and a bottom that rises to the left.

**Width bound.** If a lineage ends with the run \([a_R,b]\), its run in
column \(n_R-m\) has a number of modulus \(3^m|q_R|\ge3^m2^{a_R-1}\) and
of modulus at most \(2^b\), by Lemma 1. Hence
\[
 3^{W-1}2^{a_R-1}\le2^{b},\qquad
 W\le\frac{b-a_R+1}{\beta}+1 .                                  \tag{3.1}
\]
The same holds for any stretch of \(W\) consecutive columns of a lineage,
with \([a_R,b]\) the run in the last column of the stretch.

**Lemma 4 (repulsion).** Let \([a_1,b_1]\) and \([a_2,b_2]\) be runs of
\(Y_{n_1}\) and \(Y_{n_2}\), \(n_1\le n_2\), with numbers \(q_1,q_2\), and
suppose \(q_1\ne3^{n_2-n_1}q_2\), that is, they are not runs of one
lineage. Then
\[
 2^{\min(b_1,b_2)+1}\le|q_1-3^{n_2-n_1}q_2|\le2^{a_1}+3^{n_2-n_1}2^{a_2}.
\]
Consequently, if the two runs overlap in depth,
\(2^{\min(b_1,b_2)-\max(a_1,a_2)+1}\le3^{n_2-n_1}+1\), and for
\(n_1<n_2\) the overlap \(\min(b_1,b_2)-\max(a_1,a_2)\) is at most
\((n_2-n_1)\beta\).

*Proof.* By (2.1) for both runs,
\(3^{n_1}q_1\equiv h\equiv3^{n_2}q_2\pmod{2^{\min(b_1,b_2)+1}}\); divide by
the unit \(3^{n_1}\). The difference is nonzero by assumption. The upper
bound is the triangle inequality, and
\(2^{a_1}+3^{n_2-n_1}2^{a_2}\le(3^{n_2-n_1}+1)2^{\max(a_1,a_2)}\).
\(\square\)

Two runs of one column are disjoint, which is the case \(n_1=n_2\). For
\(n_1<n_2\) the lemma says that different lineages stack: where two of them
overlap in depth, the overlap is shorter than the columns between them
times \(\beta\). It does not bound a single lineage, and it is not used
below; the record certifies it as a structural fact.

## 4. Long runs are finitely many

**Theorem 5.** Let \(\varepsilon>0\). All but finitely many runs
\([a,b]\) of \(Y_n=h3^{-n}\), over all columns \(n\ge1\), satisfy
\[
 b-a\le\log_2\bigl(h(h+1)\bigr)-1
        +\varepsilon\bigl(n\beta+a+\log_2(h+1)\bigr).            \tag{4.1}
\]

The input is the p-adic subspace theorem (Schlickewei 1977; see Schmidt,
*Diophantine Approximations and Diophantine Equations*, Lecture Notes in
Mathematics 1467, or Bombieri and Gubler, *Heights in Diophantine
Geometry*, Chapter 7), in the following form. Let \(S\) be a finite set of
places of \(\mathbf Q\) containing \(\infty\), with \(|p|_p=1/p\), and for
each \(v\in S\) let \(L_{1,v},\dots,L_{N,v}\) be linearly independent
linear forms in \(N\) variables with rational coefficients. Then for every
\(\varepsilon>0\) the primitive vectors \(x\in\mathbf Z^N\) with
\[
 \prod_{v\in S}\prod_{i=1}^N|L_{i,v}(x)|_v<\|x\|^{-\varepsilon},
 \qquad\|x\|=\max_i|x_i|,
\]
lie in finitely many proper subspaces of \(\mathbf Q^N\). For \(N=2\) this
is Ridout's theorem. The theorem is ineffective: it gives no bound for the
size of the solutions. These citations are recalled, not re-read.

*Proof of Theorem 5.* Take a run with number \(q\). By Lemma 2,
\(3^nq\ne h\). Put
\[
 x=(x_1,x_2)=(3^nq,\ 3^nq-h)\in\mathbf Z^2,\qquad
 S=\{\infty,2,3\},
\]
with the forms \(X_1-X_2,\ X_2\) at \(\infty\) and \(X_1,\ X_2\) at \(2\)
and at \(3\); each pair is linearly independent. Then \(x_1-x_2=h\), and
by Lemmas 1 and 2,
\[
 |x_2|_\infty\le3^n2^a+h,\quad |x_2|_2=2^{-(b+1)},\quad
 |x_1|_3\le3^{-n},
\]
while \(|x_1|_2\le1\) and \(|x_2|_3\le1\). So the product is at most
\[
 h\,(3^n2^a+h)\,2^{-(b+1)}\,3^{-n}\le h(h+1)\,2^{a-b-1},
\]
and \(\|x\|\le(h+1)3^n2^a\). Let \(g=\gcd(x_1,x_2)\), which divides \(h\),
and \(x=gx'\). The product for \(x\) is the product for \(x'\) times
\(\bigl(\prod_{v\in S}|g|_v\bigr)^2\ge1\), and \(\|x'\|\le\|x\|\). If (4.1)
fails, then \(h(h+1)2^{a-b-1}<\bigl((h+1)3^n2^a\bigr)^{-\varepsilon}\), so
the product for \(x'\) is below \(\|x'\|^{-\varepsilon}\): \(x'\) is a
primitive solution of the inequality of the subspace theorem and lies on
one of finitely many lines through the origin. Such a line meets the line
\(x_1-x_2=h/g\) in at most one point, and \(h\) has finitely many
divisors. So only finitely many vectors \(x\) occur. Each \(x\)
determines \(3^nq\ne0\), hence the number \(q\) for each of the finitely
many \(n\le v_3(x_1)\), and \((n,q)\) determines the run by Lemma 1. So
finitely many runs violate (4.1). \(\square\)

**Effective bounds.** Linear forms in 2-adic logarithms (Yu) give an
effective bound of the shape \(b\le C(h)\,(a+1)\log(n+2)\) with an
explicit but enormous \(C(h)\). That allows a run from depth \(a\) up to
\(C(h)a\log n\), which covers most of the corridor's depth range, so it
does not replace Theorem 5 here. This remark is recalled, not used or
verified.

## 5. Lineages along the corridor

A run \([a,b]\) of column \(n\) *meets* \(R_{t,L}\) if \((n,D)\in R_{t,L}\)
for some \(a\le D\le b\).

**Corollary 6.** Let \(L\ge1\) and \(\varepsilon>0\). There is \(t_0\)
such that for every \(t\ge t_0\): every lineage that contains a run
meeting \(R_{t,L}\) has at most \(\varepsilon t\) of its columns inside
\(1\le n\le t\).

*Proof.* Apply Theorem 5 with \(\varepsilon/8\) in place of
\(\varepsilon\). Let \(E\) be the finite set of runs violating (4.1), and
let \(N_E\) and \(B_E\) be the largest column and the largest top of a run
in \(E\) (zero if \(E\) is empty). Put
\[
 C=\frac{\log_2(h(h+1))+\tfrac\varepsilon8\bigl(L+\log_2(h+1)\bigr)}{\beta}+1,
 \qquad
 t_0=\max\Bigl(B_E+N_E\beta+2,\ \frac{4C}{3\varepsilon}\Bigr).
\]
Let \(t\ge t_0\), and take a lineage with a run \([a_0,b]\) in column
\(n_0\) that meets \(R_{t,L}\) at a depth \(D\). Then \(n_0\le t\),
\(a_0\le D\le t+L\) and \(b\ge D\ge t+L-(n_0-1)\beta-1\). The columns of
the lineage inside \(1\le n\le t\) form a stretch that ends at
\(n_2=\min(n_R,t)\ge n_0\). Let \([a_2,b]\) be the run of the lineage in
column \(n_2\). Bottoms decrease to the right, so \(a_2\le a_0\le t+L\).
This run is not in \(E\): otherwise \(n_0\le n_2\le N_E\) and
\(b\le B_E\), so \(t+L\le b+(n_0-1)\beta+1\le B_E+N_E\beta+1\), against
\(t\ge t_0\). So (4.1) holds for it:
\[
 b-a_2\le\log_2\bigl(h(h+1)\bigr)-1
          +\tfrac{\varepsilon}{8}\bigl(t\beta+t+L+\log_2(h+1)\bigr).
\]
By (3.1) the stretch has at most \((b-a_2+1)/\beta+1\) columns, which is
at most \(\tfrac\varepsilon8(1+1/\beta)\,t+C\le\tfrac\varepsilon4t+C\le
\varepsilon t\). \(\square\)

Tops may exceed \(t+L\), and the bottoms of the lineage to the left of
\(n_0\) may too; only the bottom in the last column of the stretch enters
(4.1). So, for large \(t\), the parallel geometry of the continuation note
cannot silence the walk along a fixed proportion of the corridor through
any single lineage. It can still do so through many short lineages in
succession, and the walk can still pass from one lineage to the next
without gaining. Excluding that is the probabilistic half.

## 6. What decay at every length would still need (outline, not a proof)

This section explains how Corollary 6 would enter a proof that
\(S_t(h;L)\to0\) for every fixed odd \(h\) and \(L\ge1\), and names the
statements that are missing. Nothing in it is claimed. It describes the
first route considered and is kept for the record: the decay note cited
above proves the statement with a splitting into adaptively chosen letter
pairs, for which the fourth exit below does not occur and property (P3)
is not needed.

**The bound to be made small.** The classes that matter are
\(G_{t,k}\) with \(k_{\min}(t)\le k\le k_{\min}(t)+J\), where \(J\) is of
order \(\log t\) by the mass bound used in the survivor-count note; they
carry all but a vanishing proportion of \(G_t\), and everything below
would have to hold uniformly over them. Fix such a class and let \(\mu\)
be the uniform measure on it. By Proposition 6 of the continuation note,
\(|F_{t,k}(h;L)|/\#G_{t,k}\le\mathbf E_\mu\prod_{i\text{ odd}}\varphi_i\),
where, given the even sites, the odd site \(i\) is uniform on an interval
\(J_i\) of depths in column \(i+1\) and
\(\varphi_i\le1-(2-\sqrt2)\,m_i/|J_i|\), with \(m_i\) the number of
disjoint pairs of depths in \(J_i\) at which consecutive digits of
\(Y_{i+1}\) differ. It would suffice that the sum of \(m_i/|J_i|\) over
odd \(i\) exceeds any fixed bound with \(\mu\)-probability tending to one.
Then \(E_t(h';L')\to0\) for every odd \(h'\) and \(1\le L'\le L\), and
dominated convergence over the frequencies, followed by \(r\to\infty\) in
(3.5) of the survivor-count note, whose first term does not depend on
\(t\), would give \(M(t,L)/P(t,L)\to1\) for every fixed \(L\).

**Quiet and active steps.** Let \(E_j\) be the depth of the even site
\(2j\) and \(G_j=E_j-E_{j+1}\) the two-step gap. The interval
\(J_{2j+1}\) consists of the depths strictly between \(E_{j+1}\) and
\(E_j\), except that the barrier can remove the lowest of them, which
happens only when the slack at site \(2j+2\) is zero. Assume that slack
is at least one. Let
\(r_j\) be the distance from \(E_j\) down to the first position
\(D\le E_j-2\) at which digits \(D\) and \(D-1\) of \(Y_{2j+2}\) differ.
If \(r_j\le K\) the step is *active*: a gap \(G_j\) in \([r_j+1,K+1]\)
puts the pair \(D,D+1\) into \(J_{2j+1}\), with a gain of at least
\((2-\sqrt2)/K\). If \(r_j>K\) the step is *quiet*: the walk sits inside a
run of column \(2j+2\), more than \(K\) above its bottom. A quiet stretch
ends in one of four ways. First, the lineage of the run ends; then by
Lemma 3 the next column alternates on \([a_R+1,b]\) and the one after has
no four equal consecutive digits there, so for \(K\ge5\) the next step is
active if the next even site lies at depth \(a_R+6\) or above. Second,
the walk drifts down to the bottom of the run, and the step becomes
active. Third, the walk jumps across the bottom; then \(J_{2j+1}\)
contains the boundary pair and the step gains at least
\((2-\sqrt2)/(G_j-1)\). Fourth, the lineage ends and the walk lands
within five positions above \(a_R\) without crossing the bottom. That
step gains nothing, and below \(a_R+1\) the digits of the later columns
are not controlled by Lemma 3, so the next step can be quiet inside a
different lineage. (For \(h=1\) the lineage of the run \([271,277]\)
ends in column 10, and column 12 has ones at all positions 259 to 270.)
The fourth exit needs a gap of about \(r_j\) at the step where the
lineage ends, and its probability would have to be bounded away from
one. Inside one lineage the distance to
the bottom changes by the drop of the bottom over two columns, which is 3
or 4, minus \(G_j\), which has mean about \(2\beta\approx3.17\): the walk
is parallel to the triangle, as in the continuation note.

**What Corollary 6 contributes.** For large \(t\), each quiet stretch
inside one lineage lasts at most \(\varepsilon t\) columns, so the middle
third of the corridor contains at least about \(1/(6\varepsilon)\) active
steps or ends of lineage stretches, for every survivor word, and
\(\varepsilon\) is arbitrary. Without Theorem 5 a single lineage could
cover the whole middle third.

**What is missing.** This route needs three properties of the survivor
walk, uniformly over the classes above, and an argument that combines
them:

- (P1) Entropic repulsion: for fixed \(s_0\), with \(\mu\)-probability
  tending to one, the slack \(\lceil m\beta\rceil-1-\tau_m\) stays above
  \(s_0\) for all \(m\) in the middle third.
- (P2) Local gap bounds at typical states: outside a set of states of
  \(\mu\)-probability tending to zero, conditional on the past, a two-step
  gap takes each value in \([2,g_0]\) with probability at least
  \(c(g_0)>0\), and exceeds \(g\) with probability at most \(C\rho^g\),
  \(\rho<1\). (States near the barrier have truncated gap laws,
  so no uniform version holds; see Section 7.)
- (P3) An occupation bound for the distance to the bottom of a lineage,
  conditional on the past: the expected number of steps at distance \(r\)
  before the walk becomes active is at most \(C(r+1)\). With (P2) this
  would make exits by a jump from a high level, which gain only about
  \(1/r\), unlikely: their expected number per stretch would be at most
  \(C\sum_{r>K}(r+1)\rho^r\).

The combining argument is not written either: it must turn (P1) to (P3)
into a lower bound, conditional on the past, for the probability of a
gain of fixed size at each lineage stretch and each active step, so that
the number of gains dominates a binomial variable with about
\(1/(6\varepsilon)\) trials and
\(\mathbf E_\mu\prod\varphi_i\le e^{-c/\varepsilon}+o(1)\). The survivor
measure is a nearest-neighbour Gibbs measure in the site index (the
continuation note, Section 10), and a walk conditioned to stay above a
line behaves like a Bessel-type process, which suggests the three
properties but proves none. The barrier is an irrational line, so the
classical reflection and ballot arguments do not apply directly. The
height \(k_i\beta-i\) moves by \(\beta-1\) or \(-1\), so its values at time
\(i\) lie in \(-i+\beta\mathbf Z\): a lattice walk with span \(\beta\) and a
shift. Local limit theorems for random walks conditioned to stay
positive, including lattice increments with a span and a shift, are in
Caravenna ([arXiv:math/0406182](https://arxiv.org/abs/math/0406182)) and
Vatutin and Wachtel ([arXiv:0711.1302](https://arxiv.org/abs/0711.1302)),
and Tarasov ([arXiv:2610.33612](https://arxiv.org/abs/2610.33612)) treats
arbitrary endpoints. These are pointers from a literature search. Whether
they give (P1) to (P3) for this walk, which is a bridge (the number of ones
is fixed), was not checked.

**No rate.** Even with all of this, Theorem 5 gives no explicit \(t_0\),
so the outcome would be qualitative: \(S_t(h;L)\to0\) at every length,
with no rate. An exponential rate, as the certified data of the
continuation note suggest, would need far more: control of the density of
short runs, which is a normality question about the digits of
\(h3^{-n}\).

## 7. Certified data

Every number in this section is in
[the finite checks](../results/digit-run-lineages/finite-checks.json). The
verifier computes \(Y_n\bmod2^{1024}\) for the sixteen odd \(h\le31\)
(including the multiples of three \(3,9,15,21,27\)) and \(1\le n\le512\),
lists every run \([a,b]\) with \(b\le1022\), so that the digit above it is
known, and checks with exact integers:

- Lemmas 1 and 2 for all 4,194,657 runs, of which 8,192 start at
  position 0, including the exact valuation \(v_2(3^nq-h)=b+1\).
- Lemma 3 for every run. Each of the 1,395,626 runs with \(3\mid q\) has a
  successor in the next column with number \(q/3\) and the same top. Each
  of the other 2,799,031 runs is followed by alternating digits on
  \([a+1,b]\), and these are exactly the ends of the lineages that end
  inside the grid; for the 2,793,518 of them whose second next column is
  computed, no four consecutive positions of \([a+1,b]\) carry equal
  digits there. Digits \(a+2\) to \(b\) of the previous column equal the
  run digit, for every run.
- The width bound (3.1) for every stretch of a chain of successors that
  starts at the left end of the chain, which implies it for every stretch.
- Lemma 4, in its divisibility and size forms and as
  \(2^{\text{overlap}+1}\le3^{n_2-n_1}+1\), for all 145,396,995 pairs of
  runs of different lineages in columns at distance 1 to 24 that overlap
  in depth; 2,083,181 further overlapping pairs belong to one lineage. The
  pair closest to the bound has overlap 10 at column distance 7
  (\(2^{11}=2048\) against \(3^7+1=2188\)), and it occurs for several
  \(h\).

Lineage widths are close to geometric with ratio one third, as the
condition \(3\mid q\) suggests:

| width | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | \(\ge12\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| lineages | 1,869,063 | 621,216 | 206,619 | 68,050 | 23,021 | 7,369 | 2,426 | 886 | 265 | 86 | 20 | 10 |

Lineages are followed from column 1 on; nine of them begin in column 0,
so their widths are understated by one. The widest lineage has width 14 (for \(h=17\), ending in column 152 with
the run \([801,822]\), and for \(h=31\), ending in column 73 with
\([330,350]\)).

The ratio in Theorem 5 falls with the column. The table gives, for each
block of columns, the longest run over all sixteen values of \(h\), and
the largest value of \((b-a)/(n\beta+a)\), rounded up to three decimals
using \(1.5849<\beta\):

| columns | longest run | largest \((b-a)/(n\beta+a)\) |
|---|---:|---:|
| 1 | 5 | 2.524 |
| 2–3 | 5 | 1.262 |
| 4–7 | 11 | 0.884 |
| 8–15 | 17 | 0.517 |
| 16–31 | 19 | 0.340 |
| 32–63 | 20 | 0.174 |
| 64–127 | 21 | 0.115 |
| 128–255 | 22 | 0.050 |
| 256–511 | 19 | 0.030 |
| 512 | 13 | 0.012 |

In the first columns the ratio exceeds one: there the term
\(\log_2(h+1)\) of (2.2) dominates, through runs that start at position 0
(for \(h=29\) the digits of \(Y_1\) at positions 0 to 4 are all ones). On
the rest of the grid the longest runs are about 20 digits long among 1024,
the size one expects for random digits, while Lemma 2 would allow runs as
long as \(n\beta\). These numbers illustrate Theorem 5; they cannot prove
it, which is a statement about all columns.

**The walk.** For \(t\in\{60,120,200,300\}\) and \(k=k_{\min}(t)\) the
verifier computes, with exact integer path counts under the uniform
measure on \(G_{t,k}\) (whose size it checks against the recursion for
\(\#G_{t,k}\)), two quantities behind (P1) and (P2). The first is the
probability that the slack \(\lceil m\beta\rceil-1-\tau_m\) falls to
\(s_0\) or below for some \(m\) in the middle third. The second is the
mass of the states \(\tau_m=x\), at the even sites \(m\) with
\(\lfloor k/3\rfloor\le m\) and \(m+2\le\lfloor2k/3\rfloor\), whose
two-step gap law has \(\Pr(G=g\mid x)\) below half of a
rational lower bound for the free law \((g-1)p^2(1-p)^{g-2}\),
\(p=1/\beta\), for some \(2\le g\le6\), maximised and averaged over those
sites. Probabilities are rounded down to three decimals.

| \(t\) | \(k\) | slack \(\le2\) | slack \(\le4\) | slack \(\le8\) | off-law mass, largest | off-law mass, mean |
|---:|---:|---:|---:|---:|---:|---:|
| 60 | 38 | 0.727 | 0.960 | 1.000 | 0.535 | 0.401 |
| 120 | 76 | 0.535 | 0.820 | 0.992 | 0.264 | 0.193 |
| 200 | 127 | 0.404 | 0.671 | 0.948 | 0.165 | 0.110 |
| 300 | 190 | 0.329 | 0.563 | 0.877 | 0.110 | 0.075 |

Both quantities fall with \(t\), the second roughly like \(24/t\), which is
consistent with (P1) and with (P2) at typical states. They also show how
slow the approach is: at \(t=300\) the walk still comes within two
positions of the barrier somewhere in the middle third with probability
one third. The off-law mass sits almost entirely next to the barrier,
where the gap laws are truncated: averaged over the sites, the part at
slack at most 3 is \(0.4009\), \(0.1934\), \(0.1109\) and \(0.0753\)
at the four lengths, and the part at slack 4 or more is \(2.5\cdot10^{-4}\),
\(6.3\cdot10^{-6}\), \(1.3\cdot10^{-8}\) and below \(10^{-9}\) (the
first three rounded up). So the lower bounds of (P2) fail near the
barrier and can only hold at typical states, and (P1) and (P2) are two
sides of one fact. These are finite illustrations, not proofs.

## 8. Limits, stated plainly

- Theorem 5 and Corollary 6 rest on the p-adic subspace theorem and are
  ineffective. No explicit \(t_0\) is known.
- Corollary 6 bounds single lineages. The route of Section 6 to decay at
  every length needs the probabilistic statements (P1) to (P3) and the
  argument that combines them. None of that is proved, and without it
  nothing new is proved about the coefficients.
- Even decay at every length would give only qualitative statements at a
  fixed depth \(L\), not a depth proportional to \(t\), so the survivor
  exponent would not improve.
- The structure is the same for \(3x-1\): its coefficients are the
  complex conjugates, built from the same digits.
- Nothing here concerns individual trajectories, cycles or divergence.

## 9. Reproduction

```
cargo run --release --locked --bin verify-digit-run-lineages
```

The run takes about ten seconds on ten cores and about 540 MB of
memory. It writes `results/digit-run-lineages/finite-checks.json` and
`verification.json`, which pins the SHA-256 digests of this note, of the
verifier and of the finite checks. `--checks-only PATH` writes the finite
checks only, and `--quick PATH` does the same on a small grid. There is no
Python in this milestone.
