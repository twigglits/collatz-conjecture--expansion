# Binary continuation of coefficient survivors

**Status, 2026-11-27, partial review 2026-11-30: exact identities, a
written theorem on average over lengths, certified finite cancellation and
a conjecture. Not a Collatz proof.** The lemmas, propositions and
Theorem 10 below are written mathematics without independent human review.
On 2026-11-30 an independent model referee (not a human), reviewing the
survivor-count note, re-derived Lemmas 1, 2, 3 and 9, the recursion (3.1)
and the proof of Theorem 10, checked them by exact brute force for
\(t\le20\), and found no error and no gap; it flagged the exponent in the
summary below (written as 0.95 instead of \(\gamma\)) and one unstated step
in the proof of Theorem 10, both fixed. Sections 4 to 8 and 10 have not
been refereed. The finite statements of
Sections 4, 6, 7 and 8 are certified by a native Rust computation that uses
integer arithmetic only, with error bounds carried as exact integers; see
[the verification record](../results/survivor-binary-continuation/verification.json).
Sections 7 and 8 also use the Erdős–Turán inequality, an external theorem.
Nothing here is kernel checked. The positive-integer Collatz conjecture
remains unresolved.

The [conditional Fourier obstruction](CONDITIONAL-FOURIER-OBSTRUCTION.md)
showed that after conditioning on coefficient survival a primitive ternary
frequency can keep a coefficient above \(4/5\), and it left open whether the
*binary continuation* still mixes. The
[integer horizon note](INTEGER-HORIZON-TRANSITION.md) asked for exactly that
conditional binary control. This note isolates the frequencies that govern
the continuation and reports what happens at them.

- **Exact.** The next parities of the least start in a survivor class are
  the top bits of an explicit 2-adic sum, so fairness of the continuation is
  an equidistribution statement for a point set in \([0,1)\). Its Fourier
  coefficients are sums over lattice paths with phases read from the binary
  digits of \(h3^{-n}\), and satisfy a two-term recursion.
- **Certified, finite.** Through length \(t=2048\) the coefficients at
  \(h\in\{1,3,5,7\}\) have modulus between \(2^{-t/2-5}\) and
  \(2^{-t/2+14}\). At \(t=2048\) this is about \(2^{-47}\) times the inverse
  square root of the number of survivors. At \(t=400\) and \(t=1000\) the
  next parities of survivors are certified fair within explicit bounds, and
  the number of starts below \(2^t\) that survive \(L\) further steps is
  determined up to a relative error between \(0.07\) and \(9.4\) percent,
  depending on \(t\) and \(L\).
- **Written.** A splitting inequality bounds each coefficient by an average,
  over survivors, of a product of local factors. A factor gains where the
  binary digits of \(h3^{-n}\) change. Long runs of equal digits are the
  obstruction to this method, and survival conditioning is the critical
  case in which the walk moves parallel to those runs.
- **Written, unconditional.** On average over lengths \(T\le t<2T\) the
  squared coefficients are at most \(T^{-\gamma+o(1)}\), with
  \(\gamma=0.94995\ldots\) and explicit constants (Theorem 10). Hence the next parity of survivors is
  asymptotically fair for all lengths outside a set of density zero
  (Corollary 11). The proof uses Parseval on the last \(\log_2t\) steps and
  the fact that the residues \(h3^{-k}\) are distinct.
- **Open.** Decay at every length, and any exponential rate.
  (**Update, 2026-12-01:** decay at every length, for fixed \(h\) and
  \(L\) and without a rate, is proved in
  [the decay note](SURVIVOR-DECAY-EVERY-LENGTH.md). Any rate at an
  individual length remains open.)

## 1. Setting

Let \(T(n)=n/2\) for even \(n\) and \(T(n)=(3n+1)/2\) for odd \(n\), on the
integers and on the 2-adic integers \(\mathbf Z_2\). For a word
\(w\in\{0,1\}^t\) let \(k_i\) be the number of ones among its first \(i\)
letters, \(k=k_t\), and let \(0\le\tau_0<\cdots<\tau_{k-1}\le t-1\) be the
positions of the ones, the first letter having position \(0\). The numbers
whose first \(t\) parities under \(T\) spell \(w\) form one residue class
modulo \(2^t\). Let \(N_w\in[0,2^t)\) be its least nonnegative element and
\(v_w=T^t(N_w)\). For every \(n\) in the class
\[
 T^t(n)=\frac{3^k n+c_w}{2^t},\qquad
 c_w=\sum_{i=0}^{k-1}3^{k-1-i}2^{\tau_i},                       \tag{1.1}
\]
so \(T^t(n+2^tj)=T^t(n)+3^kj\) and \(0\le v_w<3^k\).

The **coefficient survivors** of length \(t\) are
\[
 G_t=\{w\in\{0,1\}^t:\ 3^{k_i}>2^i\ \text{for }1\le i\le t\},
 \qquad G_{t,k}=\{w\in G_t: k_t=k\}.
\]
Equivalently \(\tau_0=0\), \(2^{\tau_m}<3^m\) for \(1\le m<k\), and
\(2^t<3^k\). Every positive \(n\) whose word lies in \(G_t\) satisfies
\(T^i(n)>n\) for \(1\le i\le t\). A prefix of a survivor is a survivor.
The count \(\#G_t\) grows like \(2^{\gamma t}\) with
\(\gamma=H(\log_32)\approx0.950\), by the usual large-deviation count; this
rate is not used below.

For \(L\ge1\) the **continuation** \(u(w)\in\{0,1\}^L\) is the parity word
of \(v_w\), that is, parities \(t+1,\dots,t+L\) of the least start \(N_w\).
Membership in \(G_t\) depends on \(N_w\) modulo \(2^t\) only. The
continuation depends on which element of the class is least. This is the
binary horizon.

Write \(e(x)=\exp(2\pi ix)\). For \(X\in\mathbf Z_2\) and integers \(h,D\),
\(e(hX/2^D)\) means \(e(h(X\bmod 2^D)/2^D)\).

## 2. The continuation is a top-bit problem

**Lemma 1.** For \(w\in\{0,1\}^t\) put
\[
 X_w=-\sum_{i=0}^{k-1}\frac{2^{\tau_i}}{3^{i+1}}\in\mathbf Z_2 .
\]
The parity sequence of \(X_w\) under \(T\) is \(w\) followed by zeros, and
\(T^t(X_w)=0\). Hence \(X_w\bmod 2^{t+L}=N_{w0^L}\) for every \(L\ge0\).

*Proof.* Let \(\kappa_s=\#\{i:\tau_i<s\}\) and
\(y_s=-\sum_{\tau_i\ge s}2^{\tau_i-s}3^{-(i-\kappa_s+1)}\), so \(y_0=X_w\).
Every term with \(\tau_i>s\) is even. If \(s\) is not a position of a one,
\(y_s\) is even, \(\kappa_{s+1}=\kappa_s\) and \(y_s/2=y_{s+1}\). If
\(s=\tau_{\kappa_s}\), the term \(i=\kappa_s\) equals \(-1/3\), so \(y_s\)
is odd, and
\((3y_s+1)/2=-\sum_{\tau_i>s}2^{\tau_i-s-1}3^{-(i-\kappa_s)}=y_{s+1}\)
because \(\kappa_{s+1}=\kappa_s+1\). Thus \(T^s(X_w)=y_s\) has the parity
prescribed by \(w\) for \(s<t\), and \(y_t=0\). The first \(t+L\) parities
depend only on the residue modulo \(2^{t+L}\). \(\square\)

**Lemma 2.** Let \(L\ge1\), \(w\in G_{t,k}\), and let
\[
 j_L(w)=\left\lfloor\frac{X_w\bmod 2^{t+L}}{2^t}\right\rfloor\in[0,2^L),
 \qquad
 y_w=\frac{X_w\bmod 2^{t+L}}{2^{t+L}}\in[0,1).
\]
Then \(v_w+j_L(w)3^k\equiv0\pmod{2^L}\). For fixed \(k\) the continuation
\(u(w)\) is the image of \(j_L(w)=\lfloor2^Ly_w\rfloor\) under a bijection
\([0,2^L)\to\{0,1\}^L\) depending only on \(k\) and \(L\). For \(L=1\) the
next parity of \(N_w\) equals \(j_1(w)\), bit \(t\) of \(X_w\).

*Proof.* By Lemma 1, \(N_w+2^tj_L(w)\) has word \(w0^L\), and by (1.1) its
image after \(t\) steps is \(v_w+j_L(w)3^k\). A number starts with \(L\)
even steps exactly when \(2^L\) divides it. So
\(v_w\equiv-j_L(w)3^k\pmod{2^L}\), a bijection in \(j_L\), and the parity
word of length \(L\) is a bijection of residues modulo \(2^L\). \(\square\)

So the continuation is uniform on \(G_{t,k}\) exactly when the points
\(y_w\) put equal mass in the \(2^L\) intervals
\([j2^{-L},(j+1)2^{-L})\). The set is defined 2-adically and the question
is archimedean.

## 3. Fourier coefficients

For an integer \(h\) and \(L\ge0\) define
\[
 F_{t,k}(h;L)=\sum_{w\in G_{t,k}}e\!\left(\frac{hX_w}{2^{t+L}}\right),
 \qquad F_t=\sum_kF_{t,k},\qquad S_t(h;L)=\frac{F_t(h;L)}{\#G_t}.
\]
For \(L\ge1\) these are the Fourier coefficients of the points \(y_w\).
For \(L=0\) they are those of the survivor residues \(N_w/2^t\).

**Lemma 3.** Let \(T_*=t+L\) and
\(\omega(n,D)=e\bigl(-(h3^{-n}\bmod 2^D)/2^D\bigr)\).

1. \(e(hX_w/2^{T_*})=\prod_{i=0}^{k-1}\omega(i+1,\ T_*-\tau_i)\).
2. Put \(\Psi_0(0)=1\), \(\Psi_0(k)=0\) otherwise, and for \(1\le s\le t\)
   \[
    \Psi_s(k)=[3^k>2^s]\bigl(\Psi_{s-1}(k)
              +\omega(k,\ T_*-s+1)\,\Psi_{s-1}(k-1)\bigr).      \tag{3.1}
   \]
   Then \(\Psi_t(k)=F_{t,k}(h;L)\). With every \(\omega\) replaced by \(1\)
   the same recursion gives \(\#G_{t,k}\).
3. \(\omega(n,D-1)=\omega(n,D)^2\).

*Proof.* Part 1 is Lemma 1 termwise. For part 2, \(\Psi_s(k)\) is the sum,
over surviving prefixes of length \(s\) with \(k\) ones, of the product of
the phases of their ones. A prefix ending in a zero extends a prefix with
the same \(k\). A prefix ending in a one has that one at position \(s-1\)
as its \(k\)-th one, with phase \(\omega(k,T_*-(s-1))\). Part 3 is the
doubling of the angle. \(\square\)

The phase of the \(n\)-th one, placed at depth \(D=T_*-\tau\), is read from
the binary digits of the 2-adic integer \(Y_n=h3^{-n}\) below position
\(D\):
\[
 \frac{Y_n\bmod 2^D}{2^D}=0.Y_{n,D-1}Y_{n,D-2}\cdots Y_{n,0}
 \quad\text{in binary}.                                          \tag{3.2}
\]
All phases are roots of unity of 2-power order. For \(3x-1\) the same
formulas hold with \(X_w\) replaced by \(-X_w\), so every coefficient is
replaced by its complex conjugate.

**Lemma 4 (reciprocity).** For \(n,D\ge1\),
\[
 (2^{-D}\bmod 3^n)\,2^D+(3^{-n}\bmod 2^D)\,3^n=1+2^D3^n .
\]
Consequently
\(F_{t,k}(h;L)=\sum_{w\in G_{t,k}}e\bigl(\xi_kv_w/3^k\bigr)\,
 e\bigl(-h\rho_w/2^L\bigr)\) with \(\xi_k=h2^{-L}\bmod 3^k\) and
\(0<\rho_w=\sum_i2^{\tau_i-t}3^{-(i+1)}\le k/(3\cdot2^t)\).

*Proof.* The left side minus one is positive, below \(2\cdot2^D3^n\), and
divisible by both \(2^D\) and \(3^n\). Dividing by \(2^D3^n\) turns each
\(\omega\) into a ternary phase times \(e(-h/(2^D3^n))\). The ternary
phases multiply to \(e(h2^{-T_*}c_w/3^k)=e(\xi_kv_w/3^k)\), since
\(v_w\equiv2^{-t}c_w\pmod{3^k}\). For survivors \(2^{\tau_i}<3^i\).
\(\square\)

In Tao's language the coefficients are characteristic functions of the
Syracuse residue \(v_w\bmod3^k\), conditioned on survival, at the
frequencies \(\xi=h2^{-L}\bmod3^k\) with \(h\) small. The frequency
\(\xi=2^t\) of the obstruction note is the image of \(h=2^{t+L}\), the
trivial character on the binary side. There the second factor is not
negligible, and the large coefficient records that \(c_w/3^k\) is
concentrated modulo one on survivors.

**Lemma 5.** Let \(t\ge1\).

1. \(F_t(2h;L)=F_t(h;L-1)\) for \(L\ge1\).
2. Call \(w\in G_t\) *free* if \(3^k>2^{t+1}\) and *forced* otherwise. For
   odd \(h\),
   \(F_{t+1}(h;0)=-\sum_{w\in G_t\ \mathrm{forced}}e(hX_w/2^{t+1})\).
   If no power of three lies between \(2^t\) and \(2^{t+1}\), the survivor
   residues modulo \(2^{t+1}\) are invariant under adding \(2^t\).
3. \(\sum_{h\ \mathrm{odd}\bmod2^{t+1}}|F_t(h;1)|^2=2^t\,\#G_t\). The
   root mean square of \(|S_t(h;1)|\) over all odd \(h\) is
   \((\#G_t)^{-1/2}\).

*Proof.* Part 1 holds because \(X_w\bmod2^{t+L-1}\) is the reduction of
\(X_w\bmod2^{t+L}\). For part 2, \(G_{t+1}\) consists of \(w1\) for
\(w\in G_t\) and of \(w0\) for free \(w\). By Lemma 1,
\(N_{w0}=X_w\bmod2^{t+1}\), and \(N_{w1}\) is the other lift,
\(N_{w0}+2^t\) modulo \(2^{t+1}\). For odd \(h\) the two lifts have
opposite phases. For part 3, the residues \(X_w\bmod2^{t+1}\) are
distinct, so Parseval gives \(2^{t+1}\#G_t\) over all \(h\). The even
frequencies carry \(2^t\#G_t\) by part 1 and Parseval modulo \(2^t\).
\(\square\)

Part 3 is the natural benchmark. The certified values below are much
smaller than this root mean square.

## 4. The splitting inequality

Index the ones of a word by \(i=0,\dots,k-1\) and call \(D_i=T_*-\tau_i\)
the depth of site \(i\). Let \(c_i\) be the largest \(\tau\) with
\(2^\tau<3^i\). Fix the even-indexed sites. For odd \(i\) the admissible
depths form the interval
\[
 J_i=\{D:\ D_{i+1}<D<D_{i-1},\ D\ge T_*-c_i\},
\]
with \(D_{i+1}\) replaced by \(L\) when \(i=k-1\) is the last site. No
other odd site enters these constraints.

**Proposition 6.** For all \(t,L\ge1\) and integers \(h\),
\[
 |F_t(h;L)|\le\sum_{w\in G_t}\ \prod_{i\ \mathrm{odd}}
 \left|\frac1{|J_i|}\sum_{D\in J_i}\omega(i+1,D)\right| .        \tag{4.1}
\]
If \(D\) and \(D+1\) lie in \(J_i\) and digits \(D\) and \(D-1\) of
\(Y_{i+1}=h3^{-(i+1)}\) differ, then
\(|\omega(i+1,D)+\omega(i+1,D+1)|\le\sqrt2\). If \(J_i\) contains \(m_i\)
disjoint such pairs, the factor in (4.1) is at most
\(1-(2-\sqrt2)\,m_i/|J_i|\).

*Proof.* Given the even sites and \(k\), the survivors are exactly the
choices of one depth in each \(J_i\). By Lemma 3 the sum over them
factorizes: \(F_{t,k}\) is the sum over even configurations of a unimodular
number times \(\prod_{i\ \mathrm{odd}}\sum_{D\in J_i}\omega(i+1,D)\). Taking
absolute values and noting that an even configuration is shared by
\(\prod|J_i|\) survivors gives (4.1).

Write \(\varphi_D=(Y\bmod2^D)/2^D\) and let \(b\) be digit \(D\) of \(Y\).
Then \(\varphi_{D+1}-\varphi_D=(b-\varphi_D)/2\). If \(b=0\) and digit
\(D-1\) is one, \(\varphi_D\ge1/2\). If \(b=1\) and digit \(D-1\) is zero,
\(\varphi_D<1/2\). In both cases
\(1/4\le|\varphi_{D+1}-\varphi_D|\le1/2\), so the two phases differ by an
angle between \(\pi/2\) and \(\pi\) and their sum has modulus at most
\(\sqrt2\). The last claim is the triangle inequality. \(\square\)

This is Tao's pair splitting. The point is that it survives the survival
conditioning: the conditional law of an odd site is uniform on an interval.

The right side of (4.1), with \(2-\sqrt2\) replaced by the smaller rational
\(58/100\) and \(m_i\) chosen greedily, is an exact rational number. The
verifier evaluates it with integers only, with no trigonometric evaluation.

**Certified (exact rational).** The following are upper bounds for
\(\log_2|S_t(h;L)|\) obtained from (4.1) alone.

| \(t\) | \(h\) | \(L\) | bound on \(\log_2\lvert S_t\rvert\) | bound divided by \(t\) |
|---:|---:|---:|---:|---:|
| 64 | 1 | 1 | \(-2.69\) | \(-0.0420\) |
| 128 | 1 | 1 | \(-5.31\) | \(-0.0415\) |
| 256 | 1 | 1 | \(-11.12\) | \(-0.0435\) |
| 512 | 1 | 4 | \(-21.88\) | \(-0.0427\) |
| 512 | 5 | 1 | \(-22.56\) | \(-0.0441\) |
| 512 | 1 | 1 | \(-21.81\) | \(-0.0426\) |
| 1024 | 3 | 1 | \(-44.88\) | \(-0.0438\) |
| 1024 | 1 | 1 | \(-45.38\) | \(-0.0443\) |

So the mechanism of Proposition 6 alone certifies exponential decay at
rate about \(2^{-0.04t}\) on this range. The true size is much smaller.

## 5. Digit runs and the critical geometry

**Proposition 7.** Let \(Y\in\mathbf Z_2\), \(3\le a\le b\), and suppose
digits \(a,\dots,b\) of \(Y\) all equal \(c\) while digit \(a-1\) differs.
Put \(q=Y\bmod2^a\) if \(c=0\) and \(q=(Y\bmod2^a)-2^a\) if \(c=1\), so
that \(q\equiv Y\pmod{2^{b+1}}\) and \(2^{a-1}\le|q|\le2^a\).

1. Digits \(a+2,\dots,b\) of \(3Y\) equal \(c\).
2. If \(3\mid q\), digits \(a,\dots,b\) of \(Y/3\) equal \(c\).
3. If \(3\nmid q\), digits \(a+1,\dots,b\) of \(Y/3\) alternate.

*Proof.* Modulo \(2^{b+1}\), \(3Y\equiv3q\) and \(Y/3\equiv q/3\). Since
\(|3q|<2^{a+2}\), digits from \(a+2\) upward of \(3q\) equal its sign
digit. If \(3\mid q\) then \(|q/3|<2^{a-1}\) and the same holds from
\(a-1\). Otherwise \(q=3s+r\) with \(r\in\{1,2\}\) and \(|s|<2^{a-1}\).
The digits of \(1/3=\cdots10101011\) and \(2/3=\cdots101010110\) alternate
from position two upward. Adding \(s\) changes digits below \(a-1\) and
sends one carry or borrow into the alternating part, which stops within
two positions. \(\square\)

Read (3.2) with \(Y_n=h3^{-n}\), so \(Y_{n+1}=Y_n/3\). A run of equal
digits in column \(n\) occupying \([a,b]\) persists in the columns to the
left with its lower end rising by \(\log_23\) per column on average, and
persists to the right for as many columns as the power of three dividing
\(q\). In the next column the digits alternate. In the plane of pairs
\((n,D)\) a run is a triangle with a horizontal top, a vertical right
side, and a hypotenuse of slope \(\log_23\).

Inside a run \(\varphi_D\) is within \(2^{-r}\) of an integer, where \(r\)
is the distance to the lower end, so the phases are nearly one and moving
a site does nothing. Where digits change, Proposition 6 gains a constant.
In an alternating column every pair gains.

A survivor has \(2^{\tau_i}<3^i\), so its sites satisfy
\(D_i>T_*-i\log_23\): the walk \(i\mapsto D_i\) stays above a line of
slope \(\log_23\). Typical survivors stay within about \(\sqrt t\) of it;
this is standard for such conditioned walks and is not proved here. The
walk is therefore parallel to the hypotenuses.
For independent geometric gaps the walk has slope two and crosses every
triangle. That transversality drives
[Tao's decay estimate](https://arxiv.org/abs/1909.03562). Survival
conditioning is the critical case in which it is lost. A single long run
along the corridor silences every local move at once. The extreme case is
\(h=2^{t+L}\), the frequency of the obstruction note: every column
\(h3^{-n}\) has zero digits below position \(t+L\), one run that contains
the whole corridor.

For fixed small \(h\) a run in column \(n\) with lower end \(a\) and upper
end \(b\) means \(q3^n\equiv h\pmod{2^{b+1}}\) with \(|q|\le2^a\): the
power \(3^n\) is 2-adically close to a rational of small height. Runs with
\(b-a\) proportional to \(n\) would contradict Ridout-type theorems for
large \(n\), and 2-adic linear forms in logarithms bound \(b\) in terms of
\(a\log n\). Neither is used, verified or made effective here. The
verifier checks Proposition 7 on 15,449 runs of length at least six in the
first 640 digits of \(h3^{-n}\), \(n<320\), for five values of \(h\); the
longest run there has length 17.

## 6. Certified cancellation

**Certified.** The table lists enclosures for \(\log_2|S_t(h;L)|\),
computed from (3.1). The fourth column is the bit length of \(\#G_t\). The
last column is an upper bound for
\(\log_2|S_t|+\tfrac12\log_2\#G_t\), the excess over the root mean square
of Lemma 5.

| \(t\) | \(h\) | \(L\) | bits of \(\#G_t\) | \(\log_2\lvert S_t\rvert\) | \(\log_2\lvert S_t\rvert+t/2\) | excess over RMS |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 1 | 1 | 55 | \([-27.81,\ -27.69]\) | \([4.19,\ 4.31]\) | \(-0.4\) |
| 64 | 3 | 1 | 55 | \([-28.25,\ -28.12]\) | \([3.75,\ 3.88]\) | \(-0.9\) |
| 64 | 5 | 1 | 55 | \([-26.62,\ -26.50]\) | \([5.38,\ 5.50]\) | \(0.8\) |
| 64 | 7 | 1 | 55 | \([-30.44,\ -30.31]\) | \([1.56,\ 1.69]\) | \(-3.1\) |
| 128 | 1 | 1 | 115 | \([-65.62,\ -65.50]\) | \([-1.62,\ -1.50]\) | \(-8.4\) |
| 128 | 3 | 1 | 115 | \([-64.31,\ -64.19]\) | \([-0.31,\ -0.19]\) | \(-7.1\) |
| 128 | 5 | 1 | 115 | \([-63.62,\ -63.50]\) | \([0.38,\ 0.50]\) | \(-6.4\) |
| 128 | 7 | 1 | 115 | \([-60.88,\ -60.75]\) | \([3.12,\ 3.25]\) | \(-3.7\) |
| 256 | 1 | 1 | 235 | \([-121.94,\ -121.81]\) | \([6.06,\ 6.19]\) | \(-4.6\) |
| 256 | 3 | 1 | 235 | \([-124.44,\ -124.31]\) | \([3.56,\ 3.69]\) | \(-7.1\) |
| 256 | 5 | 1 | 235 | \([-123.31,\ -123.19]\) | \([4.69,\ 4.81]\) | \(-6.0\) |
| 256 | 7 | 1 | 235 | \([-126.12,\ -126.00]\) | \([1.88,\ 2.00]\) | \(-8.8\) |
| 512 | 1 | 1 | 477 | \([-249.62,\ -249.50]\) | \([6.38,\ 6.50]\) | \(-11.4\) |
| 512 | 3 | 1 | 477 | \([-251.00,\ -250.88]\) | \([5.00,\ 5.12]\) | \(-12.8\) |
| 512 | 5 | 1 | 477 | \([-253.50,\ -253.38]\) | \([2.50,\ 2.62]\) | \(-15.3\) |
| 512 | 7 | 1 | 477 | \([-252.62,\ -252.50]\) | \([3.38,\ 3.50]\) | \(-14.4\) |
| 1024 | 1 | 1 | 962 | \([-514.19,\ -514.06]\) | \([-2.19,\ -2.06]\) | \(-33.6\) |
| 1024 | 3 | 1 | 962 | \([-516.19,\ -516.06]\) | \([-4.19,\ -4.06]\) | \(-35.6\) |
| 1024 | 5 | 1 | 962 | \([-509.50,\ -509.38]\) | \([2.50,\ 2.62]\) | \(-28.9\) |
| 1024 | 7 | 1 | 962 | \([-511.12,\ -511.00]\) | \([0.88,\ 1.00]\) | \(-30.5\) |
| 2048 | 1 | 1 | 1933 | \([-1014.25,\ -1014.12]\) | \([9.75,\ 9.88]\) | \(-47.9\) |
| 2048 | 3 | 1 | 1933 | \([-1015.75,\ -1015.62]\) | \([8.25,\ 8.38]\) | \(-49.4\) |
| 2048 | 5 | 1 | 1933 | \([-1011.00,\ -1010.88]\) | \([13.00,\ 13.12]\) | \(-44.7\) |
| 2048 | 7 | 1 | 1933 | \([-1014.94,\ -1014.81]\) | \([9.06,\ 9.19]\) | \(-48.6\) |
| 1024 | 1 | 2 | 962 | \([-513.94,\ -513.81]\) | \([-1.94,\ -1.81]\) | \(-33.3\) |
| 1024 | 1 | 4 | 962 | \([-513.94,\ -513.81]\) | \([-1.94,\ -1.81]\) | \(-33.3\) |
| 1024 | 1 | 16 | 962 | \([-507.81,\ -507.69]\) | \([4.19,\ 4.31]\) | \(-27.2\) |
| 1024 | 9 | 1 | 962 | \([-513.12,\ -513.00]\) | \([-1.12,\ -1.00]\) | \(-32.5\) |
| 1024 | 27 | 1 | 962 | \([-514.00,\ -513.88]\) | \([-2.00,\ -1.88]\) | \(-33.4\) |
| 1024 | 65537 | 1 | 962 | \([-505.00,\ -504.88]\) | \([7.00,\ 7.12]\) | \(-24.4\) |

Every value lies between \(2^{-t/2-5}\) and \(2^{-t/2+14}\). The
coefficients are far below \((\#G_t)^{-1/2}\), by a factor near \(2^{-47}\)
at \(t=2048\). No explanation of this size is offered, and the data do not
decide whether the exponent is exactly \(1/2\).

*Method.* Values are complex fixed-point numbers with
\(p=\lfloor t/2\rfloor+160\) fractional bits. Each phase is seeded from a
sine and cosine computed by Taylor series with Machin's \(\pi\), with a
proved error below \(2^{-p}\), then squared at most 32 times by part 3 of
Lemma 3, the error bound doubling each time, and seeded again. The error
\(\varepsilon_s(k)\) of \(\Psi_s(k)\), in units of \(2^{-p}\), is carried as
an exact integer through
\[
 \varepsilon_s(k)\le\varepsilon_{s-1}(k)+\varepsilon_{s-1}(k-1)
   +e_\omega\bigl(Z_{s-1}(k-1)+\lceil\varepsilon_{s-1}(k-1)2^{-p}\rceil+1\bigr)+2,
\]
where \(Z\) is the exact count and \(e_\omega\) the phase error. Logarithms
are reported in sixteenths of a bit from bit lengths of sixteenth powers.
The recursion is compared with direct sums over all survivors at lengths
10 and 14, and the identities of Section 2 are checked on every survivor
through length 20.

**Exhaustive.** Survivors through length 26, with the parity of the image
\(v_w\) and the least and greatest class of \(v_w\) modulo 16:

| \(t\) | survivors | odd image | least class mod 16 | greatest class mod 16 |
|---:|---:|---:|---:|---:|
| 8 | 19 | 12 | 0 | 3 |
| 12 | 226 | 117 | 9 | 19 |
| 16 | 2114 | 1076 | 115 | 157 |
| 20 | 27328 | 13651 | 1668 | 1766 |
| 24 | 286581 | 143400 | 17754 | 18068 |
| 25 | 573162 | 286392 | 35544 | 36007 |
| 26 | 1037374 | 518245 | 64535 | 65094 |

## 7. Fairness of the next parities

The Erdős–Turán inequality is used in the following weak form. For points
\(x_1,\dots,x_N\) in \([0,1)\) with coefficients
\(S_h=N^{-1}\sum_ne(hx_n)\), every interval \(I\subset[0,1)\) and every
\(m\ge1\),
\[
 \left|\frac{\#\{n:x_n\in I\}}N-|I|\right|
 \le\frac6{m+1}+6\sum_{h=1}^m\frac{|S_h|}h .                    \tag{7.1}
\]
This is implied by Theorem 2.5 of Chapter 2 of Kuipers and Niederreiter,
*Uniform Distribution of Sequences*, whose second term carries the smaller
weights \((4/\pi)(1/h-1/(m+1))\). It is external and not rechecked here.

**Certified, given (7.1).** For the listed \(t\), \(L\) and \(m\), every
coefficient \(S_t(h;L)\), \(1\le h\le m\), is below the stated power of
two. Within every class \(G_{t,k}\) in the stated range of \(k\), every
class coefficient \(F_{t,k}(h;L)/\#G_{t,k}\) is below \(2^{-40}\); the
remaining classes carry the stated tiny share of \(G_t\). By Lemma 2 and
(7.1), each of the \(2^L\) continuations \(u\) has

\[
 \left|\frac{\#\{w\in G_t:u(w)=u\}}{\#G_t}-2^{-L}\right|\le\text{bound}.
\]

| \(t\) | \(L\) | \(m\) | all \(\lvert S_t(h;L)\rvert\) below | classes \(k\) used | excluded share below | bound |
|---:|---:|---:|---:|---:|---:|---:|
| 400 | 1 | 16383 | \(2^{-184}\) | 253 to 384 | \(2^{-281}\) | \(6/16384 + 2^{-33} + 2^{-281}\) |
| 400 | 4 | 16383 | \(2^{-183}\) | 253 to 384 | \(2^{-281}\) | \(6/16384 + 2^{-33} + 2^{-281}\) |
| 400 | 8 | 16383 | \(2^{-183}\) | 253 to 384 | \(2^{-281}\) | \(6/16384 + 2^{-33} + 2^{-281}\) |
| 1000 | 1 | 4095 | \(2^{-481}\) | 631 to 988 | \(2^{-853}\) | \(6/4096 + 2^{-33} + 2^{-853}\) |
| 1000 | 4 | 4095 | \(2^{-481}\) | 631 to 988 | \(2^{-853}\) | \(6/4096 + 2^{-33} + 2^{-853}\) |

For \(L=1\) this bounds the parity bias of \(T^t(N_w)\) over survivors.
These sets of survivors have about \(2^{370}\) and \(2^{938}\) elements
and cannot be enumerated.

## 8. Starts that survive beyond the horizon

Let \(M(t,L)\) be the number of integers \(0\le N<2^t\) whose parity word
of length \(t+L\) lies in \(G_{t+L}\). These are the least starts of
survivor classes modulo \(2^t\) that keep surviving for \(L\) further
steps. The residue sieve gives only \(M(t,L)\le\#G_t\). If survivor
classes modulo \(2^{t+L}\) were equidistributed in \([0,2^{t+L})\) one
would expect \(\#G_{t+L}/2^L\).

**Proposition 8.** Let \(t,L,m\ge1\), \(\eta\ge0\), and let \(K\) be a set
of values of \(k\) such that \(|F_{t,k}(h;L)|\le\eta\,\#G_{t,k}\) for all
\(k\in K\) and \(1\le h\le m\). Put
\(\delta=6/(m+1)+6(1+\ln m)\eta\). Then, given (7.1),
\[
 \left|M(t,L)-\frac{\#G_{t+L}}{2^L}\right|
 \le\delta\,\#G_{t+L}+\sum_{k\notin K}\#G_{t,k}.
\]

*Proof.* For \(w\in G_{t,k}\) the word \(wu\) survives exactly when \(u\)
lies in a set \(A_k\) depending on \(k\) only, and
\(\sum_k\#G_{t,k}|A_k|=\#G_{t+L}\). For \(k\in K\) and each \(u\), Lemma 2
and (7.1) give
\(|\#\{w\in G_{t,k}:u(w)=u\}-\#G_{t,k}2^{-L}|\le\delta\,\#G_{t,k}\). Sum
over \(u\in A_k\) and over \(k\in K\). For \(k\notin K\) both the count and
its predicted value lie between zero and \(\#G_{t,k}\). \(\square\)

**Certified, given (7.1).** With the data of Section 7,

\[
 \left|\frac{M(t,L)\,2^L}{\#G_{t+L}}-1\right|\le\text{relative bound},
\]

and the main term is the listed fraction of the sieve bound \(\#G_t\):

| \(t\) | \(L\) | \(\#G_{t+L}/(2^L\#G_t)\), parts per million, rounded down | relative bound |
|---:|---:|---:|---:|
| 400 | 1 | 919085 | \(12/16384 + 2^{-32} + 2^{-281}\) |
| 400 | 4 | 871890 | \(96/16384 + 2^{-29} + 2^{-281}\) |
| 400 | 8 | 738632 | \(1536/16384 + 2^{-25} + 2^{-280}\) |
| 1000 | 1 | 960699 | \(12/4096 + 2^{-32} + 2^{-853}\) |
| 1000 | 4 | 855228 | \(96/4096 + 2^{-29} + 2^{-853}\) |

So, for instance, the number of starts below \(2^{400}\) whose first 408
parities form a coefficient survivor is known to within ten percent: it is
\(0.7386\) times the number of survivor classes modulo \(2^{400}\), up to
a relative error of \(0.094\). These are statements about least
representatives that no residue sieve sees.

## 9. Decay on average over lengths

The cancellation produced by the last \(\log_2t\) steps can be captured
without any digit information. Parseval controls a short suffix sum at
almost every frequency, and the frequencies that actually occur,
\(h3^{-k}\) modulo a power of two, are pairwise distinct. This proves decay
for almost every length. It is written mathematics; the verifier checks the
identities and inequalities it uses on a finite range and evaluates the
final bounds exactly.

Write \(k_{\min}(s)\) for the least \(k\) with \(3^k>2^s\), and
\(\beta=\log_23\).

**Lemma 9.**

1. For \(w'\in\{0,1\}^{t'}\) with \(k'\) ones and \(u\in\{0,1\}^\ell\),
   \(X_{w'u}=X_{w'}+2^{t'}3^{-k'}X_u\).
2. For \(A\subset\{0,1\}^\ell\) and \(L\ge1\) put
   \(\Phi_A(g)=\sum_{u\in A}e(gX_u/2^{\ell+L})\). Then
   \(\sum_{g\bmod2^{\ell+L}}|\Phi_A(g)|^2=2^{\ell+L}|A|\).
3. If \(3^k>2^s\) then \(\#G_{s,k}\ge\binom sk/s\).
4. \(\#G_{t+r}\ge\#G_t\,\#G_r\).
5. \(\binom s{k+1}\le\tfrac35\binom sk\) for \(k\ge k_{\min}(s)\), and
   \(k_{\min}\) takes each value at most twice.

*Proof.* Part 1 is the definition, since the \(i\)-th one of \(u\) is one
number \(k'+i\) of \(w'u\) at position \(t'\) plus its position in \(u\).
For part 2 the residues \(X_u\bmod2^{\ell+L}=N_{u0^L}\) are distinct, and
Parseval applies. For part 3 let \(H_i=k_i\beta-i\) be the height of a
word with \(k\) ones, so \(H_s>0\) and no \(H_i\) with \(i\ge1\) vanishes.
Rotate the word to start after the last index \(i^*<s\) at which
\(H_i\) is least. Every partial height of the rotation is positive, so each
rotation class contains a survivor, and a class has at most \(s\) words.
Part 4 holds because the concatenation of two survivors is a survivor. For
part 5, \(k\beta>s\) gives \((s-k)/(k+1)<\beta-1<3/5\), and
\(k_{\min}(s)=\lfloor s/\beta\rfloor+1\) with \(1<\beta<2\). \(\square\)

**Theorem 10.** Let \(h\) be odd, \(L\ge1\), \(T\ge16\),
\(\ell=\lceil\log_2T\rceil+2\) and \(J=\lceil4.1\log_2T\rceil+8\). Then
\[
 \sum_{t=T}^{2T-1}|S_t(h;L)|^2
 \le2(J+1)\Bigl(\frac{\ell(\ell+3)}2+1\Bigr)\frac{2^{\ell+L}}{\#G_\ell}+1 .
\]
Since \(2^\ell<8T\) and \(\#G_\ell\ge\binom\ell{k_{\min}(\ell)}/\ell\), the
mean of \(|S_t(h;L)|^2\) over \(T\le t<2T\) is at most
\(T^{-\gamma+o(1)}\), with \(\gamma\approx0.950\).

*Proof.* Fix \(t\in[T,2T)\) and put \(t'=t-\ell\ge1\). For \(w'\in
G_{t',k'}\) the suffixes \(u\) with \(w'u\in G_t\) form a set
\(A(t',k')\) that depends only on \(\eta=k'\beta-t'>0\): the condition is
\(\eta>j-m\beta\) for every prefix of \(u\) of length \(j\) with \(m\) ones.
There are \(\ell(\ell+3)/2\) such thresholds, so the family
\(\mathcal A_\ell\) of all sets that occur has at most
\(\ell(\ell+3)/2+1\) members, and each contains \(G_\ell\). By part 1 of
Lemma 9 and Lemma 3,
\[
 F_t(h;L)=\sum_{k'}\Phi_{A(t',k')}(g_{k'})\,F_{t',k'}(h;L+\ell),
 \qquad g_{k'}=h3^{-k'}\bmod2^{\ell+L}.
\]
Let \(p_t(k')=\#G_{t',k'}\,|A(t',k')|/\#G_t\), a probability vector, and
\(\rho^*(g)=\max_{A\in\mathcal A_\ell}|\Phi_A(g)|/|A|\le1\). Bounding
\(|F_{t',k'}|\) by \(\#G_{t',k'}\) and using Jensen,
\[
 |S_t(h;L)|^2\le\sum_{k'}p_t(k')\,\rho^*(g_{k'})^2 .
\]
By part 2 of Lemma 9,
\(\sum_g\rho^*(g)^2\le\sum_{A\in\mathcal A_\ell}2^{\ell+L}/|A|
 \le|\mathcal A_\ell|\,2^{\ell+L}/\#G_\ell\).

Classes far above the lowest carry little mass. By parts 3 and 5,
\(\#G_{t',k'}\le\binom{t'}{k'}\le(3/5)^{k'-k_{\min}(t')}
 \binom{t'}{k_{\min}(t')}\) and
\(\#G_t\ge\#G_{t',k_{\min}(t')}\ge\binom{t'}{k_{\min}(t')}/t'\), so
\(p_t(k')\le t'2^\ell(3/5)^{k'-k_{\min}(t')}\). Summing over
\(k'>k_{\min}(t')+J\) and over the \(T\) values of \(t\) gives at most
\(40T^3(3/5)^{J+1}\le1\) by the choice of \(J\).

For the remaining classes, \(k_{\min}(t-\ell)\in[k'-J,k']\) holds for at
most \(2(J+1)\) values of \(t\), by part 5. Only \(k'\le t'\) carry mass,
since \(p_t(k')=0\) for \(k'>t'\), and \(t'\le2T-1-\ell<2T\), so the part
of a window \([k_{\min}(t'),k_{\min}(t')+J]\) beyond \(2T\) contributes
nothing. Hence
\[
 \sum_{t=T}^{2T-1}|S_t(h;L)|^2\le2(J+1)\sum_{k'<2T}\rho^*(g_{k'})^2+1 .
\]
The order of \(3\) modulo \(2^{\ell+L}\) is \(2^{\ell+L-2}\ge2T\), and
\(h\) is odd, so the residues \(g_{k'}\), \(k'<2T\), are distinct. The sum
over \(k'\) is therefore at most \(\sum_g\rho^*(g)^2\). \(\square\)

**Corollary 11.** Let \(P_t\) be the proportion of \(w\in G_t\) for which
\(T^t(N_w)\) is odd. Let \(T\ge64\), \(r=\lfloor\tfrac12\log_2T\rfloor-1\),
and let \(M_T\) be the bound of Theorem 10 with \(L=1\), divided by \(T\).
Then
\[
 \frac1T\sum_{t=T}^{2T-1}\Bigl(P_t-\frac12\Bigr)^2
 \le\frac{12}{(\#G_r)^2}+2(1+\ln T)^2M_T+T^{-2}.
\]
In particular the mean square of the parity bias over \(T\le t<2T\) is at
most \(T^{-\gamma+o(1)}\), and for every \(\varepsilon>0\) all but
\(O(T^{1-\gamma+2\varepsilon+o(1)})\) lengths in that range have bias at
most \(T^{-\varepsilon}\).

*Proof.* Let \(f=1_{[1/2,1)}-\tfrac12\) on \(\mathbf R/\mathbf Z\). By
Lemma 2, \(P_t-\tfrac12\) is the mean of \(f(y_w)\) with \(L=1\). Only odd
frequencies occur in \(f\), with \(|\hat f(h)|=1/(\pi|h|)\). Let
\(\delta=2^{-r-1}\le1/8\) and let \(K\) be the triangular density
supported on \([-\delta,\delta]\), so
\(0\le\hat K(h)\le\min(1,(\pi h\delta)^{-2})\). The functions \(f\) and
\(f*K\) agree at distance at least \(\delta\) from \(0\) and \(1/2\) and
differ by at most one elsewhere. Now
\(y_w=N_w/2^{t+1}+\tfrac12[T^t(N_w)\text{ odd}]\) is within \(\delta\) of
\(\{0,\tfrac12\}\) only if \(N_w<2^{t-r}\) or \(N_w>2^t-2^{t-r}\). In both
cases \(w\) is determined by its prefix of length \(t-r\), a survivor, so
at most \(2\#G_{t-r}\) words qualify, a proportion at most \(2/\#G_r\) by
part 4 of Lemma 9. Expanding \(f*K\) in its absolutely convergent Fourier
series, with \(H=T\),
\[
 \Bigl|P_t-\frac12\Bigr|\le\frac2{\#G_r}
 +\frac2\pi\sum_{\substack{1\le h\le H\\ h\ \mathrm{odd}}}\frac{|S_t(h;1)|}h
 +\frac1{\pi^3\delta^2H^2}.
\]
Square, use \((a+b+c)^2\le3(a^2+b^2+c^2)\) and Cauchy–Schwarz in \(h\),
average over \(t\) with Theorem 10, and note \(\delta^2H^2\ge T\).
\(\square\)

**Certified evaluations.** Exact values of the right sides at
\(T=2^j\), reported as powers of two:

| \(T\) | \(\ell\) | bits of \(\#G_\ell\) | mean of \(\lvert S_t(h;1)\rvert^2\) below | mean of \((P_t-\tfrac12)^2\) below |
|---:|---:|---:|---:|---:|
| \(2^{60}\) | 62 | 53 | \(2^{-28}\) | \(2^{-13}\) |
| \(2^{100}\) | 102 | 90 | \(2^{-62}\) | \(2^{-45}\) |
| \(2^{200}\) | 202 | 184 | \(2^{-153}\) | \(2^{-134}\) |
| \(2^{400}\) | 402 | 373 | \(2^{-339}\) | \(2^{-318}\) |

The bounds are vacuous in the range reached by the computations of
Section 6 and begin to bite near \(T=2^{50}\). The two kinds of evidence
are complementary: certified values far below these bounds at lengths up
to 2048, and a theorem for almost every very large length. With weights
\(\zeta^k\) on the classes the same proof gives the joint law of \(k\)
modulo a power of two and \(y_w\), hence every fixed number of
continuation steps; that extension is not written out.

## 10. Conjecture, and what a proof would need

**Conjecture.** For every fixed \(h\ge1\) and \(L\ge1\) there are \(C\) and
\(c>0\) with \(|S_t(h;L)|\le C2^{-ct}\) for all \(t\). The certified data
suggest that \(c\) can be taken near \(1/2\). Theorem 10 gives a power of
\(t\) on average and says nothing about an individual length.

By Proposition 8, such a bound, uniform over the classes that carry almost
all survivors and over \(h\le t2^L\) with \(L=\lfloor c't\rfloor\) and
\(c'<c\), would give
\(M(t,L)\le(1+o(1))\,\#G_{t+L}/2^L\), which is smaller than the sieve
bound \(\#G_t\) by a factor \(2^{-(1-\gamma)c't+o(t)}\). That would be a
power saving beyond the horizon exponent for the number of starts below
\(X\) with no descent through time \((1+c')\log_2X\).

A proof of an exponential rate along the lines of Sections 4 and 5 would
need two things.

1. A lower bound, uniform in \(t\), for the probability under the survivor
   measure that an odd site sits at a digit change. The survivor measure
   is a nearest-neighbour Gibbs measure in the site index, and conditional
   on its neighbours a site is uniform on an interval, so local estimates
   are available. This part looks routine but is not written.
2. Control of long digit runs of \(h3^{-n}\) along the corridor. This is a
   Diophantine statement about 2-adic approximations of powers of three.
   Some such input is needed by this method, because a run that covers a
   stretch of the corridor removes every gain there. A qualitative
   statement for all large \(t\) should follow from Ridout's theorem, and
   an effective but very slow rate from 2-adic linear forms in logarithms.
   An exponential rate for all \(t\) is not in sight by this method.

None of this is claimed.

## 11. Limits, stated plainly

- Decay is certified at finitely many lengths and frequencies, and proved
  in mean square over lengths at a polynomial rate. No statement for every
  \(t\) is proved, and no exponential rate.
- Even the conjecture would not prove Collatz. A set of \(2^{\gamma t}\)
  points cannot be equidistributed at scales below \(2^{-\gamma t}\), so no
  Fourier estimate controls more than about \(\gamma t\) continuation bits,
  while the density heuristic needs about \(\gamma t/(1-\gamma)\approx19t\)
  further steps to expect no survivor below \(2^t\). Showing that a short
  interval contains no point of a thin set is a different kind of
  statement.
- Nothing here separates \(3x+1\) from \(3x-1\): the coefficients are
  complex conjugates. The earlier limits therefore still apply.
- The results concern populations of least representatives. No individual
  trajectory is controlled, and no cycle or divergent trajectory is
  excluded.

## 12. Reproduction

```sh
cargo run --release --locked --bin verify-survivor-binary-continuation
```

The run takes about twelve minutes on sixteen cores. It writes
`results/survivor-binary-continuation/finite-checks.json` and
`verification.json`. The output contains integers and strings only and is
deterministic apart from the timestamp. There is no Python in this
milestone.
