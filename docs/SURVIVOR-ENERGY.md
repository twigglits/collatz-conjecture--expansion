# Collision and largest-residue bounds at linear depths

**Written argument, 12 December 2026.** The only deep input is the
\(p\)-adic subspace theorem. The threshold is ineffective. The kernel
checks the one-bit polynomial, a carry identity and numerical constants.
The finite Rust replay covers both the block estimates and their assembly.
No independent review or priority is claimed.

## 1. What this gives

Use the definitions of [the collision criterion, §1](SURVIVOR-COLLISION-CRITERION.md#1-setting).
Write \(\beta=\log_2 3,\ \alpha=1/\beta,\ \gamma=H_2(\alpha)\).
A survivor of length \(t\) is a parity word satisfying
\(3^{k_i}>2^i\) at every nonempty prefix, where \(k_i\) is the number
of ones so far. Let \(G_{t,k}\) be the survivors of final weight \(k\).
The least nonnegative representative is \(N_w<2^t\) and its image
after these steps is \(v_w=T^t N_w\).

Choose \(w\) uniformly in \(G_{t,k}\), where \(k=\alpha t+o(t)\) and
the class is nonempty. Take \(L\) proportional to \(t\), bounded below
by any fixed positive fraction. Either of the following statistics
can be used for \(V\).

* The residue \(v_w\bmod 2^L\), equivalently the next \(L\) parities
  of this particular start.
* The **highest** \(L\) bits of \(N_w\).

**Theorem 1.** For every fixed even integer \(q\ge4\), let
\[
 d_4=0.979,\qquad d_6=0.990,\qquad
 d_q=1-\frac1{18q}\quad(q\ge8).
\]
For all sufficiently large \(t\) we have
\[
 \begin{aligned}
 \sum_r \Pr(V=r)^2 &\le 2^{-d_q L}
                            &&\text{if } (q/2)L\le t,\\
 \max_r\Pr(V=r) &\le 2^{-d_q L}
                            &&\text{if } qL\le t.             \tag{1}
 \end{aligned}
\]
For example, at \(L=\lfloor t/2\rfloor\) the first inequality gives
\[
        C_{t,k}(L)\le |G_{t,k}|^2\,2^{-0.979L}.
\]
This crosses the dimension \(\gamma=0.9499555\ldots\) in the
second-moment criterion. It still allows an exponential factor compared
with the random value. Neither relative uniformity nor (4.2) of that
note follows.

**Theorem 2.** Let \(M(t,L)\) count starts below \(2^t\) surviving
through \(t+L\). For fixed \(q\) as above and proportional \(L\),
\[
 \begin{array}{ll}
 M(t,L)\le 2^{\gamma t-(d_q-\gamma)L/2}
          &\text{if }(q/2)L\le t,\\
 M(t,L)\le 2^{\gamma(t+L)-d_q L}
          &\text{if }(q-1)L\le t.                            \tag{2}
 \end{array}
\]
The threshold again depends on \(q\) and the positive lower bound
on \(L/t\). In the second range the density prediction is
\(2^{\gamma(t+L)-L+O(\log t)}\). For a fixed ratio at most \(1/7\)
choose the largest even \(q\le1+t/L\). The upper bound then exceeds
the predicted exponent by at most \(L^2/(18(t-L))+O(\log t)\).
At \(L=t/2\) the [three-block bound](THREE-BLOCK-SURVIVORS.md) is
stronger for the count, while (1) also controls the raw collisions.

Related work includes the fixed-place separation and signed relations
in [lyapunov_weaver, rStation paper 30, §11](https://rstation.ai/problems/collatz/papers/30)
and [paper 28, §§7.3–7.10](https://rstation.ai/problems/collatz/papers/28).
The latter reports entropy gains and maximum-atom estimates on suitable
bands for fixed-total geometric words. The estimates here use that
separation idea with a weighted parity calculation at each individual bit.
The explicit \(d_q\) and the two statistics in (1) are derived below
without assuming any result from those papers.

## 2. Cutting the word and retaining all carries

Set \(m=2^L\). Write \(c_W=\sum_{j<b} 2^{i_j}3^{b-j-1}\) for a
block of weight \(b\) with its ones at \(i_0<\cdots<i_{b-1}\) counted
from zero. For either \(H=t\) or \(H=t+L\) form
\[
       X=[-c_w/3^k]_{2^H},\qquad V'=\lfloor X/2^{H-L}\rfloor.
\]
Brackets are least residues. For \(H=t\) this is the high digit of
\(N_w\). For \(H=t+L\), the affine formula gives
\(v_w\equiv-3^k V'\pmod m\). This permutation of residues has no effect
on either quantity in (1).

Choose \(N=q/2\) for the collision count or \(N=q\) for the maximum.
Take an initial word of length \(s=t-NL\), followed by \(N\) consecutive
blocks of length \(L\). Freeze the initial word for the moment.
Fix the weight of each block. A block starting at position \(i\) and
ending at cumulative weight \(k'\) contributes \(2^i u\) to \(X\) modulo
\(2^H\), where
\[
          P=3^{k'},\quad R=2^{H-i},\quad
          u=[-c_W/P]_R,\qquad r=\lfloor u/(R/m)\rfloor .      \tag{3}
\]
Thus \(P\ge m,\ R\ge m\). All the variable blocks are independent as
counting sets since the prior weights fix their prefix tests. The high
digit \(V'\) is the sum of the digits \(r\) modulo \(m\), translated by
the frozen initial contribution and by one of at most \(N+1\) possible
carries. Ignoring the dependence of this last carry costs at most
\(N+1\) in any counting norm by the triangle inequality.

Partition a block further at its lowest prefix height \(\beta j-i'\),
where \(i'\) is the prefix length within this block and \(j\) its
weight. Include the empty prefix. Fix the cut length \(l\) and weight
\(a\) there. Put
\[
     b=|W|_1,\qquad \sigma=\beta(b-a)-(L-l)\ge0.
\]
For a one at position \(i_j\) the prefix before it gives
\(2^{i_j}/3^j\le 2^l/3^a\). Hence
\[
                   0\le c_W\le Lm\,2^\sigma .               \tag{4}
\]
This local estimate is useful even if much of the height gained in
a previous block has been lost. Fixing all these marks costs a
polynomial factor since \(N\) is fixed.

## 3. A weighted estimate for one block

On \(\mathbb Z/m\) let \(f(r)\) count the allowed block words giving
digit \(r\). For even \(q\), write
\[
  \mathcal E_q(f)=\frac1m\sum_{\xi\bmod m}|\widehat f(\xi)|^q,\qquad
  \widehat f(\xi)=\sum_r f(r)e^{2\pi i r\xi/m}.
\]
By orthogonality this counts ordered \(q\)-tuples with the first half
of their digits summing to the same residue as the second half.

For any such tuple take the signed difference \(\Delta\) of its
offsets \(c_W\), and the same signed difference of its values \(u\)
from (3). Subtract a multiple of \(R\) from the latter according to
the equality of the two high-digit sums modulo \(m\). The remaining
integer \(v\) is a signed difference of low remainders, so
\[
       |v|<qR/m,\qquad \Delta+Pv\equiv0\pmod R .
\]
Distinct values of \(\Delta\) in these tuples are separated by
\(m^{1-o(1)}\). Indeed for two tuples take
\(Y=P(v-v')\), \(Z=Y+\Delta-\Delta'\). If either coordinate vanishes,
the nonzero offset difference has size at least \(m\). Otherwise the
product of the forms \(Y,Z-Y\) at infinity and \(Y,Z\) at 2 and 3 is
at most \(2q|\Delta-\Delta'|/m\). The height is at most a fixed power
of \(m\), since \(L\) is proportional to \(t\).
The [subspace argument in §2 of the three-block note](THREE-BLOCK-SURVIVORS.md#2-how-many-words-can-give-one-high-digit)
now applies verbatim, using the
[\(p\)-adic subspace theorem](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6).
Consequently (4) allows at most \(2^{\sigma+o(L)}\) possible signed
offsets. Only separation on the real line is being used.

For a fixed \(\Delta\), reduce its equation modulo \(m\). Every
\(c_W\equiv-3^b N_W\bmod m\), with \(b\) fixed. Thus there is a
prescribed signed sum of the \(q\) least block representatives \(N_W\)
modulo \(m\). Read these numbers from low to high. Given all bits
already read, the next bit of this equation fixes the parity of
the \(q\) next bits taken together, since all coefficients are odd.
The same is true for their next **parities under the shortcut map**.
For a single input these are a permutation of the two next bits
depending on the earlier prefix by the parity-residue bijection.

For \(z>1\) set
\[
 B_q(z)=\tfrac12\big((1+z)^q+(1-z)^q\big),\qquad
 U_q(z)=\max\{B_q(z), B_q(z3^{1/q})/2\}.
\]
With each one weighted by \(z\), the total weight allowed at the next
bit is at most \(B_q(z)\), the larger of the even and odd binomial
sums. This works for every past. For the \(l\) bits before the cut
use \(z\), for the others \(u_*=z3^{1/q}\). Iterating and using the
prescribed weights, the tuple count at fixed \(\Delta\) is at most
\[
  z^{-qa}u_*^{-q(b-a)} B_q(z)^l B_q(u_*)^{L-l}.
\]
Multiplying by the bound on the number of \(\Delta\)'s cancels
\(3^{b-a}\) from \(2^\sigma\). We obtain
\[
           \mathcal E_q(f)
             \le 2^{o(L)} z^{-qb} U_q(z)^L.                 \tag{5}
\]

## 4. Combining the blocks

Let \(F_{t,k}\) be the histogram of \(V'\) on \(G_{t,k}\).
Write \(p=2\) for collisions and \(p=1\) for the pointwise estimate,
so \(pN=q\). Use the quantity
\(A_2(F)=\sum_r F(r)^2\) or \(A_1(F)=\max_r F(r)\), respectively.
For the unshifted convolution of the \(N\) block histograms, Plancherel
or Fourier inversion followed by Hölder gives
\[
 A_p(f_1*\cdots*f_N)
       \le\prod_{i=1}^N \mathcal E_q(f_i)^{1/N}.
\]
In each case \(A_p^{1/p}\) is a norm. Sum in this norm over the possible
carries, the marks and the frozen initial words. For \(1<z<z_0\), where
\(z_0=\alpha/(1-\alpha)\), initial words of length \(s\) have
\[
   \sum_{w\in G_s} z^{|w|_1}
       \le (1+z_0)^s(z/z_0)^{\alpha s}=2^{\gamma s}z^{\alpha s}.
\]
This includes \(s=0\) with the empty word. Thus (5) yields the
unnormalized bound at **every** weight
\[
  A_p(F_{t,k}) \le
    2^{p\gamma t-D_q(z)L+o(L)} z^{-p(k-\alpha t)},\qquad
  D_q(z)=q(\gamma+\alpha\log_2 z)-\log_2 U_q(z).              \tag{6}
\]
All polynomial costs have been included in \(2^{o(L)}\).

Section 5 gives \(z\) with \(\sqrt{z_0}<z<z_0\) and
\(D_q(z)>d_q\). For \(k=\alpha t+o(t)\) the class size is
\(2^{\gamma t+o(t)}\) by the
[ballot bounds](SURVIVOR-BALLOT-BOUNDS.md) and the binomial entropy
estimate. This proves (1), including the strict margin needed to absorb
the unspecified losses.

For the first inequality of (2) take \(H=t+L\). The number of possible
continuation words at weight \(k\) is at most
\(2^{\gamma L}z_0^{k-\alpha t}\), by weighting each one by \(z_0\)
and requiring the final total to exceed \(\alpha(t+L)\).
Apply Cauchy–Schwarz with the collision bound in (6) and sum in \(k\).
The remaining geometric ratio is \(\sqrt{z_0}/z<1\). For the second
inequality apply the pointwise bound in (6) to words of **length
\(t+L\)** with \(H=t+L\) and require their top \(L\) bits to vanish.
Sum over their weights. The strict margin again absorbs all losses.
The same proof applies when a different top digit is prescribed.

## 5. Checking the numerical rates

For \(q=4,6\), use the following rational entries. The four middle
columns give \(z,u,c,r\) **multiplied by \(10^6\)**.

| \(q\) | \(z\) | \(u\) | \(c\) | \(r\) | \(1000(1-d_q)\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 1444600 | 1901201 | 17876300 | 1014630 | 21 |
| 6 | 1556500 | 1869259 | 139603000 | 1006600 | 10 |

We have \(1.70<z_0<1.71\), \(\alpha<359/569\).
The function \(H_2(x)+x\log_2 z\) decreases on
\([\alpha,359/569]\). The integer checks establish \(u^q\ge3z^q\),
\(c\ge B_q(z),B_q(u)/2\), \(r^{1000}<2^{1000(1-d_q)}\), and
\[
 (2c)^{569}(359^{359}210^{210})^q
       <r^{569}(569^{569}z^{359})^q .
\]
It follows that \(D_q(z)>1-\log_2 r>d_q\).

For \(q\ge8\) take \(z=z_0\,3^{-1/(2q)}\). Both \(z\) and
\(u_*=z_0\,3^{1/(2q)}\) lie between \(\sqrt{z_0}\) and \(13/7\).
For \(\phi(v)=\log_2(1+2^v)\), \(v_0=\log_2 z_0\), we have
\(\phi'(v_0)=\alpha\), \(\phi(v_0)-\alpha v_0=\gamma\) and
\(0\le\phi''\le(\log_e 2)/4\).
Use Taylor's inequality at \(v_0\pm\beta/(2q)\). The extra 1
subtracted in \(\log_2(B_q(u_*)/2)\) exactly cancels the change
\(q\alpha(\log_2 u_*-\log_2 z)=1\).
The bias \((u_*-1)/(u_*+1)\) is at most \(0.3\). Thus
\[
  D_q(z)\ge 1-\frac{(\log_e2)\beta^2}{32q}
                         -\log_2(1+0.3^q)>1-\frac1{18q}.
\]
For the last inequality use \(0.69<\log_e2<0.694\),
\(\beta<1.585\) and \(q(0.3)^q\le8(0.3)^8\). The logarithm bounds
follow, for example, by retaining the first three terms of
\(2\sum_{i\ge0}(1/3)^{2i+1}/(2i+1)\) and bounding the tail by a
geometric series with ratio \(1/9\).

## 6. Verification and limits

[Core Lean](../lean/SurvivorEnergy.lean) checks the two weighted
parity sums for all even orders by recursion, the cancellation of
the high bins, the rational comparisons for \(q=4,6\) and integer
parts of the tail estimates. It uses no native evaluation. The
analytic argument and its applications are written mathematics.

[The Rust replay](../src/bin/survivor-energy.rs) recomputes the
constants. In 2,838 block tests at orders 4 and 6, through \(L=9\),
it counts the possible offset differences by their exact modular
test and compares the energy with the weighted bit bound. It also
checks the histogram calculations at \(N=2,3,4,6\), for
\(1\le L\le\min(9,\lfloor20/N\rfloor)\), at both digit positions.
This covers 46 runs, 1,830 nonempty weight groups and 4,067,800 starts
counted with repetition across runs. On each group it checks the total
size, the bound by the sum over carries, and the Hölder bounds for the
convolution. For \(t=20,L=5,k=13\) the direct endpoint-residue
histogram has 2,028,625 ordered collisions and largest cell 283.

~~~sh
lean lean/SurvivorEnergy.lean
cargo test --release --locked --bin survivor-energy
cargo run --release --locked --bin survivor-energy
~~~

The estimates are upper bounds at fixed proportional depths.
Taking \(q\) to infinity **with** \(t\) would require new uniformity.
Both (1) and (2) allow individual starts that survive forever. Negating
all affine offsets gives the same analysis for \(3x-1\).
