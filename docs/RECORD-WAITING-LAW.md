# The next-record waiting law in central populations

**Status, 2026-11-21: written conditional probability theorems, with
separate kernel arithmetic and exact finite checks. Collatz remains
unresolved.** The central-population theorem uses Tao's existing
mixing input and the project's written joint premise (J).
An independent-gap version uses Tao's input alone.
Neither theorem asserts that every individual record has a successor.

The [record-correction theorem](RECORD-CORRECTION-TAIL.md) controlled
where a record endpoint lies. It also supplies enough fine-scale
information to study its **next** strict descent. In the finite
central populations, the whole waiting-time distribution approaches
the classical fair-parity first-descent law with every inverse-power
rate in the depth. Infinite waits remain allowed in the actual law.

## 1. The two source laws and the waiting time

Keep the outermost-first word, canonical odd source \(N_w\), and
terminal odd value \(Y_w<2\cdot3^n\) from the preceding note.
Let \(E_n\) mean that \(Y_w\) is smaller than every earlier odd
value of its actual trajectory. Consider:

* **Central law:** positive words of length \(n\), total \(2n\),
  uniformly sampled and then conditioned on \(E_n\). This is the
  actual central integer mark among odd starts below \(2^{2n+1}\).
* **Independent-gap law:** gap probabilities \(2^{-a}\), without
  fixing their total, and then conditioned on \(E_n\). The canonical
  source cutoff varies with the word. This is not uniform sampling
  from one interval of integers.

Write \(\mu_n\) for either resulting probability law of \(Y_w\),
specifying the law when needed. Its conditioning event has positive
probability for all sufficiently large \(n\), since the preceding
argument gives a limiting mass
\[
                    q_\infty=\mathbf P(R_\infty)>2^{-17}. \tag{1}
\]
All asymptotic assertions below concern such \(n\).

For a positive odd integer \(y\), define the extended waiting time
\[
 \sigma(y)=
 \begin{cases}
 0,&y=1,\\
 \min\{t\ge1:T^t(y)<y\},&y>1\text{ and a descent occurs},\\
 \infty,&\text{otherwise},
 \end{cases}                                             \tag{2}
\]
where \(T\) is shortcut Collatz. The zero mark records arrival at one.
The infinity mark is kept throughout; no arbitrary trajectory is
declared convergent by this definition.

The comparison law has an initial odd parity and then independent
fair parities \(\varepsilon_1,\varepsilon_2,\ldots\). Put
\[
 J_t=1+\sum_{i=1}^{t-1}\varepsilon_i,\qquad
 \tau_*=\min\{t\ge1:3^{J_t}<2^t\}.                       \tag{3}
\]
Section 4 proves that \(\tau_*\) is finite almost surely with an
explicit exponential tail.

**Waiting-law theorem.** For either source law, with the dependencies
stated above, every \(A>0\) has a finite constant \(C_A\) such that
\[
 \boxed{d_{\rm TV}\bigl(\mathcal L_{\mu_n}(\sigma(Y)),\,
                                \mathcal L(\tau_*)\bigr)
                         \le C_A n^{-A}.}               \tag{4}
\]
The actual law in (4) is on \(\mathbb N_0\cup\{\infty\}\).
In particular there is \(K_A\) with
\[
       \mu_n\{\sigma(Y)>K_A\log(n+1)\}\ll_A n^{-A}.       \tag{5}
\]
These are averages over specified record populations, not assertions
for every member of those populations.

## 2. Fine-scale approximation after retaining actual records

For a law on residues modulo \(3^n\), denote its uniform lift from
depth \(m\) by an overbar, and let
\[
 \kappa_n(m)=d_{\rm TV}(\mu_n,\bar\mu_n^{\,m}).
\]
For the **central law**, Section 5 of the preceding note gives
all-orders joint mixing for coefficient records. Dividing by the
central mass \(p_n\ge1/(4n)\) costs at most \(4n\).
The mass difference between coefficient and actual records is
smaller than every inverse power of \(n\), and the actual record
mass tends to (1). Projection contracts variation. Consequently
\[
        \kappa_n(m)\ll_B n m^{-B}+n^{-B}
                         \quad(2\le m\le n).            \tag{6}
\]
The constants can be enlarged by changing the exponent in the
preceding estimates. This is where premise (J) is used.

For the **independent-gap law**, only Tao's input is needed.
First, the same integer record-margin test as in the preceding note
gives
\[
 \mathbf P(R_n\setminus E_n)
       \ll\sqrt n\,3^{(m-n)/2}+r^m,\qquad r=35/36.       \tag{7}
\]
Use the all-total record density's uniform \(L^2\) bound for the
small-endpoint set and the geometric multiplier tail for the other
event. Taking \(m=\lfloor\sqrt n\rfloor\) makes (7) smaller than
every inverse power. The actual-record density therefore has the
same all-orders finite-\(L^p\) limit \(f^R\) as the coefficient law.

The projection of \(f^R\) to depth \(m\) differs in \(L^1\) from
the finite coefficient-record density \(f_m\) by exactly the lost
mass \(\mathbf P(R_m\setminus R_\infty)=O(r^m)\).
Since \(f_m\to f^R\) at all inverse-power rates, its fine-scale
tail has those rates too. Normalizing by the actual record mass
now proves
\[
        \kappa_n(m)\ll_B m^{-B}+n^{-B}                  \tag{8}
\]
for the independent-gap law.
Both normalized endpoint densities are uniformly bounded in every
fixed finite \(L^p\). None of these statements treats arbitrary
survival histories as fair independent gaps.

## 3. Future parities, jointly with a coarse endpoint address

Let
\[
 G_L(Y)=(T(Y)\bmod2,\ldots,T^L(Y)\bmod2).
\]
The initial parity at \(Y\) is known to be odd, and is not included.
Conditional on \(Y\bmod3^m=a\), its uniform fine lift consists of
\[
             y_a+2\cdot3^m k,\quad 0\le k<N,\qquad
             N=3^{n-m},                                \tag{9}
\]
where \(y_a\) is the least positive odd lift.
The map from an odd class modulo \(2^{L+1}\) to \(G_L\) is a
bijection. Since \(3^m\) is odd, (9) visits the \(M=2^L\)
binary classes with counts differing by at most one.

The [earlier horizon arithmetic](../lean/HorizonTransfer.lean)
gives the exact uniform-progression discrepancy
\[
             \Delta(N,M)=\frac{u(M-u)}{MN},
                      \qquad u=N\bmod M.               \tag{10}
\]
This is at most \(M/(4N)\). Restoring the original endpoint law
and retaining its own coarse marginal gives
\[
 \boxed{
 d_{\rm TV}\bigl(\mathcal L_{\mu_n}(Y\bmod3^m,G_L(Y)),\,
       \mathcal L_{\mu_n}(Y\bmod3^m)\otimes{\rm Unif}_L\bigr)
                  \le\kappa_n(m)+\Delta(N,2^L).}         \tag{11}
\]
There is no replacement of the coarse marginal by its limiting law.
Such a replacement could reintroduce the finite-conditioning bias
from the central-density note.

For every \(c<\log_2 3\), choose a fixed small \(\eta>0\) such that
\(c<(1-\eta)\log_2 3\), and set \(m=\lfloor\eta n\rfloor\).
Equations (6) or (8) and (10) show that (11) is \(O_{A,c}(n^{-A})\)
uniformly for \(L\le cn\), for every \(A>0\).

Thus the record event and a coarse endpoint address can be retained.
The **entire past word** cannot: it determines the canonical source
and its future. Even after conditioning on \(E_n\), the distance
between its joint law with \(G_L\) and the product with fair bits is
exactly \(1-2^{-L}\). This theorem supplies no fresh independent
block conditional on that full history.

## 4. Exact comparison between multiplicative and actual descent

For an actual start \(y\), write
\[
          2^tT^t(y)=3^{J_t(y)}y+B_t(y),\qquad B_t(y)\ge0.
\]
The all-odd word bounds every numerator:
\[
                       B_t(y)+2^t\le3^t.               \tag{12}
\]
One proof removes the first parity: the new numerator is twice
the tail numerator, plus either zero or \(3^{J_{\rm tail}}\);
the tail odd count is at most its length.
This bound, the exact affine identity and the resulting comparison
are kernel checked in [RecordWaitingLaw.lean](../lean/RecordWaitingLaw.lean).

If \(y>3^H\) and \(t\le H\), then \(B_t(y)<y\).
Whenever \(3^{J_t(y)}<2^t\), the integer difference is at least one,
so \(B_t(y)<(2^t-3^{J_t(y)})y\). Conversely, a real descent
always requires a coefficient drop. Thus
\[
 \boxed{y>3^H\Longrightarrow
    [\,T^t(y)<y\ \Longleftrightarrow\ 3^{J_t(y)}<2^t\,]
                             \quad(0\le t\le H).}       \tag{13}
\]
The kernel also checks equality of the first-hit searches through
this horizon. No irrationality estimate or finite native certificate
is used for (12)–(13).

For the fair-parity model, \(3^5<2^8\) implies
\[
 \tau_*>8b\Longrightarrow J_{8b}\ge5b+1
       \Longrightarrow{\rm Binom}(8b-1,1/2)\ge5b
                                   \quad(b\ge1).
\]
Exponential Markov with the rational base \(5/3\) gives
\[
 \begin{split}
 \mathbf P(\tau_*>8b)
 &\le (4/3)^{8b-1}(3/5)^{5b}\\
 &=\frac34\left(\frac{4^8}{3^3\,5^5}\right)^b
 <\frac34(7/9)^b.                                      \tag{14}
 \end{split}
\]
The power comparison and \(9\cdot4^8<7\cdot3^3\,5^5\)
are kernel arithmetic. The Bernoulli expectation and Markov step
are written finite probability. Equation (14) proves almost-sure
finiteness of the **comparison** time and all its finite moments.

## 5. A quantitative waiting-law bound

Take \(H=8b\), \(L=H-1\), \(M=2^{H-1}\), and \(N=3^{n-m}\).
Encode a wait exceeding \(H\) by a single censoring symbol.
Equation (11), pushed through the first coefficient-drop search,
compares its fair and actual-word versions. Equation (13) then
compares the latter with the actual first descent, outside the set
\(Y\le3^H\). Therefore the censored laws differ by at most
\[
                    \kappa_n(m)+\Delta(N,M)+\mu_n(Y\le3^H).
\]
Restoring the tail adds at most the *comparison* tail mass:
the extra variation inside a merged tail is at most the smaller
of the two tail masses. In particular no assumption that the
actual tail eventually vanishes is required.
Using (14) proves
\[
 \boxed{
 d_{\rm TV}(\mathcal L_{\mu_n}(\sigma(Y)),\mathcal L(\tau_*))
 \le\kappa_n(m)+\Delta(N,2^{H-1})+
          \mu_n(Y\le3^H)+\tfrac34(7/9)^b.}              \tag{15}
\]
This formula permits an atom at infinity in the actual law.

Uniform \(L^2\) bounds for the conditioned endpoint densities give
\[
               \mu_n(Y\le3^H)\ll3^{(H-n)/2}
                                     \quad(H\le n).   \tag{16}
\]
Choose \(m=\lfloor n/2\rfloor\) and
\(b=\lceil K\log(n+1)\rceil\).
The progression and small-endpoint errors are exponentially small
in \(n\); (6) or (8) controls the fine-scale error at every inverse
power. Taking \(K\log(9/7)>A\) bounds the last term by \(O(n^{-A})\).
This proves (4). The same censored comparison and (14) prove (5).

## 6. Truncated moments and the unresolved infinite waits

For every fixed positive integer \(p\), (4) implies
\[
 \mathbf E_{\mu_n}\min(\sigma(Y),n)^p
                      =\mathbf E\tau_*^p+O_{p,A}(n^{-A}) \tag{17}
\]
for every \(A>0\). Use a sufficiently large inverse-power exponent
in (4) to absorb the factor \(n^p\); (14) bounds the comparison
moment tail exponentially. At an infinite actual wait the truncated
value is \(n^p\), not zero.

The exact comparison law begins with
\[
 \mathbf P(\tau_*=2)=\tfrac12,\quad
 \mathbf P(\tau_*=4)=\tfrac18,\quad
 \mathbf P(\tau_*=5)=\tfrac18.
\]
The finite recurrence through clock 1024, together with (14), gives
the written real enclosure
\[
            5.98530370437<\mathbf E\tau_*<5.98530370438. \tag{18}
\]
Indeed the remainder after a truncation at \(H=8b\) is at most
\(27(7/9)^b\), by summing the tail in blocks of eight.
The recurrence and the final rational comparisons are independently
checked; the infinite tail assembly is written.

Equation (17) does **not** establish that the untruncated actual
mean is finite. A tiny positive atom at infinity would make that
mean infinite, while all these bounded observables could still
converge. Each central word has probability proportional to
\(\binom{2n-1}{n-1}^{-1}\), exponentially smaller than the error
allowed by a fixed inverse-power estimate. Such an estimate does
not eliminate every individual exceptional word.

Nor does (4) apply afresh after conditioning on an arbitrary string
of earlier record failures or on a specific source. The earlier
deterministic-history obstruction remains. The original task of
excluding every nontrivial cycle and every divergent positive orbit
is still open.

## 7. Verification

[The verifier](../src/bin/verify-record-waiting-law.rs) authenticates the
record-correction, horizon-transfer and coefficient-stopping records.
It freshly builds the core affine dependency and the new module,
and audits the new roots for standard axioms only. It does not
rebuild or use the older native cutoff certificates as proof inputs.

Independent exact checks cover coefficient first-descent counts,
the rational mean enclosure, actual large-source prefix agreement,
central canonical record endpoints and their future parity and
censored waiting distributions. Nonentry at a finite replay cutoff
is retained as **censored**, never labeled an infinite wait.
Finite discrepancies illustrate and check the finite transfer
formula; they do not prove the mixing premises or asymptotic limit.

    cargo run --release --locked --bin verify-record-waiting-law -- --threads 16

[Verification record](../results/record-waiting-law/verification.json).
