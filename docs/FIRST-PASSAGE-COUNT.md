# A kernel-checked descent count

**Status, 2026-11-21: kernel proof of an explicit finite theorem, with
exact replays of its intermediate statements. Not a proof of Collatz.**
The file [`lean/FirstPassageCount.lean`](../lean/FirstPassageCount.lean)
proves the statement below in core Lean 4 with the standard axioms
only. It is an explicit form of Theorem 1 of the
[power-saving descent note](POWER-SAVING-DESCENT.md), and its proof
follows Sections 2 to 4 of that note. No external theorem is used: the
binomial tail is bounded inside the file. A corollary with a
polylogarithmic threshold is also proved in the kernel; the versions
with real exponents in Section 3 are written mathematics. Nothing here
bounds an individual orbit.

## 1. The theorem

\(T\) is the shortcut map, \(T(x)=x/2\) for even \(x\) and
\((3x+1)/2\) for odd \(x\).

**Theorem (`descent_count`).** Let \(m\ge70\), \(s\ge m\) and
\(50\,s\le2^{m+1}\). Then
\[
 \#\{x<2^s:\ T^i(x)\ge2^m\text{ for all }0\le i\le50\,s\}
 \ \le\ 3\,\bigl(1+s\,(50s)^2\bigr)\,2^s
        \Bigl(\frac{3125}{3456}\Bigr)^{\lfloor m/5\rfloor}.        \tag{1}
\]

In the file a set of starts is a strictly increasing list \(l\), and
(1) reads
`l.length * 3456^(m/5) ≤ 3 * (1 + s*(50*s)^2) * 2^s * 3125^(m/5)` with
\(s=m+d\). The rate is
\(\tfrac15\log_2\tfrac{3456}{3125}=0.02904\ldots\) bits per bit of
\(m\). The right side is below \(2^s\) from \(s=1541\) on, with
\(m=s-1\). For \(s=10^4\), \(m=5000\) it is \(2^{\,s-92.5}\).

`block_descent` is the same statement for one dyadic block
\([2^{s-1},2^s)\), with the constant \(3/2\) in place of \(3\).

## 2. The steps, all in the kernel

`iter u x` is \(T^u(x)\) and `odds u x` is the number of odd integers
among \(x,\ldots,T^{u-1}(x)\).

1. **Bounded distortion** (`affine_lower`, `distortion_upper`): if
   \(T^j(x)\ge h\) for \(j<u\) and \(k\) of these are odd, then
   \(3^kx\le2^uT^u(x)\) and \((3h)^k2^uT^u(x)\le(3h+1)^k3^kx\).
2. **`class_count`** (Lemma 2.2). For \(h\ge1\), \(u\le h\): starts
   \(x_1<\cdots<x_r\) with \(x_i<B\le2x_i\), \(T^j(x_i)\ge h\) for
   \(j<u\) and one common image \(T^u(x_i)=y\) satisfy
   \(2h\,r\le2h+uB\). Inside \([B/2,B)\) the number of odd steps is
   determined by \(u\) and \(y\) (`odds_not_lt`).
3. **`transfer_count`** (Lemma 2.3). For \(N\le2^\mu\) and a list \(A\)
   of targets: starts \(x_1<\cdots<x_r\) in \([2^{s-1},2^s)\), each with
   a time \(1\le\tau_i\le N\) such that \(T^j(x_i)\ge2^\mu\) for
   \(j<\tau_i\) and \(T^{\tau_i}(x_i)\in A\), satisfy
   \(r\le|A|\,N\,(1+N2^{s-\mu-1})\). The times are arbitrary; a first
   passage is one admissible choice.
4. **`stage_descent`** (Lemma 3.1, descent). If \(h\ge3^{k+1}\),
   \(y<2^{L+1}\), and at most \(k\) of \(y,\ldots,T^{L-1}(y)\) are odd,
   then \(T^i(y)<h\) for some \(i\le L\).
5. **`block_word_count`** (Lemma 3.1, count). Let
   \(a(L,0)=2^L\), \(a(0,j+1)=0\),
   \(a(L+1,j+1)=a(L,j+1)+a(L,j)\); this is the number of binary words
   of length \(L\) with at least \(j\) ones. At most \(a(L,j)\) integers
   \(y\in[2^L,2^{L+1})\) have at least \(j\) odd integers among
   \(y,\ldots,T^{L-1}(y)\).
6. **`chain_count`** (Proposition 4.1). For stages
   \((\sigma_0,k_0),\ldots,(\sigma_{J-1},k_{J-1})\) with \(\sigma_0=s\),
   a bottom scale \(\sigma_J\), decreasing scales,
   \(3^{k_j+1}\le2^{\sigma_{j+1}}\), a time
   \(N\ge\sum_{j<J}(\sigma_j-1)\) and \(N\le2^{\sigma_j}\) for
   \(1\le j<J\): the \(x\in[2^{s-1},2^s)\) with \(T^i(x)\ge2^{\sigma_J}\)
   for all \(i\le N\) number at most
   \[
    a(s-1,k_0+1)+\sum_{j=1}^{J-1}\left\lfloor
    \frac{N\,a(\sigma_j-1,k_j+1)\,(2\cdot2^{\sigma_j}+N2^s)}
         {2\cdot2^{\sigma_j}}\right\rfloor .
   \]
7. **`chernoff`**. For \(q\le p\) and \(i+j=L\):
   \(a(L,j)\,p^jq^i\le(p+q)^L\), by induction on the recursion.
   **`tail_three_fifths`** takes \(p=3\), \(q=2\):
   \(a(L,\lfloor3L/5\rfloor+1)\le3\cdot2^L(3125/3456)^{\lfloor L/5\rfloor}\).
   This replaces Hoeffding's inequality.
8. **The explicit chain** (`pow3_le`, `chain_valid`, `chain_total`).
   Take \(k=\lfloor3(\sigma-1)/5\rfloor\) and the next scale
   \(\lceil8(k+1)/5\rceil\), which is admissible because
   \(3^5\le2^8\). For \(\sigma\ge37\) the scale decreases, by at least
   \((\sigma-36)/25\), and for scales above \(70\) the total time is at
   most \(50\,s\). Then `block_descent` and `descent_count` follow.

## 3. Consequences

**In the kernel (`polylog_descent`).** Let \(m\ge70\), \(s\ge m\),
\(A\ge0\) and \(7503\,s^{A+3}\le2^{\lfloor m/35\rfloor}\). Then
\[
 \#\{x<2^s:\ T^i(x)\ge2^m\text{ for all }0\le i\le50\,s\}\cdot s^A\le2^s.  \tag{2}
\]
So all but a proportion \(s^{-A}\) of the integers below \(2^s\) go
below \(2^m\) within \(50s\) steps, and the least admissible \(m\) is
\(35\lceil\log_2(7503\,s^{A+3})\rceil\): the threshold \(2^m\) is a
fixed power of \(s\), that is, of the logarithm of the size of the
starts. For \(A=1\) and \(s=2^{20}\) the least \(m\) is \(3255\). The
proof uses \((3456/3125)^7\ge2\) (`rate_two`).

**Two instances with numerals, in the kernel.**

- `million_bits`: among the integers below \(2^{1048576}\), at most one
  in \(1048576\) stays at or above \(2^{3255}\) during its first
  \(52\,428\,800\) steps. This is (2) with \(A=1\), \(s=2^{20}\),
  \(m=3255\).
- `ten_thousand_bits`: among the integers below \(2^{10000}\), at most
  \(2^{9908}\) stay at or above \(2^{5000}\) during their first
  \(500\,000\) steps. This is (1) with \(s=10^4\), \(m=5000\), and the
  inequality
  \(3(1+10^4(5\cdot10^5)^2)\,2^{92}\,3125^{1000}\le3456^{1000}\), which
  the kernel evaluates. The exponent \(92\) cannot be raised to \(93\)
  in that inequality.

Both are statements about counts. They identify no integer that
descends, and say nothing below the thresholds \(2^{3255}\) and
\(2^{5000}\).

**Written, with real exponents.** Let \(X\ge2\),
\(s=\lceil\log_2(X+1)\rceil\) and
\(c=\tfrac15\log_2\tfrac{3456}{3125}\). The orbit minimum
\(\operatorname{Col}_{\min}(x)\) is at most the minimum over the first
\(50s\) steps, so (1) gives, whenever \(70\le m\le s\) and
\(50s\le2^{m+1}\),
\[
 \#\{x\le X:\ \operatorname{Col}_{\min}(x)\ge2^m\}
 \le3\,(1+2500s^3)\,2^s\,2^{4c}\,2^{-cm},
\]
because \(5\lfloor m/5\rfloor\ge m-4\). With
\(m=\lceil C\log_2s\rceil\) and \(C>(A+3)/c\) the right side is
\(O(X(\log X)^{-A})\), and the two conditions hold for large \(X\).
So for \(x\le X\) outside a set of that size,
\(\operatorname{Col}_{\min}(x)<2^m\le2\,(\log_2(2X+2))^{C}\). Here
\(1/c=34.42\ldots\); the kernel statement (2) has \(35\) in its place.
With \(m=\lfloor\theta s\rfloor\) the same display gives a power
saving for the threshold \(X^\theta\). These are the statements of
Corollaries 2 to 4 of the note, with explicit constants. The
deductions with real logarithms are not part of the kernel file.

## 4. How the kernel proofs differ from the written ones

- The real bound \((1+1/(3h))^k\le e^{1/3}\) is replaced by the integer
  inequality \((3h+1)^k\,2h\le(3h)^k(2h+k)\) for \(k\le h\) (`bern`).
- The count of parity words uses the two lifts \(r\) and \(r+2^L\) of a
  residue modulo \(2^L\), which have the same first \(L\) parities and
  opposite parity at time \(L\) (`shift`, `odds_last`, `pair_lift`). No
  bijection between residues and words is constructed.
- The first passage below a height is a bounded search (`fp`), and the
  stage at which an orbit fails is found by induction along the chain
  (`chain_orbit`).
- The exceptional sets are bounded with exact word counts and the
  Chernoff bound, so the constants differ from those of the note:
  \(k=\lfloor3L/5\rfloor\) corresponds to \(\zeta=1/10\), the rate is
  \(0.02904\) instead of \(0.02885\), the time is \(50s\), and the
  condition \(m\ge70\) replaces \(m\ge1+3/(1-a)\).

## 5. Verification

The file has 77 theorems, no `sorry`, no added axiom and no native
evaluation. `class_count`, `transfer_count`, `stage_descent`,
`chernoff`, `tail_three_fifths` and `rate_two` depend only on
`propext` and `Quot.sound`; `block_word_count`, `chain_count`,
`block_descent`, `descent_count`, `polylog_descent`, `million_bits`
and `ten_thousand_bits` also use `Classical.choice`. In
`ten_thousand_bits` the kernel decides one inequality between
integers of about 11,700 bits, using its built-in arithmetic on
numerals; the verifier repeats that comparison in Python.

The [verifier](../src/bin/verify-first-passage-count.rs) rebuilds the file,
records the axioms of every theorem, authenticates the record of the
power-saving note, and replays intermediate statements on actual
integers: `class_count` at every time up to the first passage and
`transfer_count` for single targets, for every block up to \(s=13\);
`stage_descent` and `block_word_count` for every start of every block
up to \(L=15\); `chain_count` against the true number of surviving
starts for twelve chains up to \(s=15\); `chernoff` and
`tail_three_fifths` up to length 120; and the parameters of the
explicit chain up to scale 1500. It also has Lean evaluate the
definitions of the file (`T`, `iter`, `odds`, `atLeast`, `fp`, `nxt`,
`chain`, `bottomOf`, `total`, `cost`, `bad`) on twelve probe inputs and
compares the values with an independent Python implementation; that
run is outside the kernel. The replays and probes test that the formal
statements and definitions say what is intended. They are not part of
the proofs.

The theorem (1) itself cannot be replayed: its right side exceeds
\(2^s\) for \(s<1541\). The same holds for (2) and for the two
instances. Their support is the kernel proof.

```sh
cargo run --release --locked --bin verify-first-passage-count --threads 16
```

The record is
[`results/first-passage-count/verification.json`](../results/first-passage-count/verification.json).

No independent review of this file is recorded. The Lean kernel checks
the proofs; that the formal statement (1) says what the prose says is
a reading by the author, supported by the replays of the intermediate
statements.
