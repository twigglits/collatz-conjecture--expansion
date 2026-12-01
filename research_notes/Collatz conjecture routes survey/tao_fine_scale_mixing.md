# Tao's 2019 fine-scale mixing method for Collatz: what it proves, how, and what has extended it (state of knowledge, 1 December 2026)

Source base. The main source is the LaTeX source of arXiv:1909.03562, downloaded and read in full: version v7 (16 July 2026), compared line by line with v5 (15 February 2022, the version matching the Forum of Mathematics Pi publication) and with v6 (6 July 2026). The theorem numbering is identical in v5, v6 and v7. I checked this by recomputing the counters from the source. All numbers below are therefore the published numbers. The follow-up papers by Gonçalves–Greenfeld–Madrid (arXiv:2111.06170) and Siegel–O'Dwyer (arXiv:2609.33018) were also read from their arXiv LaTeX sources. Mazur's natural-density paper was read from its PDF text. Everything else comes from web pages, as cited. Web search was briefly rate-limited and then resumed. Targeted searches for MathOverflow threads, expositions and the GGM journal record were then run (see Gaps). Citation-index sweeps (zbMATH, MathSciNet, Semantic Scholar) were not.

## 1. Exact statements and numbering in arXiv:1909.03562 / Forum Math. Pi 10 (2022) e12

### Takeaway
The main theorem is Theorem 1.3, in logarithmic density. It reduces to Proposition 1.11 (stabilisation of first passage, rate log^{-c} x). That reduces to Proposition 1.14 (fine-scale mixing, Osc ≪_A m^{-A}), which is equivalent (Remark 1.18) to Proposition 1.17 (characteristic-function decay ≪_A n^{-A} for ξ coprime to 3, uniform in n and ξ). Proposition 1.17 is restated as Proposition 7.1 and reduced to the non-negative renewal statement Proposition 7.3.

### Cited Findings
- **Publication data.** "Almost all orbits of the Collatz map attain almost bounded values", T. Tao, Forum Math. Pi 10 (2022), Paper No. e12, 56 pp. (peer-reviewed). The arXiv versions are v1 (8 Sep 2019), v2 (13 Sep 2019), v3 (7 Jun 2020), v4 (18 Sep 2021), v5 (15 Feb 2022), v6 (6 Jul 2026) and v7 (16 Jul 2026). The v7 comment reads "Two more minor typos corrected, and one medium typo (affecting the statement of Lemma 7.9) corrected" — [arXiv listing](https://arxiv.org/abs/1909.03562); [FMP DOI](https://doi.org/10.1017/fmp.2022.8)
- **Theorem 1.3 (Almost all Collatz orbits attain almost bounded values).** "Let f: N+1 → R be any function with lim_{N→∞} f(N) = +∞. Then one has Col_min(N) < f(N) for almost all N ∈ N+1 (in the sense of logarithmic density)." Here Col_min(N) = inf_n Col^n(N), and "almost all" means lim_{x→∞} P(P(Log(N+1 ∩ [1,x]))) = 1, with Log(R) logarithmically uniform on R (Definition 1.2). Theorem 1.6 is the equivalent Syracuse form: Syr_min(N) < f(N) for almost all odd N — [arXiv v7 source](https://arxiv.org/abs/1909.03562v7)
- **Theorem 3.1 (quantitative form, suggested by the referee).** For N_0 ≥ 2 and x ≥ 2, P(Syr_min(Log(2N+1 ∩ [1,x])) ≤ N_0) ≥ 1 − O(1/log^c N_0), and the same bound holds for Col_min. Remark 1.4 states this gives C_δ ≪ exp(δ^{-O(1)}) for the bound valid on a set of lower logarithmic density ≥ 1−δ — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Notation.** Syr(N) is the odd part of 3N+1. Aff_a(x) = (3x+1)/2^a. Syr^n(N) = 3^n 2^{-|a^{(n)}(N)|} N + F_n(a^{(n)}(N)), with the offset map F_n(a) = Σ_{m=1}^n 3^{n-m} 2^{-a_{[m,n]}} ∈ Z[1/2], where a^{(n)}(N) = (ν_2(3N+1), ν_2(3Syr(N)+1), …) — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Proposition 1.9 (distribution of the n-Syracuse valuation).** Suppose N mod 2^{n'} is within TV distance ≪ 2^{-n'} of uniform on odd classes for some n' ≥ (2+c_0)n. Then d_TV(a^{(n)}(N), Geom(2)^n) ≪ 2^{-c_1 n} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Syracuse random variable.** Definition (1.20) in v7 is Syrac(Z/3^nZ) ≡ F_n(Geom(2)^n) mod 3^n. Equivalently, after reversing the order of the variables, Syrac(Z/3^nZ) ≡ 2^{-a_1} + 3·2^{-a_{[1,2]}} + … + 3^{n-1} 2^{-a_{[1,n]}} mod 3^n with a_i iid Geom(2), and Syrac(Z/3^nZ) mod 3^k ≡ Syrac(Z/3^kZ). Lemma 1.12 gives the exact recursion: P(Syrac(Z/3^{n+1}) = x) = Σ_{1≤a≤2·3^n, 2^a x≡1 (3)} 2^{-a} P(Syrac(Z/3^n) = (2^a x − 1)/3) / (1 − 2^{-2·3^n}). The worked example: Syrac(Z/9Z) takes values 0..8 with probabilities 0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63 — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Proposition 1.14 (fine-scale mixing of n-Syracuse offsets).** "For all 1 ≤ m ≤ n one has Osc_{m,n}(P(Syrac(Z/3^nZ) = Y mod 3^n))_{Y∈Z/3^nZ} ≪_A m^{-A} for any fixed A > 0." Here Osc_{m,n}(c_Y) := Σ_Y |c_Y − 3^{m−n} Σ_{Y'≡Y mod 3^m} c_{Y'}|, which equals d_TV(Syrac, Syrac + Unif(3^mZ/3^nZ)) — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Proposition 1.17 (decay of characteristic function).** "Let n ≥ 1, and let ξ ∈ Z/3^nZ be not divisible by 3. Then E e^{−2πi ξ Syrac(Z/3^nZ)/3^n} ≪_A n^{-A} for any fixed A > 0." The constant is "uniform in the parameters n ≥ 1 and ξ" (depending only on A) — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Remark 1.18.** |E e^{−2πiξ Syrac/3^n}| ≤ Osc_{n−1,n}(…) when 3 ∤ ξ, so Propositions 1.17 and 1.14 are "in fact equivalent" — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Proposition 1.11 (stabilisation of first passage).** Let α = 1.001 and N_y ≡ Log(2N+1 ∩ [y, y^α]). For large x and y ∈ {x^α, x^{α²}}: P(T_x(N_y) = +∞) ≪ x^{-c} and d_TV(Pass_x(N_{x^α}), Pass_x(N_{x^{α²}})) ≪ log^{-c} x, with absolute constants — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Proposition 7.1 (key Fourier decay estimate).** Let χ(x) = e^{−2πiξ(x mod 3^n)/3^n} on Z[1/2], where 1/2 ↦ (3^n+1)/2 mod 3^n. Then S_χ(n) := E χ(2^{-a_1} + 3·2^{-a_{[1,2]}} + … + 3^{n−1}2^{-a_{[1,n]}}) ≪_A n^{-A}. Proposition 7.3 (renewal process encounters many white points) is: E exp(−ε³ #{j ∈ [n/2]: b_j = 3, (j, b_{[1,j]}) ∈ W}) ≪_A n^{-A} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Implication chain as stated by Tao.** Section 3: Prop 1.11 ⇒ Theorem 3.1 ⇒ Theorem 1.6 ⇒ Theorem 1.3. Section 5: Props 1.9 + 1.14 ⇒ Prop 1.11. Section 6: Prop 1.17 ⇒ Prop 1.14. Section 7: proof of Prop 1.17. Section 4: proof of Prop 1.9 — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Changes since publication.**
  - v6 (6 July 2026) replaced the constant 1/2 by 0.99 in the window (6.7) onward of the Section 6 reduction, after a 5 July 2026 blog report by Lech Mazur. Tao replied on 6 July 2026: "The simplest fix is to replace the constant 1/2 that starts appearing in (6.7) onwards with, say, 0.99."
  - v7 (16 July 2026) corrected the statement of Lemma 7.9 (see Section 2) and swapped a T_x/Pass_x typo in Section 5.
  - Sources: my diff of the v5/v6/v7 sources; [Tao blog comments](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/); [arXiv v6](https://arxiv.org/abs/1909.03562v6)

### Inferences
- The decay needed is superpolynomial, not merely some decay. The Section 6 reduction (Prop 1.17 ⇒ Prop 1.14) loses a factor n^{O(C_A²)}. The collision (Rényi-2) entropy of the first component is only about 3^n n^{-O(C_A²)}, because each admissible tuple has probability 2^{-l} = n^{O(C_A²)} 3^{-n}. The reduction then takes "A′ large enough" in n^{-2A′+O(C_A²)}. A characteristic-function bound like exp(−(log n)^{1/3}) would not close this step as written.

### Gaps
- I did not see the typeset FMP PDF, so equation numbers there may differ slightly from the arXiv source. v6 and v7 converted some displayed formulas into numbered equations, which can shift equation numbers. Theorem, lemma and proposition numbers are verified identical.

## 2. How Proposition 1.17 is proved: definitions, the triangle lemmas, and the arithmetic input

### Takeaway
After pairing steps, the characteristic function is bounded by a non-negative expectation over a two-dimensional renewal process in the (j, l) plane. Each "white" point visited with b_j = 3 gives a factor exp(−ε³). The black set is shown to be a disjoint union of triangles that sit inside the strip j ≤ n/2 − (1/10)log(1/ε) and are pairwise separated by a uniform distance (1/10)log(1/ε). This separation is not a function of triangle size. The arithmetic input is entirely elementary: two multiplicative identities for θ, plus the fact that ξ is a 3-adic unit. Tao explicitly notes that Baker's theorem could give more structure but is not used. Size-dependent separation appears only locally inside Lemma 7.10, and there it is derived from disjointness and the triangle shape, not from arithmetic.

### Cited Findings
- **Pairing.** Set b_j := a_{2j−1} + a_{2j}, iid Pascal with P(b) = (b−1)/2^b for b ≥ 2. Then Σ 3^{j−1}2^{−a_{[1,j]}} = Σ_{j∈[n/2]} 3^{2j−2} 2^{−b_{[1,j]}} (2^{a_{2j}} + 3), plus a last term when n is odd. Conditionally on the b's, the a_{2j} are independent. So |S_χ(n)| ≤ E Π_{j∈[n/2]} |f(3^{2j−2}2^{−b_{[1,j]}}, b_j)|, with f(x,b) := E(χ(x(2^{a_2}+3)) | a_1+a_2 = b) — [arXiv v7, §7.1](https://arxiv.org/abs/1909.03562v7)
- **The phase θ.** θ(j,l) := {ξ 3^{2j−2}(2^{−l+1} mod 3^n)/3^n} ∈ (−1/2, 1/2], the signed fractional part, so that χ(3^{2j−2}2^{−l+1}) = e^{−2πiθ(j,l)} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Black and white.** Fix a small absolute constant 0 < ε < 1/100. A point (j,l) ∈ [n/2] × Z is black if |θ(j,l)| ≤ ε and white otherwise. A point is "weakly black" if |θ| ≤ 1/100 — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Lemma 7.2 (cancellation for white points).** If (j,l) is white, then |f(3^{2j−2}2^{−l}, 3)| ≤ exp(−ε³).
  - Proof: given b = 3, the pair (a_1,a_2) is (1,2) or (2,1) with probability 1/2 each. So f(x,3) = (χ(5x) + χ(7x))/2 and |f(x,3)| = |1 + χ(2x)|/2 = cos(πθ(j,l)).
  - Tao notes exp(−cε²) is also attainable.
  - Hence |S_χ(n)| ≤ E exp(−ε³ #{j: b_j = 3, (j, b_{[1,j]}) ∈ W}). Only steps with b_j = 3 can give a gain.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Triangle (equation (7.8)).** A triangle is a set Δ = {(j,l): j ≥ j_Δ, l ≤ l_Δ, (j − j_Δ) log 9 + (l_Δ − l) log 2 ≤ s_Δ}, with top-left corner (j_Δ, l_Δ) and size s_Δ ≥ 0. It has a vertical left side, a horizontal top side, and a hypotenuse of slope log 9/log 2 ≈ 3.17 — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Lemma 7.4 (structure of black set), verbatim content.** "The black set B ⊂ [n/2] × Z of points (j,l) with |θ(j,l)| ≤ ε can be expressed as a disjoint union B = ⊎_{Δ∈T} Δ of triangles Δ, each of which is contained in [n/2 − (1/10) log(1/ε)] × Z. Furthermore, any two triangles Δ, Δ′ in T are separated by a distance ≥ (1/10) log(1/ε) (using the Euclidean metric on [n/2] × Z ⊂ R²)." So containment, disjointness and separation are all in this one lemma. The separation is uniform; it does not grow with the triangles' sizes — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Arithmetic used in the proof of Lemma 7.4 (all elementary).**
  - The identity 3^{2(j_*−j)} 2^{(l−l_*)} θ(j,l) = θ(j_*,l_*) mod Z for j ≤ j_*, l ≥ l_*. This holds because x ↦ x mod 3^n is a ring homomorphism Z[1/2] → Z/3^n.
  - Hence θ(j+1,l) = 9θ(j,l) and θ(j,l−1) = 2θ(j,l) mod Z.
  - Hence θ(j,l) = θ(j+1,l) − 4θ(j,l−1) mod Z (because 9 − 4·2 = 1), giving |θ(j,l)| ≤ |θ(j+1,l)| + 4|θ(j,l−1)|.
  - Three propagation claims for weakly black points follow: (i) a weakly black point with a black right or lower neighbour is black; (ii) if (j+1,l) and (j,l−1) are weakly black then so is (j,l); (iii) if (j−1,l) and (j,l−1) are weakly black then so is (j,l).
  - The strip bound: if (j,l) is black, then ξ 3^{n−1}(2^{−l+1} mod 3^n)/3^n ∈ [−3^{n+1−2j}ε, 3^{n+1−2j}ε] mod Z. But since 3 ∤ ξ, this quantity is 1/3 or 2/3 mod 1. Hence 3^{n+1−2j}ε ≥ 1/3, which forces j ≤ n/2 − (1/10)log(1/ε).
  - The same argument shows no column {(j,l′): l′ ≥ l} can be entirely black.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Construction of the triangles.** Start from a black (j,l). Move up while black to l_*, then left while black to j_*. Write |θ(j_*,l_*)| = ε e^{−s_*}. Then |θ(j′,l′)| ≤ ε exp(−s_* + (j′−j_*) log 9 + (l_*−l′) log 2), with equality whenever the right side is below 1/2. So the triangle Δ_* with corner (j_*,l_*) and size s_* is entirely black.
  - Claim (*): "Every point (j′,l′) ∈ [n/2] × Z that lies outside of Δ_*, but is at a distance of at most (1/10) log(1/ε) to Δ_*, is white." This is proved in three cases.
  - Case 1 (below or right of the hypotenuse): the exact formula gives |θ| > ε.
  - Case 2 (above the top edge): a black point would propagate, via weakly black chains and claims (ii)/(iii), to make (j, l_*+1) black, contradicting the choice of l_*.
  - Case 3 (left of the left edge): a black point would make (j_*−1, l_*) black, contradicting the choice of j_*.
  - Then Δ_* = {(j′,l′) ∈ B: l_*(j′,l′) = l_*, j_*(j′,l′) = j_*}, so the triangles partition B.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Remark 7.5.** "from Euler's theorem we see that B is periodic with respect to the vertical shift (0, 2 × 3^{n−1}) … and one could use Baker's theorem … that … establishes a Diophantine property of log 3/log 2 in order to obtain some further control on B. However, we will not exploit any further structure of the black set in our arguments beyond what is provided by Lemma 7.4." — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Holding time (Lemma 7.6).** Hold := (j, b_{[1,j]}), where j is the first index with b_j = 3. P(b_j = 3) = 1/4, so the first coordinate is Geom(4). Hold has exponential tails, is not supported on a coset of a proper subgroup of Z², and has mean (4,16). The random set {(j, b_{[1,j]}): b_j = 3} has the law of the partial sums {v_{[1,k]}} of iid copies of Hold. The walk's average slope 16/4 = 4 exceeds the hypotenuse slope log 9/log 2 ≈ 3.17, so it "tends to exit a given triangle through its horizontal side" (Figure 2 caption) — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Lemma 7.7 (distribution of first passage location).** Let κ be the first k with l_{[1,k]} > s. Then for l > s: P(v_{[1,κ]} = (j,l)) ≪ e^{−c(l−s)} (1+s)^{−1/2} G_{1+s}(c(j − s/4)), where G_{1+s}(x) = exp(−x²/(1+s)) + exp(−|x|). Informally, the passage point is approximately uniform on {j = s/4 + O((1+s)^{1/2}), s < l ≤ s + O(1)} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **The induction.**
  - Define Q(j,l) := E Π_k exp(−ε³ 1_W((j,l) + v_{[1,k]})). It satisfies Q(j,l) = exp(−ε³1_W(j,l)) E Q((j,l) + Hold).
  - The goal is Q(j,l) ≪_A max(⌊n/2⌋ − j, 1)^{−A}.
  - Define Q_m := sup_{j ≥ ⌊n/2⌋−m} max(⌊n/2⌋ − j, 1)^A Q(j,l), so trivially Q_m ≤ m^A.
  - Proposition 7.8 (monotonicity): Q_m ≤ Q_{m−1} for C_{A,ε} ≤ m ≤ n/2. It suffices to prove Q(j,l) ≤ m^{−A} Q_{m−1} for j = ⌊n/2⌋ − m.
  - There are three cases. Case 1: (j,l) is white. Case 2: (j,l) ∈ Δ with depth s = l_Δ − l ≤ m/log² m. Case 3: depth s > m/log² m.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Lemma 7.9 (many triangles usually implies many white points), as corrected in v7.**
  - Setup: stopping times t_1, t_2, …. Here t_1 is the first entry into some triangle Δ_1. Each t_i is the first entry into a triangle Δ_i after the walk's l-coordinate has passed l_{Δ_{i−1}}. The count r is the number of such entries.
  - Statement: E 1_{R ≤ r} exp(−Σ_{p=1}^{t_{min(r,R)}} 1_W((j′,l′) + v_{[1,p]}) + εR) ≤ exp(ε).
  - In v5 (the FMP version) the statement was E exp(−Σ … + ε min(r,R)) ≤ exp(ε). The v7 comment calls this "one medium typo (affecting the statement of Lemma 7.9)".
  - Proof idea: after each triangle, the first passage over its top edge is white with probability ≫ 1, "basically due to the separation between triangles that is given by Lemma 7.4."
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7); [v5](https://arxiv.org/abs/1909.03562v5)
- **Lemma 7.10 (large triangles are rarely encountered shortly after a lengthy crossing).**
  - Statement: let (j,l) ∈ Δ with s := l_Δ − l > m/log² m, and κ the first passage time above l_Δ. For p ∈ N and 1 ≤ s′ ≤ m^{0.4}, let E_{p,s′} be the event that (j,l) + v_{[1,κ+p]} lies in a triangle of size ≥ s′. Then P(E_{p,s′}) ≪ A²(1+p)/s′ + exp(−cA²(1+p)).
  - Proof step 1: outside a small event, if the walk at step κ+p (which is at height l_Δ + O(A²(1+p))) is in a triangle Δ′, then Δ′'s lower tip lies at height l_Δ + O(A²(1+p)). Otherwise Δ′ would intersect Δ, which is impossible by disjointness. So the walk is within O(A²(1+p)) of the point (j_{Δ′}, l_Δ).
  - Proof step 2: two distinct such triangles of size ≥ s′, sliced at height l_Δ + ⌊s′/2⌋, have disjoint horizontal intervals by Lemma 7.4. This forces j_{Δ″} − j_{Δ′} ≫ s′.
  - Proof step 3: the passage location has a Gaussian spread of width s^{1/2} (Lemma 7.7). Summing over a ≫ s′-separated set of tips gives the 1/s′ factor.
  - The size-dependent separation used here is therefore a consequence of disjointness plus triangle geometry, not of any arithmetic.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Section 6 arithmetic (also elementary).** Lemma 6.2: F_n is injective (proof by taking 2-valuations and inducting). Corollary 6.3 (3-adic separation of offsets): typical tuples with a fixed total l give distinct residues mod 3^n. The proof is that both sides are natural numbers < 3^n, so a congruence is an equality — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **The 2019 blog post's description.** B is "the union of 'triangles' with a certain non-zero separation between them". Large triangles are said to have particularly good separation properties, so after passing through one the renewal process is likely to meet only small triangles for a while (summary of the post) — [Tao blog, 10 Sep 2019](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)

### Inferences
- **No transcendence input anywhere.** The whole proof of Prop 1.17 uses no multiplicative-order or lifting-the-exponent facts, and no Baker, Yu or Rhin. What it uses:
  - the two dilation identities (×9 in j, ×2 in l);
  - the Bézout-type relation 9 − 4·2 = 1;
  - the fact that ξ is a 3-adic unit, which caps how small |θ| can be at column j (|θ| ≥ 1/(3·3^{n+1−2j}) roughly, after the mod-1 reduction);
  - Euler periodicity, in a remark only.
- **The black set as runs of binary digits.** Lemma 7.4 is the rigid "geometry of runs": θ(j, l−k) = 2^k θ(j,l) mod 1, so a black vertical segment is a run of equal binary digits of the rational ξ3^{2j−2}/3^n. Multiplying by 9 shifts digits by log_2 9. The "edge" (strip bound) is the statement that a rational with exact denominator 3^{n−2j+2} cannot have a run longer than about (n−2j+2)log_2 3 digits. That cap is the only control on run length that Tao uses.

### Gaps
- I did not find any published simplification of Lemma 7.4 or Section 7 other than the Gonçalves–Greenfeld–Madrid abstraction (Section 6 below). A targeted search on 1 Dec 2026 for expositions or simplified proofs returned only the paper itself.

## 3. Triangle sizes, large triangles, where n^{-A} comes from, and why not exp(−n^c)

### Takeaway
Triangle size is bounded only by the elementary strip bound: a triangle with corner column j_Δ has s_Δ ≤ (⌊n/2⌋ − j_Δ) log 9. This lets one triangle consume up to about 79% of the remaining horizon with no gain. Tao does not exclude such triangles; he pays for them. The induction weight is polynomial in the remaining length m, so crossing even a maximal triangle costs at most a bounded factor (≤ 10^A). That factor is repaid by O_A(1) white points collected in a bounded window right after the exit. This happens with probability ≥ 1 − 10^{−A−2}, because (Lemma 7.10) the chance of immediately entering another triangle of size ≥ s′ is only ≪ A²(1+p)/s′. So each "scale" yields a gain of e^{−O(A)}. There are about log n scales, which gives n^{−A} for every A. The proof cannot give exp(−n^c): with weight exp(c m^γ), crossing a large triangle would cost exp(c′m^γ). Repaying that needs failure probabilities about exp(−m^γ), but the only re-trapping control is the inverse-linear tail 1/s′. Tao conjectures but does not prove exp(−cn). No one has published an improvement.

### Cited Findings
- **Case 3 size bound.** From (j − j_Δ) log 9 + s log 2 ≤ s_Δ and j_Δ + s_Δ/log 9 ≤ ⌊n/2⌋ ≤ j + m, Tao derives s ≤ (log 9/log 2) m (equation (7.37) in v7, "bound"). A crossing advances j by about s/4. He then uses P(j_{[1,κ]} ≥ 0.8m) ≪ exp(−cm), "noting that 0.8 > (1/4)(log 9/log 2)" — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Case 1 (white start).** Q(j,l) ≤ exp(−ε³) Q_{m−1} E max(m − Geom(4), 1)^{−A}. With max(m−r,1)^{−1} ≤ m^{−1} exp(O(r log m/m)), this gives Q(j,l) ≤ exp(−ε³/2) m^{−A} Q_{m−1} for m ≥ C_{A,ε} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Case 2 (shallow, depth s ≤ m/log² m).**
  - Weight degradation: E exp(O((A log m/m) j_{[1,κ]})) = 1 + O(A/log m).
  - Gain: by Lemma 7.7, with probability ≫ 1 the first passage location over the top edge is (j + s/4 + O((1+s)^{1/2}), l_Δ + O(1)). Using (1/4) log 9 < log 2, it lies outside Δ but within O(1) of Δ, "hence is white by Lemma 7.4".
  - So the needed inequality is E exp(O(A log m/m · j)) − (ε³/4) P(white at exit) ≤ 1.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Case 3 (deep).**
  - "the most difficult case, as one has to walk so far before exiting Δ that one needs to encounter multiple white points … Fortunately, the number of white points one needs to encounter is O_{A,ε}(1)."
  - On {j_{[1,κ+P]} < 0.9m} the weight factor is ≤ 10^A. So it suffices that E exp(−ε³ Σ_{p<P} 1_W((j,l) + v_{[1,κ+p]})) ≤ 10^{−A−1}. This reduces to P(Σ_{p<P} 1_W ≤ 10A/ε³) ≤ 10^{−A−2} (estimate "cheap").
  - That bound is obtained from Lemma 7.10 with s′ = 4^A(1+p)³ and a union bound over p ≤ m^{0.1}, giving P(E_*) ≪ A² 4^{−A}. It also uses Lemma 7.9 with R = ⌊A²/ε⁴⌋ and Markov's inequality: P(F_*) ≤ 10^{−A−2}.
  - The final step is deterministic: outside E_* ∪ F_*, within P = O_{A,ε}(1) steps the walk either sees > 10A/ε³ white points, or enters and leaves R small triangles, and Lemma 7.9 then forces ≫ A²/ε³ white points.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Tao on large triangles.** "the large triangles will be the most troublesome to handle (as they are so large compared to the narrow band of white points surrounding them that are provided by Lemma 7.4)." In the introduction: "This argument is adequate so long as the triangles are not too large in size; however, for very large triangles it does not produce a sufficient number of white points along the renewal process. However, it turns out that large triangles tend to be fairly well separated from each other (at least in the neighbourhood of even larger triangles), and this geometric observation allows one to close the argument." — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Tao on the optimal rate.**
  - "it is possible that the bound in Proposition 1.17 could be improved, perhaps to as far as O(exp(−cn)) for some c > 0. However, we will not need or pursue such a bound here."
  - Remark 1.15: an entropy heuristic compares 4^{n+o(n)} typical tuples with 3^n residues and predicts "a stronger bound of exp(−cm) for some c > 0, which we do not attempt to establish here".
  - On Prop 1.11: "the bound of O(log^{−c} x) in (1.18) is stronger than is needed …; any bound of the form O((log log x)^{−1−c}) would have sufficed. Conversely, it may be possible to improve the bound … perhaps all the way to x^{−c}."
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Later commentary.** The 2026 number-ring preprint repeats Tao's exp(−cn) heuristic remark without proving it. A search found no proof of exponential or other improved decay for Syracuse characteristic functions as of December 2026 — [Siegel–O'Dwyer, arXiv:2609.33018](https://arxiv.org/abs/2609.33018)

### Inferences
- **How Tao avoids a Baker/Yu input.** He never bounds triangle (run) lengths arithmetically beyond the strip cap. Three ingredients replace a length bound:
  - (a) Uniform separation: every exit through the top edge lands on a white point with probability ≫ 1.
  - (b) The cap "size ≤ log 9 × distance to the end of the walk". This turns the worst case into a geometric (scale-by-scale) consumption of the horizon, which polynomial weights absorb at bounded cost per scale.
  - (c) A genuine iid renewal process with exponential tails and transverse drift. This spreads the exit point over a window of width s^{1/2}, so disjointness alone makes re-entry into a size-≥s′ triangle an O(1/s′) event.
  - In the user's Yu-based argument, the gain count is bounded below deterministically, through run-length bounds along the worst arrangement. Tao's count is only bounded below in expectation, scale by scale, and the polynomial rate is the price.
- **What limits the method to polynomial decay** (my reading; Tao does not say this explicitly).
  - The failure probability per scale can be made C^{−A} by spending O_A(1) steps, but it does not decay with m. This is because Lemma 7.10's bound is inverse-linear in s′ and the strip cap allows triangles of size ≍ m.
  - Any weight that grows faster than polynomially makes the Case 3 cost unbounded. To recover, the walk would need about m^γ white points with failure probability about exp(−m^γ), which nothing in Section 7 supplies.
  - Improving to exp(−cn) would therefore need new input on the black set, such as rarity of large triangles near the walk, possibly via Remark 7.5's Diophantine route, or a non-local argument.
- **What the constants appear to give** (unverified; my own constant-tracking).
  - Case 2 needs A/log m ≪ ε³, so C_{A,ε} ≥ exp(CA/ε³).
  - Then S_χ(n) ≪ C_{A,ε}^A n^{−A} = exp(O(A²/ε³) − A log n). Optimising with A ≍ ε³ log n suggests the proof as written yields at best about exp(−c (log n)²), a quasi-polynomial rate, uniformly in ξ. I have not checked that Cases 1 and 3 and Lemma 7.10 (s′ = 4^A(1+p)³ ≤ m^{0.4}) allow A this large.
- **A minor constant slip in the printed Case 3** (my own reading; harmless).
  - The text gets P(E_*) ≪ A² 4^{−A}, but estimate "cheap" needs failure probability ≤ 10^{−A−2}. Since 4^{−A} ≫ 10^{−A}, the stated choice s′ = 4^A(1+p)³ does not literally give "cheap".
  - Choosing s′ = K^A(1+p)³ with K > 10, for example 1000^A, and enlarging P accordingly repairs it. The method is unaffected.
  - The text also writes E_{p,4^A(1+p^3)} in one place and E_{p,4^A(1+p)^3} in another.
- **Orientation check for the user's 2-adic setting** (hypotheses to verify against [docs/SURVIVOR-DECAY-EVERY-LENGTH.md](../../docs/SURVIVOR-DECAY-EVERY-LENGTH.md) and [docs/SURVIVOR-DECAY-EFFECTIVE.md](../../docs/SURVIVOR-DECAY-EFFECTIVE.md), which I only skimmed).
  - (1) Which edge caps the triangles. In Tao's plane, black runs shrink forward in time: θ is multiplied by 9 per j-step. Triangles are capped by the distance to the end of the walk, and that is exactly what makes "crossing consumes ≤ 79% of the remaining horizon" true. For Y_n = h·3^{−n}, runs persist backwards in time (Y_{n−m} = 3^m Y_n has the run with bottom raised by 1.585m). So the user's triangles appear time-reversed relative to Tao's: widest at their latest time. The elementary cap is then the 2-adic analogue: if digits a..b of Y_n vanish then 2^{b+1} | h − 3^n u with u < 2^a, so b ≲ a + 1.585n + log_2 h. That bounds runs by the elapsed time since the start, not by the time to the end. It therefore does not stop one run from covering most of the remaining scan. This would explain why a Yu-type bound (top ≤ C log n · max(bottom, log h)) is needed there and not in Tao. A Tao-style induction might become available if the scan could be run in the reverse direction, so that runs shrink along the walk. Whether the survivor conditioning and the swappable-pair structure survive that reversal is the key question.
  - (2) Drift versus hypotenuse slope. Tao's walk has slope 4 strictly above the triangle slope log 9/log 2 ≈ 3.17. This is because unconditioned Syracuse valuations average 2 > log_2 3. Gonçalves–Greenfeld–Madrid make "ω > η" an explicit hypothesis (Section 6). Survivor words are conditioned against descent. Under the standard tilting heuristic for a negative-drift walk conditioned to stay positive, they have ones-frequency ≈ log 2/log 3, which is exactly critical. With the scan point (k_p+1, T_*−p−1), the scan would descend in D at about log_2 3 per unit n, parallel to the run bottoms. If so, the user's process is the degenerate case ω = η, where Tao's "exit through the top edge with probability ≫ 1 near the triangle" (Case 2) and the exit-location analysis (Lemma 7.10) do not apply as stated.
  - (3) Tao's walk is an iid renewal process with exponential tails. A conditioned (ballot) walk would need its own analogue of Lemma 7.7 (a local CLT for first passage).

### Gaps
- No source discusses lower bounds for the Syracuse characteristic function, that is, whether n^{−A}-type decay is sharp for worst-case ξ. No source proves the quasi-polynomial rate I infer above.
- Tao does not explicitly attribute the polynomial rate to the 1/s′ tail. That attribution is my inference.

## 4. What blocks "all", "bounded", and natural density (paper and blog)

### Takeaway
Tao says a uniform bound (Col_min(N) ≤ C_0 for almost all N) is "likely to be almost as hard to settle as the full Collatz conjecture". The reason: a single non-dropping orbit (a cycle or a divergent orbit) would heuristically capture a positive density of N. Logarithmic rather than natural density is forced by the exp(O(n^{1/2})) multiplicative fluctuation of Syr^n(N). He expects natural density to need fine-scale mixing of the whole random affine map Aff_{Geom(2)^n}, not just its offset. "All N" is described as well beyond current methods. Since July 2026, AI-generated preprints (unrefereed, but with Lean formalizations) claim the natural-density version (Section 6).

### Cited Findings
- **Remark 1.4.** Sharpening to an absolute C_0 "is likely to be almost as hard to settle as the full Collatz conjecture, and out of reach of the methods of this paper". If some orbit never dropped below C_0 ("the case if there are infinitely many periodic orbits, or if there is at least one unbounded orbit"), heuristics suggest "for a positive density set of N … the orbit … should encounter one of the elements … of the orbit of N_0 before going below C_0".
  - Theorem 1.3 is equivalent to: for each δ there is C_δ ≪ exp(δ^{−O(1)}) with Col_min(N) ≤ C_δ on a set of lower logarithmic density ≥ 1−δ.
  - Following Ben Green: "a sufficiently explicit version of the arguments here, when combined with numerical verification of the Collatz conjecture, can be used to show that the Collatz conjecture holds for a set of N of positive logarithmic density."
  - Also: "it is plausible that some refinement of the arguments below will allow one to replace logarithmic density by natural density".
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Section 1.2.** "We remark that the multiplicative inaccuracy of exp(O(n^{1/2})) in (1.15) is the main reason why we work with logarithmic density instead of natural density in this paper" (citing Benford's-law work of Kontorovich–Miller and Lagarias–Soundararajan). In the introduction: logarithmic density "has better approximate multiplicative invariance properties" — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Remark 1.16.** "In order to upgrade logarithmic density to natural density in our results, it seems necessary to strengthen Proposition 1.14 by establishing a suitable fine scale mixing property of the entire random affine map Aff_{Geom(2)^n}, as opposed to just the offset F_n(Geom(2)^n). This looks plausibly attainable from the methods in this paper, but we do not pursue this question here." — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Why previous almost-all results could not be iterated.** "the Collatz iteration may send almost all of [1,x] into a very sparse subset of [1,x^θ], and in particular into the exceptional set." Tao's fix is a family of measures (laws of Pass_x(N_y)) approximately transported to each other, inspired by Bourgain's invariant-measure argument for NLS. Tao frames this as "almost sure almost global wellposedness" — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Remark 5.1.** The Section 5 argument already gives Syr_min(N) ≤ N^θ for almost all N for θ > 1/α. It also shows P(Syr^n(N_y) = N_y for some n ≥ 1) ≪ x^{−c}, so almost all N are not in a periodic orbit — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **The 2019 blog post** (as summarised by the fetch tool, not verbatim checked). The full conjecture "remains out of reach of current techniques". Previous results control orbits only up to time c log N, whereas reaching f(N) needs something "more like an '(almost) global-in-time' result". Also: "the uniform measure on [1,x] is not transported by Collatz dynamics to anything resembling the uniform measure on [1,x^θ]" — [Tao blog, 10 Sep 2019](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)
- **Blog comments, 2026.** Tao, 23 Aug 2026: "Apparently, there are now some AI-generated solutions to the natural density version of my result". He adds that the original argument "now has some Lean formalizations". Lech Mazur, 6 Sep 2026, claims: "if any Collatz counterexample exists, the set of counterexamples has positive lower natural density", so that natural density 1 of numbers reaching 1 would imply the full conjecture. This is an unrefereed claim that I have not read in full — [Tao blog comment thread](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)

### Inferences
- Tao's stated obstruction to natural density is archimedean: the √n-scale fluctuation of the log-size. It is not 3-adic. This matches the 2026 natural-density preprint (Section 6), which adds a Diophantine phase input (Rhin's measure for log 2/log 3) exactly at the natural-versus-logarithmic weighting comparison, and not in the triangle argument.

### Gaps
- I found no statement by Tao specifically about the "almost all → all" step beyond Remark 1.4 and the general "out of reach" remarks.

## 5. First passage, stopping times, and conditioning on "not yet dropped"

### Takeaway
Yes, the paper is built on first passage. T_x(N) = inf{n: Syr^n(N) ≤ x} and Pass_x(N) = Syr^{T_x(N)}(N). The unknown passage time is eliminated by "stepping back" a fixed m_0 ≍ log x steps. The event "not yet dropped" is never imposed as a probabilistic conditioning on the 3-adic side. It holds deterministically on a typical 2-adic event (valuation partial sums within log^{0.6} x of 2n), combined with an archimedean size window for M = Syr^{n−m_0}(N). The 3-adic mixing (Prop 1.14) is applied to the unconditioned Syrac(Z/3^{n−m_0}) against a bounded test function. Tao never needs mixing conditioned on a rare survival (ballot) event.

### Cited Findings
- **Definitions.** "T_x(N) := inf{n ∈ N: Syr^n(N) ≤ x}" (+∞ if none). "Pass_x(N) := Syr^{T_x(N)}(N)", with the convention Syr^∞(N) := 1 — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Parameters.** n_0 := ⌊log x/(10 log 2)⌋ and m_0 := ⌊((α−1)/100) log x⌋. With high probability m_0 ≤ T_x(N_y) ≤ n_0. The proof of P(T_x = ∞) ≪ x^{−c} uses Prop 1.9 with n′ = 3n_0 and P(|a^{(n_0)}| ≤ 1.9n_0) ≪ x^{−c} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Proposition 5.2 (approximate formula).** P(Pass_x(N_y) ∈ E) = Σ_{n∈I_y} Σ_{a∈A^{(n−m_0)}} Σ_{M∈E′} P(Aff_a(N_y) = M) + O(log^{−c} x), where:
  - I_y = [log(y/x)/log(4/3) + log^{0.8}x, log(y^α/x)/log(4/3) − log^{0.8}x];
  - E′ is the set of odd M with T_x(M) = m_0 and Pass_x(M) ∈ E, with exp(−log^{0.7}x)(4/3)^{m_0}x ≤ M ≤ exp(log^{0.7}x)(4/3)^{m_0}x;
  - A^{(n′)} is the set of tuples with |a_{[1,n]} − 2n| < log^{0.6} x for all n ≤ n′.
  - Tao: "The main difficulty is that the first passage location Pass_x(N_y) involves a first passage time n = T_x(N_y) whose value is not known in advance; but by stepping back in time by a fixed number of steps m_0, we will be able to express the left-hand side … without having to explicitly refer to the first passage time." Also: "the set E′ does not depend on y".
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **How "not dropped yet" is handled.** On the typical event, Syr^n(N_y) = exp(O(log^{0.6}x))(3/4)^n N_y for all n ≤ n_0, and P(a^{(n_0)}(N_y) ∉ A^{(n_0)}) ≪ log^{−10} x. Given Syr^{n−m_0}(N_y) ∈ E′, all earlier iterates exceed x. So T_x(N_y) = n and Pass_x(N_y) = Pass_x(Syr^{n−m_0}(N_y)), and the event B_{n,y} equals {Syr^{n−m_0}(N_y) ∈ E′} ∧ {typical valuations} — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Where 3-adic mixing enters.**
  - Aff_a(N_y) = M requires M ≡ F_{n−m_0}(a) mod 3^{n−m_0}, and then fixes N_y. The quantity becomes E c_n(F_{n−m_0}(a) mod 3^{n−m_0}), with c_n(X) := 3^{n−m_0} Σ_{M∈E′, M≡X} 1/M.
  - Lemma 5.3 gives c_n(X) ≪ 1, using 2-adic residue constraints, the Chinese remainder theorem and the integral test.
  - Prop 1.14 at scale m_0 then replaces the law of Syrac(Z/3^{n−m_0}) by its projection to Z/3^{m_0} lifted uniformly. This gives Z = Σ_{M∈E′} 3^{m_0} P(M ≡ Syrac(Z/3^{m_0}))/M, which is independent of n and hence of y.
  - [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Section 6 uses a stopping time of its own.** The stopping time k satisfies a_{[1,k]} ≤ n log 3/log 2 − C_A² log n < a_{[1,k+1]}, with k = n log 3/(2 log 2) + O(C_A √(n log n)). It splits X_n into a high-entropy first part (k+1 terms, injective mod 3^n by Corollary 6.3) and an independent tail (a Syracuse variable of length about 0.1n to which Prop 1.17 applies) — [arXiv v7](https://arxiv.org/abs/1909.03562v7)
- **Remark 1.10.** The Haar measure on the 2-adics is Syr-invariant, and the valuations are iid Geom(2) there, but "we will not use this 2-adic formalism". Remark 1.13: Syrac(Z_3) is the stationary law of the Markov chain x ↦ (3x+1)/2^a on Z_3 with probability 2^{−a} ("ancient" iteration) — [arXiv v7](https://arxiv.org/abs/1909.03562v7)

### Inferences
- For a survivor-conditioned setting, the closest analogue is the "step back m_0" device. The survival constraint is pushed into a deterministic 2-adic and archimedean event, and the 3-adic (or 2-adic Fourier) mixing is applied only to an unconditioned or typical variable with a bounded test function. Tao's argument works because survival up to the passage time is a typical event (the orbit starts far above x). It is not a large deviation. In the user's setting survival is a large deviation (ballot) event, so this decoupling does not transfer directly.

### Gaps
- Tao has no result on mixing conditioned on atypical survival events, and I found none in the follow-up literature.

## 6. Follow-up literature, 2020 to December 2026

### Takeaway
One peer-reviewed extension was found: Gonçalves–Greenfeld–Madrid (Indiana Univ. Math. J., 2025, per a citation). It generalises the theorem to maps dividing by p and multiplying by q when q < p^{p/(p−1)}, and abstracts Section 7 into a stand-alone "triangle-avoiding renewal process" theorem with uniform (not size-dependent) separation. All other follow-ups are unrefereed. No paper improves the decay rate of Prop 1.17.
- 2026 brought AI-assisted, Lean-formalized preprints claiming the natural-density version (Mazur, July 2026, with an O(log N) clock, using Rhin's Diophantine bound for log_2 3 at the density-comparison step), a natural-density polylogarithmic descent by 2-adic counting (Shaik, October 2026), and a claimed Fourier-free archimedean proof on number rings (Siegel–O'Dwyer, September 2026). The last contains steps I could not verify.

### Cited Findings
- **Gonçalves, Greenfeld, Madrid, "Generalized Collatz Maps with Almost Bounded Orbits", arXiv:2111.06170 (v1 11 Nov 2021; v2 20 Nov 2022).** Published in Indiana Univ. Math. J. 74 (2025), no. 1, 1–46, according to Mazur's 2026 bibliography; I did not verify this independently.
  - Maps: C(N) = N/p if p | N, and qN + r(j) if N ≡ j mod p. Theorem 1.2 assumes (a) gcd(p,q) = 1, (b) q < p^{p/(p−1)}, (c) qj + r(j) ≡ 0 mod p. Conclusion: for every δ there is B_δ with Σ_{N≤x, p∤N, S_min(N)<B_δ} 1/N > (1−δ)((p−1)/p) log x for large x (logarithmic density).
  - They also generalise Korec in natural density: C_min(N) < N^{γ+c} for almost all N, with γ = ((p−1)/p) log_p q, when r(j) ≥ 0.
  - [arXiv:2111.06170](https://arxiv.org/abs/2111.06170); [journal ref via Mazur 2026](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf)
- **GGM Theorem 1.4 (two-dimensional renewal process).** This is a modular version of Tao's Section 7.
  - Hypotheses on the walk X_{1,k} = Σ X_j (X_j iid on N²): exponential tails, not in a coset of a proper subgroup, mean slope ω = E L/E J.
  - Hypotheses on the bad set B ⊂ [n] × N: (i) B is a disjoint union of triangles {j ≥ j_Δ, l ≤ l_Δ, η(j − j_Δ) + (l_Δ − l) ≤ s_Δ} with one fixed slope η; (ii) dist(Δ, Δ′) ≳ log(1/ε) and dist(Δ, {j = n}) ≳ log(1/ε); (iii) ω > η ("We typically exit a triangle from the top").
  - Conclusion: E exp(−ε #{k ∈ [n]: X_{1,k} ∉ B}) ≪_{A,ε} n^{−A}, and E #{k ≤ n: X_{1,k} ∈ B} ≤ n − A log n + O_{A,ε}(1).
  - They state this "is implicit in Tao's paper … and it is proven only when X is geometrically distributed."
  - [GGM LaTeX source, arXiv:2111.06170v2](https://arxiv.org/abs/2111.06170)
- **GGM Proposition 5.1 and the black set.** E e^{−2πiξS_n/q^n} ≪_A n^{−A} for ξ ∈ Z/q^n not divisible by q.
  - Black set: θ(j,l) = {ξ r(j_0)(p−1) q^{2j−2}(p^{1−l} mod q^n)/q^n}, with slope η = log_p q². The relation θ(j,l) = {uθ(j+1,l) + vθ(j,l−1)} with 1 = uq² + vp replaces Tao's 9 − 4·2 = 1.
  - When q is not prime, they cut the strip at n/2 − B, with B depending on the valuations of ξr(j_0), q and p−1. Their remark: "when q is not a prime, triangles of the 'bad' region … behave a bit differently close to the edge".
  - The input is again elementary: Bézout plus a unit or valuation argument. Their Lemma "manytriangles" has the same form as Tao's pre-v7 Lemma 7.9.
  - [arXiv:2111.06170](https://arxiv.org/abs/2111.06170)
- **F. Wegner, "The Collatz Problem generalized to 3x+k", arXiv:2101.08060 (20 Jan 2021, unrefereed).** Derives a relation between the Syracuse distributions for different k (not divisible by 2 or 3), concluding that the oscillation studied by Tao does not depend on k, so that part of Tao's proof of Theorem 1.3 holds for all such k. The paper also lists limit cycles for k up to 9997 — [arXiv:2101.08060](https://arxiv.org/abs/2101.08060)
- **M. Inselmann, "An approximation of the Collatz map and a lower bound for the average total stopping time", arXiv:2402.03276 (v3, 13 Aug 2024, unrefereed).** In natural density, almost all m have T^k(m) within (√3/2)^k m^{1±ε} for all k ≤ (2/log(4/3)) log m, which the author calls the maximal horizon. Hence T_min(m) ≤ m^ε for almost all m — [arXiv:2402.03276](https://arxiv.org/abs/2402.03276)
- **L. Mazur, "Natural-density almost-bounded Collatz orbits in logarithmic time" (v2, 21 July 2026; unrefereed; generative-AI disclosure naming OpenAI Codex, Anthropic Claude Code, GPT-5.5 and Fable 5; Lean 4 formalization frozen at commit f386357d…).**
  - Claim: for every f → ∞, a natural-density-one set of N has Col^m(N) < f(N) for some m ≤ C_Coll log N, with C_Coll = 1509503/(5000 log 2) < 436. The Syracuse clock is C_Syr < 145.
  - Quantitative form: for 0 < d < 5/143, the bad proportion is ≤ C_d (log N_0)^{−d}.
  - Method: "natural-counting first-passage transport with Rhin's irrationality-measure input". The input is ‖q log_2 3‖ ≥ c q^{−13.3}, derived from Rhin's bound |u_0 + u_1 log 2 + u_2 log 3| ≥ H^{−13.3}. It controls "the discrepancy of the irrational rotation that appears when natural and reciprocal source weights are compared". The exponent d is capped by 1/(2κ) with κ = 14.3. Mazur notes Tao's Remark 7.5 Baker suggestion is a different use.
  - It reuses a Lean formalization of Tao's Props 1.9, 1.11, 1.14, 1.17, Lemma 7.7, Prop 7.8 and Section 3.
  - [Mazur PDF](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf); [formalization page](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/); [Lean evidence for Tao's theorem](https://www.proofatlas.ai/proofs/artifact.known-tao-almost-bounded-orbits.colmin.v001.html); [announcement](https://x.com/LechMazur/status/2079629332566180004)
- **Mazur, further claims (September 2026; unrefereed; not read).** For every large X, at least cX integers n < X reach 1 within 10.46 ln n Collatz steps. Also, if a counterexample exists, the counterexamples have positive lower natural density. Both are AI-developed with Lean formalization via ProofAtlas — [announcement](https://x.com/LechMazur/status/2096464472973975782); [Tao blog comments](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)
- **jaan.allikvere (blog comment, 25 Jul 2026; unrefereed manuscript, AI-assisted).** Claims a natural-density version with explicit rate: for fixed N_0, the exceptional proportion below x is O((log N_0)^{−1/29} + x^{−1/2000}) — [Tao blog comments](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)
- **I. A. Shaik, "Polylogarithmic Descent for Almost All Collatz Orbits in Natural Density", Hexagon 2610.00299v1 (17 Oct 2026; unrefereed; OpenAI Codex assistance disclosed; Lean 4 formalization).**
  - Claim: for any f → ∞, almost every n in natural density has T^k(n) = Col^ℓ(n) < (log n)^{A_FP} f(n), with A_FP ≈ 9.9911 and k = (2/log(4/3)) log n + O_f(√(log n log log n)).
  - Method (from the abstract): exact counting of parity sequences, first passages through decreasing thresholds, and "a finite random-walk survival estimate". The abstract page does not mention Fourier decay.
  - It states that density-one descent below a fixed multiple of (log n)^{A_FP} is not established.
  - [Hexagon page](https://hexagonmath.org/2610.00299v1)
- **M. Siegel, R. O'Dwyer, "Almost-Boundedness of Collatz-Type Maps on Number Rings via Archimedean Methods", arXiv:2609.33018 (26 Sep 2026; math.GM; unrefereed).**
  - Claim: for "Hydra maps" on O_K with hypotheses MH1 (ρ_H < 1), MH2, the "Dimension Constraint" MH3 ((p−1)²ρ_H^d < 1) and MH4, an almost-boundedness theorem holds in logarithmic density, without Fourier decay ("DOES NOT require a Fourier decay result like Proposition 1.17 … the driving force … is the dimension constraint").
  - It also claims d_TV(Pass_x(N_{x^α}), Pass_x(N_{x^{α²}})) ≪ x^{−(α−1)c}, much stronger than Tao's log^{−c} x.
  - [arXiv:2609.33018](https://arxiv.org/abs/2609.33018)
- **M. Siegel, "The Collatz Conjecture & Non-Archimedean Spectral Theory, Part I", arXiv:2007.15936 (2020, unrefereed).** Restates Tao's Prop 1.17 through a function χ_3 on Z_3. The 2026 paper says Siegel later obtained a Fourier decay result for χ_3 viewed as a real-valued random variable — [arXiv:2007.15936](https://arxiv.org/abs/2007.15936); [arXiv:2609.33018](https://arxiv.org/abs/2609.33018)
- **Peripheral 2024–2026 preprints found in a final search (none uses or extends Tao's Fourier/triangle argument, as far as their abstracts show).**
  - M. Inselmann, "Almost all orbits of an analogue of the Collatz map on the reals attain bounded values", arXiv:2401.17241 (30 Jan 2024, unrefereed). For a real map C_R (halve x if the nearest integer is even, multiply by 3/2 if odd), there is K with liminf_n C_R^n(x) ≤ K for Lebesgue-almost every x — [arXiv:2401.17241](https://arxiv.org/abs/2401.17241)
  - E. Y. Chang, "Exploring Collatz Dynamics with Human-LLM Collaboration", arXiv:2603.11066 (v1 10 Mar 2026, v6 22 Apr 2026; 233 pp.; unrefereed; produced through human-LLM collaboration). Claims include a "uniform spectral gap for all M" for the Syracuse transfer operator mod 2^M, and that "divergent starting points have natural density 0". It explicitly is "not a proof of the Collatz conjecture". Its abstract does not mention Tao's method. Low reliability until checked — [arXiv:2603.11066](https://arxiv.org/abs/2603.11066)
  - O. Vasilyev, "Up or down by half: a family of Collatz-type maps", arXiv:2611.10311 (6 Nov 2026, unrefereed). Random-walk drift models (assuming independent 2-adic valuations) plus computations up to 2^34. The abstract states no rigorous theorem of Tao type — [arXiv:2611.10311](https://arxiv.org/abs/2611.10311)
- **A. S. Kalafatelis, "Uniform-window shell kernels for the Syracuse map: renewal structure and a primitive-frequency obstruction", Preprints.org 202604.0411 (2026, unrefereed).** Per Mazur, it "reduces a complementary uniform-window shell-kernel problem to an unresolved primitive-frequency estimate; it does not state an unconditional density theorem" — [DOI](https://doi.org/10.20944/preprints202604.0411.v1), as cited in [Mazur 2026](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf)

### Inferences
- **GGM Theorem 1.4 as a test for the user's setting.** It is the cleanest statement of "what Tao's mechanism needs", and it can be checked directly against the user's bad set. Its hypotheses contain no size-dependent separation and no run-length bound beyond containment in [n] × N with separation from the far edge {j = n}. Hypothesis (iii), ω > η, and the far-edge containment are exactly the two points flagged in Section 3 as possibly failing for survivor scans (critical drift; triangles capped by the start rather than the end).
- **Natural-density routes so far.** Both 2026 natural-density claims either add a Diophantine input of their own (Rhin's measure for log_2 3, used archimedeanly, Mazur) or avoid Fourier analysis in favour of 2-adic counting (Shaik, judging from the abstract). Neither improves Tao's triangle argument. Mazur's Diophantine input is archimedean (rotation by log_2 3), not 2-adic or 3-adic linear forms.
- **Siegel–O'Dwyer: treat with caution.**
  - In the source, Proposition "Fourier transference step 1" bounds a difference Δ term by term by O(x^{−c}) quantities and then concludes "Hence, Δ=0".
  - In Tao's proof, the passage-location law depends on P(Syrac(Z/3^{n−m_0}) = M mod 3^{n−m_0}) at specific small M. It is unclear how archimedean neighbourhoods ‖S_H − z‖ ≤ x^{c_α} can remove the n-dependence without some fine-scale equidistribution.
  - For the standard Collatz map C itself, ρ = 3/2 fails MH1. The hypotheses hold only for the shortcut map (r_0 = 1/2, r_1 = 3/2, ρ_H = 3/4).
  - I would not rely on this paper without independent verification.

### Gaps
- I did not verify the GGM journal publication directly; it rests on Mazur's citation. A targeted search for the DOI 10.1512/iumj.2025.74.60034 on 1 Dec 2026 found only the arXiv record, whose page lists no journal reference. Treat "Indiana Univ. Math. J. 74 (2025)" as unconfirmed.
- Targeted searches on 1 Dec 2026 found no MathOverflow thread on the paper and no expository simplification of Section 7.
- The following were not read in full: Mazur's September 2026 positive-density paper, the allikvere manuscript, the full Shaik text, the full Inselmann paper, and Kalafatelis (the site blocked automated access).
- arXiv:2603.11066 ("Exploring Collatz Dynamics with Human-LLM Collaboration", March 2026) appeared in search results describing the log-to-natural density upgrade as a barrier. It was not read.
- Citation-index sweeps (Semantic Scholar, zbMATH, MathSciNet) were not done. Extensions to 5x+1 or other maps beyond GGM, Wegner and Siegel–O'Dwyer may therefore be missing.
- No paper was found applying the method to 5x+1. The method needs negative drift (log 3 − 2 log 2 < 0; GGM condition (b)), and 5x+1 orbits are expected to diverge.

## 7. Tao's 2011 post "The Collatz conjecture, Littlewood-Offord theory, and powers of 2 and 3"

### Takeaway
The post argues heuristically, not as a theorem, that excluding Collatz counterexamples needs separation between powers of 2 and 3. It argues that the only known source of such separation is transcendence theory (Baker: 2^a − 3^k ≫ 2^a/a^C). So "any proof of the Collatz conjecture must either use existing results in transcendence theory, or else must contribute a new method". Littlewood–Offord / anti-concentration only gives equidistribution of the offset sums mod q = 2^a − 3^k. That cannot by itself prevent 0 from being hit once q is large.

### Cited Findings
- **The cycle reformulation.** The weak (no-cycle) conjecture is equivalent to a divisibility statement about sums of powers of 2 and 3 modulo q = 2^a − 3^k (Conjecture 3, Proposition 4). Baker's theorem gives q ≫ 2^a/a^C — [Tao blog, 25 Aug 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- **On transcendence.** "I know of no way to get a nontrivial separation property between powers of 2 and powers of 3 other than via transcendence theory methods". This "strongly suggests" that "any proof of the Collatz conjecture must either use existing results in transcendence theory, or else must contribute a new method" to them — [Tao blog, 25 Aug 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- **Littlewood–Offord results (conditional on the weak conjecture).**
  - The offset sums contain large parallelepipeds with generators coprime to q.
  - Proposition 6: if 2^a > 3^k, then 2^a − 3^k ≫ k.
  - Proposition 7 (sketch, using Fourier analysis and Riesz products): 2^a − 3^k ≫ (1+ε)^k.
  - These derive weak separation from the conjecture, illustrating that Collatz implies transcendence-type statements. They do not run in the other direction.
  - [Tao blog, 25 Aug 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- **Limits of anti-concentration.** Anti-concentration can show the offset set is "highly equidistributed in Z/qZ", but "this does not directly give any way to prevent S from containing 0". Also cited: Erdős's base-3 conjecture as a simpler open toy problem; the Krasikov–Lagarias bound x^{0.84}; and a 1981 lower bound of 105,000 on nontrivial cycle length. Beyond the first O(log N) steps the system is "too complicated for naive methods to control at anything other than a heuristic level" — [Tao blog, 25 Aug 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- **The 2019 post's comparison.** It reportedly calls the full conjecture "basically at least as difficult as Baker's theorem" (fetch-tool summary; exact wording not verified) — [Tao blog, 10 Sep 2019](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)

### Inferences
- The 2011 necessity argument concerns pointwise statements (cycles, single orbits), where one must rule out an exact hit 0 mod q. Tao's 2019 almost-all theorem needs no transcendence input at all (Sections 2 and 3). The averaging over Geom(2) valuations and the renewal structure replace Diophantine separation, at the cost of a polynomial rate and a density-type conclusion.
- So for an averaged statement such as equidistribution of survivor continuations, a Baker/Yu input is not forced in principle. Whether it can be removed depends on whether the survivor problem has Tao's two structural features: triangles capped by the far edge, and transverse drift with ω > η. See the Section 3 inferences.

### Gaps
- The 2011 comment thread was only partially retrieved. I could not confirm whether Tao commented there on Baker-type necessity beyond the post body.
