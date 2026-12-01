# Counting and distribution of Collatz stopping times: literature state to December 2026

Notation used throughout these notes. T(n) = n/2 or (3n+1)/2. beta = log2(3) = 1.58496..., theta = log3(2) = 1/beta = 0.63093..., gamma = H2(theta) = 0.94995... (binary entropy). G_{s,j} is the set of "coefficient survivor" words of length s with j ones (every prefix of length i with k ones has 3^k > 2^i), and #G_s = sum over j. m_r = floor(r*beta). a(r) = OEIS A100982(r).

Two dictionary facts are used in every section. Both are checked against the sources cited below.
- #G_s = OEIS A076227(s), "Number of surviving Collatz residues mod 2^n". For example A076227(16) = 2114 and A076227(36) = 527,682,754.
- a(r) = A100982(r), "admissible sequences of order r", equals #G_{m_r, r}. This is the lowest class at the lengths s = floor(r*beta), which are exactly the classes with 0 < eta = j*beta - s < 1. Reason: a sequence is admissible of order r exactly when it has length m_r + 1, it is a survivor word of length m_r with r ones, and it is followed by a 0 (Winkler 2026, Lemma 3).

Status labels: **[theorem, refereed]**, **[theorem, unrefereed preprint]**, **[heuristic/model]**, **[conjecture]**, **[OEIS comment]**. An OEIS comment is editor-approved but not peer-reviewed.

## Q1. Enumeration of stopping-time residue classes: exact formulas, recurrences, asymptotics, and whether bounds of shape (a)/(b) are known

### Takeaway
Exact recurrences for the class counts are classical (Terras 1976) and have been re-derived many times (Winkler 2017, Zarubin 2015/2019, Lombardo 2019). Exact values are tabulated to n = 3508 (A076227) and n = 2218 (A100982).

The sharpest published results are in one unrefereed arXiv preprint (Winkler, arXiv:2609.22303, v1 14 Sep 2026, v4 2 Nov 2026, math.GM). It contains:
- the cycle-lemma bounds C(m_r, r)/m_r <= a(r) <= C(m_r, r)/(m_r - r + 1), with exact equality cases (rational Catalan numbers at record indices of {r*beta});
- a(r) = Theta(r^(-3/2) B^r) with B = beta^beta/(beta-1)^(beta-1), and implied constants that are not explicit.

These results cover only the classes with 0 < eta < 1. I found no source that gives:
- the two-sided bound (a), m*C(s,j)/s <= #G_{s,j} <= m*C(s,j)/(j+1), for every class with the factor m;
- explicit two-sided constants for the total count #G_s = A076227(s) at every length, as in (b).

The order 2^(gamma s) s^(-3/2) of #G_s at every length, with explicit constants, therefore appears to be new as of December 2026. The polynomial factor s^(-3/2) was conjectured in 2026 by Hikawa in an unrefereed ResearchGate preprint. Winkler's preprint claims to prove it for the lowest classes only.

**Verdict on bound (a), m C(s,j)/s <= #G_{s,j} <= m C(s,j)/(j+1).** It is not in the literature found in that form.
- The closest result is Winkler 2026 (unrefereed): C(s,j)/s <= #G_{s,j} <= C(s,j)/(s-j+1), only for the classes with 0 < eta < 1 (s = floor(j*beta)).
- The lower bound coincides with (a) when m = 1.
- The upper bounds are incomparable: (a) is better when m = 1, Winkler's when m = 2.
- A cycle-lemma lower bound for arbitrary real parameters is plausibly in Nakamigawa–Tokushige (2012). I could not read that paper.

**Verdict on bound (b), C(s,K) <= s #G_s <= const·C(s,K) for every s.** No source found states it.
- The exponent gamma is classical (Terras 1976; Lagarias 1985, Theorem D).
- The s^(-3/2) factor for the lowest classes is in Winkler 2026, with non-explicit constants.
- OEIS A076227 lists exact formulas but no asymptotics.

### Cited Findings
**Classical structure (Terras 1976, Everett 1977, Garner 1981, Lagarias 1985)**
- Terras's Theorem C, as stated by Lagarias (1985): "integers with coefficient stopping time k are exactly those in certain congruence classes [mod 2^k] that contain an admissible vector of length k"; and if the class comes from an admissible vector, all sufficiently large integers in it have stopping time k. **[theorem, refereed, 1976]** — [Lagarias 1985, CECM html §"Behavior of the stopping time function"](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html)
- The parity map is a bijection modulo 2^k: integers congruent mod 2^k share their first k parities, and the 2^k classes map bijectively onto {0,1}^k (restated as Lemma 1 of Winkler 2026). The finite values of the coefficient stopping time tau are 1 (for even n) or m_r + 1. The integers with tau = m_r + 1 form a(r) residue classes mod 2^(m_r+1), with density a(r)/2^(m_r+1) (Winkler 2026, Prop. 4). This is the classical Everett/Garner/Terras picture, which Winkler cites. — [Winkler, arXiv:2609.22303 (html)](https://arxiv.org/html/2609.22303)
- Philippe Cochin, OEIS comment dated 21 Sep 2026: Terras 1976 Definition 1.12 defines "admissible" and "active" words, and Theorem 1.14 gives a "modified binomial recursion" that underlies Winkler's Pascal-type theorem. Cochin also states that Terras's density F(k) of {stopping time >= k} is A076227(k-1)/2^(k-1), not A076227(k)/2^k. **[OEIS comment]** — [OEIS A076227](https://oeis.org/A076227)

**OEIS A076227 (= #G_n, the total number of survivors)**
- Definition and data: "Number of surviving Collatz residues mod 2^n". Elemer 2002; terms to n = 39 by Carmody 2011; b-file to n = 3508 by Hikawa and Nakanishi. Terms: 1, 1, 1, 2, 3, 4, 8, 13, 19, 38, 64, 128, 226, 367, 734, 1295, 2114, 4228, 7495, 14990, 27328, ...; A076227(36) = 527682754. — [OEIS A076227](https://oeis.org/A076227)
- Exact formulas listed:
  - Winkler (2017): a(n) = sum over k of the entries (n,k) of a Pascal-like table with (n+1,k) = (n,k) + (n,k-1), whose column sums are A100982.
  - Zarubin (2019): a(A020914(k)) = 2 a(A020914(k)-1) - A100982(k), and a(A054414(k)) = 2 a(A054414(k)-1). The second identity is the "every survivor continues" case.
  - Lombardo (2019): a(n) = 2^n - 2^n * sum_{k=0}^{A156301(n)-1} A186009(k+1)/2^A020914(k).

  **No asymptotic formula or generating function is given on the page.** — [OEIS A076227](https://oeis.org/A076227)
- Kazunobu Hikawa (OEIS comment, 21 Jul 2026): a(n) counts the binary words v1...vn with 2^m < 3^(v1+...+vm) for all m <= n. That is exactly the survivor condition. Related Hikawa/Nakanishi ResearchGate and Jxiv preprints are dated 2026 and are **unrefereed**. — [OEIS A076227](https://oeis.org/A076227)

**OEIS A100982 (= a(r) = #G_{m_r, r})**
- Terms: 1, 1, 2, 3, 7, 12, 30, 85, 173, 476, 961, 2652, 8045, 17637, 51033, ... (Finch 2005). Roosendaal counted the admissible sequences to order 1000 (2005).
- Recurrences:
  - Zarubin (2015, Thm 1): a signed alternating binomial recurrence with floor((k-m+1) log 3/log 2) in the top argument.
  - Zarubin (Sep 2019): a(k) = 2 A076227(A020914(k)-1) - A076227(A020914(k)).
  - Lombardo (2019): a formula in terms of A325904.
- Winkler, Jan 2018: a conjectured block formula, said on the page to be proved for n <= 53.
- Related sequences: A293946 (lattice paths to (3n,2n) below 3y = 2x) and A060941 ("Duchon's numbers"). — [OEIS A100982](https://oeis.org/A100982)
- Winkler, OEIS comment and arXiv, Sep 2026:
  - a(n) counts the strictly increasing sequences s_1 < ... < s_{n-1} with s_i <= floor(i*alpha), alpha = log2 3. These are lattice paths under the line of slope log2 3.
  - (1/n) C(m_n - 1, n - 1) <= a(n) <= (1/n) C(m_n, n - 1).

  — [OEIS A100982](https://oeis.org/A100982)

**Winkler, "Admissible qx+1 Sequences, Semiconvergents, and Rational Catalan Numbers", arXiv:2609.22303** (v1 14 Sep 2026, v4 2 Nov 2026; math.GM; 19 pp.; no journal reference; the comments thank the editors of J. Integer Sequences for feedback). **[unrefereed preprint]** — [abs](https://arxiv.org/abs/2609.22303), [html](https://arxiv.org/html/2609.22303)
- Prop. 6, a first-violation decomposition: for a nondecreasing bound mu and M >= mu_{r-1}, C(M, r-1) = N_r(mu) + sum_{i=1}^{r-1} N_i(mu) C(M - mu_i, r - i).
- Cor. 7 (q = 3): a(n) = C(m_{n-1} - 1, n - 2) - sum_{i=2}^{n-1} C(m_{n-1} - m_i, n - i) a(i).
- Cor. 9: proves the 2015 "block of five or six" conjecture, with explicit parameter b_{n,i} = 2 m_{n-1} - 3n + 1 - floor(i*log2(9/8)) + 1_{i=6}.
- **Theorem 13**, for every odd q >= 3 and r >= 1: (1/r) C(m_r - 1, r - 1) <= a_q(r) <= (1/r) C(m_r, r - 1), with m_r = floor(r log2 q).
  - For r >= 2 the lower bound is an equality iff r is a lower record index ({r*alpha} smaller than all earlier {j*alpha}). The upper bound is an equality iff r is an upper record index.
  - Proof: the cycle lemma of Dvoretzky–Motzkin (also citing Dershowitz–Zaks and Raney), applied to compositions of m_r for the lower bound and of m_r + 1 for the upper bound.
  - Remark 14: Nakamigawa–Tokushige gives an alternative proof of the lower bound.
- Theorem 16 (via Hancl–Turek): the record indices are {s Q_k + Q_{k-1}}, with Q_k the convergent denominators of alpha (k odd for lower records, k even for upper records, 0 <= s < a_{k+1}). These are the semiconvergent denominators.
- Theorem 17 (via Bizley's formula Cat(a,b) = C(a+b, a)/(a+b) for coprime a, b):
  - for r a lower record index: a(r) = C(m_r, r)/m_r;
  - for r an upper record index: a(r) = C(m_r + 1, r)/(m_r + 1);
  - examples: a(7) = 30, a(12) = 2652, a(17) = 312455.
- Cor. 20: lim a_q(r)^(1/r) = B_q = B(alpha) = alpha^alpha/(alpha - 1)^(alpha - 1). The paper gives B_3 ≈ 2.8395.
- **Cor. 21**: a_q(r) = Theta_q(B_q^r / r^(3/2)), and a_q(r)/2^(m_r+1) = Theta_q((B_q/q)^r / r^(3/2)). "The implied constants are not given explicitly"; Stirling's formula gives explicit intermediate constants.
- Cor. 22: 1 <= R_q(r) := r a_q(r)/C(m_r - 1, r - 1) < alpha/(alpha - 1), with liminf 1 and limsup alpha/(alpha - 1).
- The paper says Cor. 21 proves "Hikawa's conjectured refinement" (Conjecture 7.1 / 9.1 of Hikawa's 2026 preprints): W(d) = Theta(2^(gamma' d)/d^(3/2)) with gamma' = lambda h(1/lambda) and lambda = log2 3, where W(d) counts "certain binary words of given weight".
- **The paper never mentions A076227.** It gives no count or asymptotics for the total number of survivors mod 2^k. It does not cite Duchon or Banderier–Wallner.
- Remark 5: F_q = 1/2 + sum_r a_q(r)/2^(m_r+1) is the density of integers with finite tau_q; F_3 = 1, and numerically F_5 ≈ 0.8240 and F_7 ≈ 0.6992.

**Other Winkler preprints** **[unrefereed]**
- arXiv:1504.00212 (2015, v4 2021) conjectured a closed binomial formula for A100982. — [arXiv:1504.00212](https://arxiv.org/abs/1504.00212)
- arXiv:1709.03385, retitled "Deterministic Structures in the Stopping Time Dynamics of the 3x+1 Problem" (v1 Sep 2017 to v8 28 Jul 2026), gives:
  - a directed-rooted-tree description of the classes and a Pascal-type recursion;
  - periodicity of the union of the classes up to a given order, with an exact density formula.

  The author states that the results prove neither that every start has a finite coefficient stopping time nor that it equals the stopping time. — [arXiv:1709.03385](https://arxiv.org/abs/1709.03385)

**Size of the exponent**
- Kontorovich–Lagarias (2009) sketch the proof of the Terras/Everett density theorem: the residue patterns mod 2^k that have not yet dropped number O(2^(0.94995 k)) out of 2^k. **[theorem]** — [Kontorovich & Lagarias, arXiv:0910.1944 (ar5iv)](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Lagarias (1985), Theorem D (Terras): an explicit bound for the density stated with the entropy function H. Lagarias says the bound "cannot be substantially improved" and that the density tends to 1 exponentially fast. The formula is rendered as an image in the online html and I could not read it. **[theorem, refereed]** — [Lagarias 1985, node4](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html)
- Kuttler (1994), from Lagarias's annotated bibliography, entry 106: the density of integers with T^k(n) > n (at a fixed k, not a first passage) is exactly alpha/2^k, with alpha = sum_{p > theta k} C(k-1, p-1). The fetched summary printed theta = log2 3; for the formula to make sense theta must be log3 2. — [Lagarias, Annotated Bibliography I (ar5iv)](https://ar5iv.labs.arxiv.org/html/math/0309224)

### Inferences
**Translating Winkler's Theorem 13 into the project's notation.** Take s = m_r and j = r, so eta = {r*beta} is in (0,1) and m = 1 if eta < beta - 1 ≈ 0.585, otherwise m = 2.
- Winkler's lower bound is (1/r) C(s-1, r-1) = C(s,r)/s. This is the project's lower bound with m = 1. When m = 2 the project's lower bound 2C(s,r)/s is better by a factor of 2.
- Winkler's upper bound is (1/r) C(s, r-1) = C(s,r)/(s - r + 1). The project's upper bound is m C(s,r)/(r+1). Their ratio is m(s - r + 1)/(r + 1) ≈ m(beta - 1) ≈ 0.585 m.
  - When m = 1 the project's upper bound is better, by a factor of about 0.585.
  - When m = 2 Winkler's upper bound is better, by a factor of about 1/1.17.
  - The two upper bounds are complementary, and their minimum is valid on these classes.
- Winkler's Theorem 17 equality cases fit the project's data:
  - At a lower record index {r*beta} is small, so m = 1. For example, at (s,j) = (11,7), C(11,7)/11 = 30 = a(7) = #G_{11,7}.
  - At an upper record index {r*beta} is large, so typically m = 2. There Winkler's upper bound C(s+1, r)/(s+1) is attained, and the project's 2C/(r+1) is not.

**What appears to be new in the project's results, relative to everything found.**
- Theorem 1 holds for **every** class (s,j) with 3^j > 2^s, including the classes with eta > 1. Winkler covers only the classes with eta < 1, that is, the lowest class at about 63% of the lengths.
- The factor m = floor(eta/(beta - 1)) + 1 is what makes the bound uniform across classes.
- Corollary 3 (geometric decay of class sizes above the lowest class, with absolute constants) and Corollary 4 / Lean `survivor_count` (C(s,K) <= s #G_s <= 30 C(s,K) for every s >= 1) do not appear in any source found.
- Winkler's Cor. 21 has non-explicit constants and concerns a(r), not #G_s.
- No source gives an asymptotic for A076227.
- No source found has a machine-checked (Lean or other kernel) proof of any of these counting bounds.

**Why s #G_s / C(s, K) oscillates (observed between 4.07 and 21.02) rather than converging.** Consistent with Winkler's Cor. 22, the bounded factor depends on {s/beta}. Winkler's liminf/limsup statement for R_q(r) is the lowest-class analogue of this oscillation.

**The density heuristic 2^(-(1-gamma)k) is a theorem at the level of natural density.** The set {stopping time > k} is #G_k classes mod 2^k (up to the finitely many exceptions per class allowed by Terras's Theorem C), so its density is #G_k/2^k. With Cor. 4 this is ≍ 2^(-(1-gamma)k) k^(-3/2) times a bounded oscillating factor.

### Gaps
- I could not read Terras 1976 itself (Theorem 1.14, the "Table A" referred to by Cochin) or Everett 1977 and Garner 1981 in full. Their exact recurrences are known here only through OEIS comments and later papers.
- Hikawa's 2026 ResearchGate and Jxiv preprints could not be fetched. The exact form of "Hikawa's conjecture" is known only through Winkler's description. It is unclear whether Hikawa also conjectures s^(-3/2) for the **total** count A076227.
- Winkler's explicit intermediate Stirling constants were not extracted. Whether they yield explicit two-sided constants for a(r) is unknown.
- The Kreweras/Krattenthaler determinant formula for general boundaries, which Winkler cites as counting the same sequences, was not examined.

## Q2. Ballot problems and lattice paths under a line of irrational slope: cycle lemma extensions, and whether bound (a) is known in this generality

### Takeaway
For rational slopes the theory is complete:
- exact counts by Bizley (1954) for coprime endpoints and by the cycle lemma;
- order Theta(C((a+b)n, an)/n) by Duchon (2000);
- full asymptotics by the kernel method (Banderier–Wallner, arXiv 2016).

For irrational slopes:
- Banderier–Wallner announced a companion article (example: Dyck paths below y = x/sqrt 2), which I could not locate.
- Nakamigawa–Tokushige (SIAM J. Discrete Math. 2012) gave a "new variant of the cycle lemma". Winkler (2026) says it reproves his lower bound.
- Spitzer's combinatorial lemma handles real-valued steps with sum zero.

I found no source that states the two-sided bound m C/(A+B) <= #{positive walks} <= m C/(A+1) with m = floor(theta/u) + 1 for a two-step walk with irrational step ratio. In particular I found no source with the upper bound obtained by passing to the class (s+1, j+1) and counting good indices entered by an up-step.

### Cited Findings
- Banderier & Wallner, "The kernel method for lattice paths below a line of rational slope" (arXiv:1606.08412, 2016):
  - treats enumeration and asymptotics below a rational-slope line, with Dyck paths below slope 2/5 as the running example;
  - states that the method "also gives access" to lattice paths below an irrational slope (e.g. Dyck paths below y = x/sqrt 2), "a problem that we study in a companion article";
  - solves the conjecture on the area below Dyck paths of slope 2/3 ("Duchon's club");
  - the preliminary version was "Lattice paths of slope 2/5" (arXiv:1605.02967, 2015), which announced a long version, "Lattice paths below a line of (ir)rational slope".

  — [arXiv:1606.08412](https://arxiv.org/abs/1606.08412), [arXiv:1605.02967](https://arxiv.org/pdf/1605.02967)
- Duchon (2000): for any rational slope a/b, the number of paths below the line is of order Theta((1/n) C((a+b)n, an)). The constant was then unknown. Source: the search summary of the Banderier–Wallner preprint. — [arXiv:1605.02967](https://arxiv.org/pdf/1605.02967)
- The cycle lemma gives 1/(r+s) C(r+s, s) for paths from (0,0) to (r,s) below ry = sx when gcd(r,s) = 1. Coprimality is essential, which is why the integer cycle lemma does not transfer directly to irrational slopes. — [Irving, arXiv:0712.3213 (ar5iv)](https://ar5iv.arxiv.org/html/0712.3213)
- Nakamigawa & Tokushige, "Counting lattice paths via a new cycle lemma", SIAM J. Discrete Math. 26 (2012). From the abstract:
  - "the key ingredient of our proof is a new variant of the cycle lemma originated by Dvoretzky and Motzkin";
  - a counting formula for paths under a cyclically shifting boundary, generalizing Irving–Rattan;
  - a peak-count formula containing the Narayana numbers.

  The full text (DOI 10.1137/100796431) was behind a 403 and was not read. — [zendy record](https://zendy.io/pdf-viewer/10.1137/100796431); Irving's precursor: [arXiv:0712.3213](https://arxiv.org/abs/0712.3213)
  - A second search summary of the same abstract says that the authors recall the classical count of paths that meet the boundary only at the endpoint and extend it to the case where the parameters are **arbitrary positive reals**, which covers irrational slopes. This comes from a search-engine summary of the abstract on an aggregator. I did not see the exact formula, and it is unverified. — [zendy record](https://zendy.io/pdf-viewer/10.1137/100796431)
- Strong cycle lemma (lattice-path form): for a sequence of m U-steps and n D-steps there are exactly m - kn cyclic shifts that are k-dominating. Raney showed that the cycle lemma is equivalent to Lagrange inversion. Source: a search summary of a 2022 Narayana-symmetry paper; see also "The bricklayer problem and the Strong Cycle Lemma". — [arXiv:2212.10586](https://arxiv.org/pdf/2212.10586), [arXiv:math/9802026](https://arxiv.org/pdf/math/9802026)
- A cycle lemma for random vectors in R^n whose law is invariant under cyclic shifts (real-valued). — [Tournaments and random walks, arXiv:2403.12940](https://arxiv.org/pdf/2403.12940)
- Random-walk persistence (the probabilistic form of the same count). A Doney-type Cramér-case result, as quoted in search summaries:
  - If R(h) = E e^{hX} is finite on [0,B] and 0 < lim R'(h)/R(h) <= ∞ as h ↑ B, then P(tau_x > n) ~ V(x) mu^(-n) n^(-3/2) for a negative-drift walk.
  - This holds for x >= 0 when the step law is non-lattice, and for x in lambda·Z when it is supported by a **centered** lattice lambda·Z.
  - A related explicit form: P(tau > n) ~ (1/(a sqrt(2 pi))) (E e^{xi tau} - 1)/(e^{xi} - 1) n^(-3/2) e^(-n xi).

  These are secondary statements of the classical result. I did not read Doney's or Iglehart's original papers. — [Bansaye, arXiv:0804.0853](https://arxiv.org/pdf/0804.0853); [arXiv:0905.1186](https://arxiv.org/pdf/0905.1186); [arXiv:2110.05123](https://arxiv.org/pdf/2110.05123)
- Winkler (2026, Remark 14) says Nakamigawa–Tokushige gives an alternative proof of his lower bound (1/r) C(m_r - 1, r - 1) <= a(r) for slope log2 q. **[unrefereed preprint]** — [arXiv:2609.22303 html](https://arxiv.org/html/2609.22303)
- Winkler's references for the cycle-lemma family:
  - Dvoretzky–Motzkin (1947);
  - Raney (1960);
  - Dershowitz–Zaks ("The cycle lemma and some applications", 1990);
  - Bizley (1954), the rational Catalan number Cat(a,b);
  - Kreweras and Krattenthaler, determinant formulas for arbitrary boundaries;
  - Mohanty (lattice path counting);
  - Hancl–Turek, record fractional parts {j*alpha} and semiconvergents.

  — [arXiv:2609.22303 html](https://arxiv.org/html/2609.22303)
- Spitzer's combinatorial lemma for real numbers: if x_1..x_n are real, sum to zero, and no shorter cyclic block sums to zero, then for each r exactly one cyclic shift has exactly r positive partial sums. The case of all positive partial sums is "Spitzer's lemma". Related Fuss–Catalan counts. — [Catalan–Spitzer note (Read)](https://www.ms.uky.edu/~mread2/Papers/Catalan-Spitzer.pdf)
- Ballot theorems have been extended to stationary sequences and processes on R+, beyond cyclically stationary finite sequences. Titles seen in search results: Kallenberg-type extensions; "Ballot theorems for random walks with finite variance", arXiv:0802.2491. — [projecteuclid AOP 1022874825](https://projecteuclid.org/euclid.aop/1022874825), [arXiv:0802.2491](https://arxiv.org/pdf/0802.2491)
- OEIS cross-references for the rational analogues: A293946, paths from (0,0) to (3n,2n) staying below 3y = 2x; A060941, Duchon's numbers. — [OEIS A100982](https://oeis.org/A100982)
- "Irrational enumeration" (arXiv:2412.14682, 2024) concerns objects of irrational *size* (Euclidean step lengths), a different model from irrational-slope barriers. — [arXiv:2412.14682](https://arxiv.org/pdf/2412.14682)

### Inferences
- The project's lower bound in the general real-step form (#good rotations >= theta/u, hence >= m) is a natural real-weight extension of Spitzer/Dvoretzky–Motzkin. It is very probably known in substance: Nakamigawa–Tokushige 2012 is the best candidate, and Winkler says that paper reproves his lower bound for slope log2 q. Credit it to the cycle-lemma tradition rather than claiming novelty.
- I found no precedent for the **upper** bound with the factor m/(j+1) (Lemma B's Gamma_1(beta - 1) <= eta, and the shift to the class (s+1, j+1)). Winkler's upper bound has a different shape (1/(s - r + 1), obtained from compositions of m_r + 1). On the classes both cover it is incomparable with the project's: better when m = 2, worse when m = 1.
- For irrational slope, an exact count is available in principle from Kreweras-type determinants (cited by Winkler). The asymptotics of paths below an irrational line are not covered by the rational kernel-method theory, whose dominant-singularity structure depends on the denominator of the slope. An explicit two-sided bound with factor m is therefore a useful replacement.
- The probabilistic counterpart is #G_s/2^s = P(S_i > 0 for all 1 <= i <= s) for the walk with steps beta - 1 and -1, each with probability 1/2.
  - The drift is (beta - 2)/2 < 0, and the Cramér condition holds because the steps are bounded.
  - The steps lie in -1 + beta·Z, a lattice of span beta that is **not centered**. The Doney-type theorem quoted above therefore applies only in its general rho^s s^(-3/2) shape. Its "non-lattice" and "centered lattice" hypotheses both fail.
  - The endpoint S_s lies on the grid beta·Z - s, whose offset s mod beta is equidistributed because beta is irrational. This is a plausible mechanism for the bounded, non-convergent oscillation of s #G_s/C(s,K) that the project observes (between 4.07 and 21.02).
  - Tilting by h with E[X e^{hX}] = 0 gives the tilted up-step probability 1/beta = theta and rho = 2^(gamma - 1). This is consistent with #G_s ≈ 2^(gamma s) s^(-3/2).
  - The project's combinatorial bounds give explicit constants, which this probabilistic route does not.

### Gaps
- The Banderier–Wallner companion article on irrational slopes was not found, and I could not confirm whether it exists.
- The exact theorem of Nakamigawa–Tokushige (for example, whether it treats real or irrational slope lines and gives two-sided bounds) is unread, because the paywall returned 403.
- Random-walk persistence asymptotics: the original theorems (Iglehart 1974; Doney 1989) were not read, only secondary quotations. I found no reference that treats a walk on a non-centered lattice with irrational span in this setting. Asymptotic expansions for conditioned walks are an active area (for example arXiv:2401.09929 and arXiv:2610.33612, 2026), but those found treat zero-drift conditioning and were not examined. — [arXiv:2401.09929](https://arxiv.org/pdf/2401.09929), [arXiv:2610.33612](https://arxiv.org/pdf/2610.33612)

## Q3. The coefficient stopping time (CST) conjecture: status and partial results

### Takeaway
The conjecture is open as of December 2026. It was stated by Terras (1976) and named by Lagarias (1985); it says sigma(n) = kappa(n) (stopping time = coefficient stopping time) for all n >= 2, and it implies that there are no nontrivial cycles. Known partial results:
- Terras's Theorem C: for each fixed k only finitely many exceptions.
- Lagarias's Theorem E: in an admissible class only the smallest element can fail, beyond an effectively computable constant. This is exactly a binary-horizon phenomenon.
- Garner (1981): no exceptions with kappa(n) < 105,000.
- Rozier–Terracol (Discrete Math. 2026): computational and structural work on "paradoxical" sequences, the objects whose existence at the coefficient stopping time would violate CST. They find none with first term between 4614 and about 2.8×10^19.

### Cited Findings
- Statement as given by Lagarias (1985): "For all n, the stopping time equals the coefficient stopping time." Terras, and later Garner, conjectured this. It implies that there are no nontrivial cycles. — [Lagarias 1985, node5](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node5.html)
- Terras's Theorem C (as given by Lagarias 1985): for any fixed k, only finitely many n with coefficient stopping time k have a different stopping time. **[theorem, 1976]** — [node5](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node5.html)
- Lagarias's Theorem E (1985), "the CST conjecture is nearly true": there is an effectively computable constant such that, for an admissible sequence of a given length, all elements of the corresponding class have stopping time k except possibly the smallest element. The formulas were not rendered in the html. **[theorem]** — [node5](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node5.html)
- Garner, "On the Collatz 3n+1 algorithm", Proc. AMS 82 (1981) 19–22. Per Lagarias's annotated bibliography (entry 71), Garner proves CST whenever kappa(n) < 105,000. The fetched annotation reads "kappa(n) < 105,000 implies kappa(n) <= sigma(n)"; since kappa <= sigma always holds, the intended statement is equality. Terras's methods had covered kappa(n) < 2593. The proof uses the continued fraction of log2 3 and verification of the conjecture for n < 2.0×10^9. — [Lagarias, Annotated Bibliography I, entry 71 (ar5iv, offset 100000)](https://ar5iv.labs.arxiv.org/html/math/0309224); [Garner DOI](https://doi.org/10.1090/S0002-9939-1981-0603593-2)
- Rozier & Terracol, "Paradoxical behavior in Collatz sequences", arXiv:2502.00948 (v1 Feb 2025, v5 17 May 2026), published in **Discrete Mathematics 349 (2026) 115167**. They study "paradoxical" finite sequences that exceed their first term beyond the stopping time, tie this to the Collatz conjecture, and argue that it most likely occurs only finitely many times, "which supports Terras's conjecture". **[theorem + computation, refereed]** — [arXiv:2502.00948](https://arxiv.org/abs/2502.00948)
  - Search snippet of the same paper: there is no paradoxical sequence whose first term is above 4614 and below 2.8×10^19, and the authors conjecture there is none above 4614. I did not see this on the abstract page itself. — [arXiv:2502.00948 (pdf)](https://arxiv.org/pdf/2502.00948)
- Tong Niu, arXiv:2605.13886 (May 2026), claimed three theorems: a sharp finitary form of Terras's parity-vector density, a closed-form count of paradoxical sequences of each length, and density zero of bounded-length paradoxical sequences. It was **withdrawn** in v2 (20 May 2026) as duplicating Rozier–Terracol, who enumerate paradoxical sequences to length 60. — [arXiv:2605.13886](https://arxiv.org/abs/2605.13886)
- Winkler (arXiv:1709.03385, v8 Jul 2026) explicitly does not prove CST. **[unrefereed]** — [arXiv:1709.03385](https://arxiv.org/abs/1709.03385)

### Inferences
- A failure of CST at n is exactly a paradoxical sequence observed at step kappa(n): the coefficient 3^j/2^k is below 1 but T^k(n) >= n. Rozier–Terracol's computation should therefore imply CST for every n in (4614, 2.8×10^19). This is an inference; the paper's exact claim was not checked.
- Theorem E localises all possible CST failures at the **least element** of each class mod 2^k, that is, at n < 2^k. This is the same "least start" object as the project's binary horizon. Any project result on where least starts of survivor classes lie is directly relevant to CST.
- The project's counting results do not address CST. Since #G_s counts coefficient survivors, they hold verbatim whatever the status of CST.

### Gaps
- The exact constant in Lagarias's Theorem E, and whether it has been made explicit or improved after 1985, could not be determined.
- No result after Garner extending the range "kappa(n) < 105,000" was found; one may exist in Rozier–Terracol.

## Q4. Density and large-deviation results; counts of n <= x with long stopping time; unconditional bounds beyond the horizon

### Takeaway
All classical density theorems are statements about natural density at a **fixed** depth k with x → ∞:
- Terras 1976 / Everett 1977: density 1 of finite stopping time.
- Lagarias 1985, Theorem D: an exponential rate with an entropy exponent.
- Dolan–Gilman–Manickam 1987.
- Kuttler 1994: exact density of {T^k(n) > n}.
- Allouche 1979 (theta > 0.869) and Korec 1994 (beta > log 3/log 4 ≈ 0.7925): almost all n have an iterate below n^theta.
- Heppner 1978: an O(x^(1 - delta2)) count at depth floor(log2 x), exactly the horizon.

Model-based results (Lagarias–Weiss 1992, Borovkov–Pfeifer 2000, Kontorovich–Lagarias 2009) are rigorous for the random models but heuristic for 3x+1. Tao (2019/2022) proves only logarithmic-density statements.

**I found no unconditional upper bound for #{n <= 2^t : sigma(n) > t + L} with L > 0 better than the trivial #G_t.** I also found no theorem counting n <= x with sigma(n) > c log x for c beyond the horizon.

### Cited Findings
- Terras (1976) and, independently, Everett (1977): the set of integers with finite stopping time has density one, and the sets of integers with stopping time <= k have limiting densities (Lagarias Theorem A). Terras 1979 corrected the existence-of-density argument. Bibliographic data: Terras, "A stopping time problem on the positive integers", Acta Arith. 30 (1976) 241–252; Terras, "On the existence of a density", Acta Arith. 35 (1979) 101–102; Lagarias, "The 3x+1 problem and its generalizations", Amer. Math. Monthly 92 (1985) 3–23 ([MathWorld, Terras map](https://mathworld.wolfram.com/TerrasMap.html)). **[theorem, refereed]** — [Lagarias 1985, node4](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html); [Bibliography I, Everett entry 57](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Lagarias 1985, Theorem D (Terras): an explicit exponential bound using the entropy H; it "cannot be substantially improved". Kontorovich–Lagarias give the count O(2^(0.94995k)) of non-dropped patterns out of 2^k. **[theorem]** — [node4](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html), [arXiv:0910.1944 (ar5iv)](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Borovkov–Pfeifer (Teor. Veroyatn. Primen. 45 (2000) 386–395; English translation Theory Probab. Appl. 45 (2001) 300–310):
  - a multiplicative random-walk model, with E[sigma_inf(X_0)] = (½ log 4/3)^(-1) log X_0 (6.95212 log X_0) and a normal limit for the normalized total stopping time;
  - per Kontorovich–Lagarias, their Thm 3 extends the Terras density theorem to a general parameter lambda > 0, and their Thm 5 gives a Gaussian limit with error O((log n)^(-1/2)) for the model;
  - they "approximate the asymptotic distributions of stopping times", meaning absorption into {1,2}.

  **[model + theorem]** — [Math-Net.Ru tvp472](https://www.mathnet.ru/eng/tvp472); [Bibliography II (ar5iv)](https://ar5iv.labs.arxiv.org/html/math/0608208); [arXiv:0910.1944](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Allouche (1979): Col_min(N) < N^theta for almost all N, for theta above about 0.869. The fetched text printed "3/2 - log 3/log 2", which is negative; the value 0.869 matches 3/2 - log 2/log 3 = 3/2 - log3 2. Korec (1994) lowered this to theta > log 3/log 4 ≈ 0.7924. Both are for natural density. **[theorem, refereed]** — [Tao, arXiv:1909.03562v7 html](https://arxiv.org/html/1909.03562v7); [Bibliography I, Korec entry 103](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Dolan, Gilman & Manickam (1987): for each k >= 1, the set of m having k distinct iterates below m has density one. — [Bibliography I, entry 50](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Heppner (1978), for Hasse-type maps with m < d^(d/(d-1)), which for 3x+1 means d = 2 and m = 3 < 4: with N = floor(log x/log d), #{n <= x : T^(N)(n) >= n x^(-delta1)} = O(x^(1 - delta2)). This counts at depth exactly log2 x, the binary horizon. — [Bibliography I, entry 84](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Lagarias–Weiss (1992), for their stochastic models:
  - mean steps to 1: alpha0 log n with alpha0 = (½ log(4/3))^(-1) ≈ 6.95;
  - a constant c0 = 41.677... such that almost surely only finitely many m need (c0 + eps) log m steps, while infinitely many need (c0 - eps) log m;
  - they conjecture maximum excursion n^(2+o(1)).

  **[rigorous for the model, heuristic for 3x+1]** — [Bibliography I, entry 112](https://ar5iv.labs.arxiv.org/html/math/0309224); [Kontorovich–Lagarias 2009, Thm 4.1 / Conj. 4.1](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Applegate–Lagarias (Math. Comp. 2003): infinitely many n with sigma_inf(n) >= (29/(29 log 2 - 14 log 3)) log n ≈ 6.14316 log n, and at least c x^(1/60) integers <= x with sigma_inf(n) > 5.9 log n. Both use computer search of 3x+1 trees to depth 60; the expected 6.95212 log n would need depth at least 76. **[theorem, refereed]** — [Bibliography II](https://ar5iv.labs.arxiv.org/html/math/0608208); [Kontorovich–Lagarias Thm 2.3](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Lower bounds for the counts of n <= x that reach 1 or a:
  - Krasikov (1989): x^(3/7);
  - Applegate–Lagarias (1995): x^0.809;
  - Krasikov–Lagarias (2003): pi_a(x) > x^0.841 for a ≢ 0 (mod 3) and x large.

  These are backward-tree/mod-3^k methods. — [Bibliography I entries 7, 105](https://ar5iv.labs.arxiv.org/html/math/0309224); [Bibliography II](https://ar5iv.labs.arxiv.org/html/math/0608208)
- Tao (arXiv:1909.03562; Forum Math. Pi 10 (2022) e12; v6 6 Jul 2026 and v7 16 Jul 2026, changes not identified), Theorem 1.3: for any f with f(N) → ∞, Col_min(N) < f(N) for almost all N in **logarithmic** density. Remark 1.16: upgrading to natural density "seems necessary to strengthen Proposition 1.14". **[theorem, refereed]** — [arXiv:1909.03562](https://arxiv.org/abs/1909.03562), [html v7](https://arxiv.org/html/1909.03562v7)
- Kontorovich–Lagarias (2009), stochastic models survey: the heuristic and model results above. They list as open, for 5x+1 (§7.3), whether only a density-zero set of n has sigma_inf(n)/log n < c. — [arXiv:0910.1944](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Tremblay (arXiv:2007.02344; arXiv:1910.11798) re-derives Terras's F(k) (F(1) = 1/2, F(2) = 1/4) by dyadic sequences. **[unrefereed]** — [arXiv:2007.02344](https://arxiv.org/pdf/2007.02344), [arXiv:1910.11798](https://arxiv.org/pdf/1910.11798)

### Inferences
- Since {sigma > k} is #G_k classes mod 2^k plus finitely many exceptions per class (Terras's Theorem C), for x >= 2^k one has #{n <= x : sigma(n) > k} = x #G_k/2^k + O(#G_k) + (exceptions).
  - For k = c log2 x with c < 1 this gives the count x^(1 - (1-gamma)c + o(1)), so the heuristic exponent is a theorem inside the horizon.
  - At c = 1 (k = t, x = 2^t) the error term equals the main term, leaving only #{n < 2^t : sigma(n) > t} <= #G_t (+ CST exceptions). That is the binary horizon.
  - For k = t + L, L > 0, no source gives anything better than this.
- The project's results go beyond every source found:
  - Corollary 3 of the most-lengths note: M(t,L) = (1 + O(t^(-kappa))) #G_{t+L}/2^L for L <= c log2 t, c < 0.4517, outside a density-zero set of lengths;
  - the decay note: M(t,L)/P(t,L) → 1 at every length for fixed L;
  - the effective version up to L ≈ (log t)^(1/3).

  These are the first statements found of the form "count of n < 2^t with sigma > t + L ~ the density prediction". Their averaging over lengths t is structurally analogous to Tao's averaging over logarithmic scales, which gives log density rather than natural density.
- The heuristic density 2^(-(1-gamma)k) k^(-3/2) is ≈ 2^(-0.05005k), so it decays very slowly. Bounds on the scale of c log x steps beyond the horizon are needed before any consequence for maximal stopping times follows.

### Gaps
- I could not read the explicit formula of Lagarias's Theorem D (image) or the exact Borovkov–Pfeifer stopping-time asymptotic. Their preprint PDF could not be parsed locally because no PDF renderer is installed.
- Feix–Muriel–Rouet (J. Stat. Phys. 1994) appear only through Lagarias's annotation; see Q5.
- Only a limited search was possible for post-2023 papers counting n <= x with sigma(n) > c log x: the search quota ran out midway and one later search was made after it reset. The absence of such a result is "not found", not "verified absent".

## Q5. Equidistribution beyond the binary horizon: distribution of later parities or of T^k(n) mod 2^j for n defined by its first parities; 2-adic or 3-adic Fourier analysis

### Takeaway
Every 2-adic equidistribution theorem found is at or within the horizon (n uniform modulo 2^(cn) with c >= 1, or density/Haar statements):
- Terras's bijection;
- the 2-adic conjugacy and Haar measure;
- Feix–Muriel–Rouet;
- Sinai and Kontorovich–Sinai structure theorems;
- Tao's Prop. 1.9;
- Lagarias–Soundararajan Benford.

The one existing tool that reaches arbitrarily deep is Tao's **3-adic** Fourier decay for Syracuse random variables (n^(-A) uniformly in the frequency), combined with first-passage "approximate transport". It gives logarithmic-density results only, it carries no survivor (stopping-time) conditioning, and it gives no count with a rate.

I found no theorem on the distribution of later parities among n < 2^t with a long survivor prefix, and no exponential-sum estimate over residue classes with long stopping time.

**Verdict: no published result found gives equidistribution of later parities conditional on a long (coefficient) stopping time, for integers below the modulus.**
- A further search (Dec 2026) for parity-vector equidistribution of integers below 2^k found only Winkler's class-structure preprint and unrelated works.
- At the density level, where the starts range over whole residue classes, the question is trivial: by the Haar-measure conjugacy, later parities are exactly uniform.
- The nearest deep tools are Tao's 3-adic results, which carry no survivor conditioning, give logarithmic density and provide no rate for such counts.

— [search result: arXiv:1709.03385](https://arxiv.org/abs/1709.03385); [arXiv:2402.03276](https://arxiv.org/pdf/2402.03276)

### Cited Findings
- 2-adic extension: the extended map preserves 2-adic Haar measure, is ergodic, and is conjugate to the full 2-adic shift (and the 5x+1 extension is conjugate to it as well). Every finite parity pattern therefore has exact Haar measure 2^(-k). This is "trivial equidistribution" at the density level. — [Kontorovich–Lagarias §10](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Monks–Yazinski (2004): Aut(T) = {id, Omega = Phi o V o Phi^(-1)} with V(x) = -1 - x; {1,2} is the only self-conjugate cycle. Bernstein–Lagarias study the inverse conjugacy map Phi. — [Bibliography II](https://ar5iv.labs.arxiv.org/html/math/0608208)
- Rozier, "Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding" (arXiv:1805.00133, v6 2025): a new formula for the inverse transform (the parity sequence → 2-adic point map) and self-similarity via functional equations. **[journal status not verified]** — [arXiv:1805.00133](https://arxiv.org/abs/1805.00133)
- Feix, Muriel & Rouet (1994), per Lagarias's annotation entry 60: after k iterations from a fixed residue class mod 2^k, T^k(n) is uniformly distributed mod 2^k, and the 2^k × 2^k transition matrices satisfy (M_k)^k = J_{2^k} (all entries 2^(-k)). — [Bibliography I, entry 60](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Kontorovich–Sinai (2002) and Sinai (2003), as restated by Kontorovich–Lagarias:
  - the first k 2-adic valuations are periodic in n with period 6·2^s, where s is their sum (Thm 5.1);
  - U^(k) maps the progressions to progressions of difference 6·3^k (Thm 5.2);
  - the valuations are i.i.d. Geom(1/2) in "Pi-natural density" (Thm 5.3);
  - log-trajectories converge to Brownian motion with drift (Thm 5.5);
  - (r_k/3^k, delta_k) is asymptotically uniform (Thm 5.7).

  These are all within the horizon. — [Kontorovich–Lagarias §5](https://ar5iv.labs.arxiv.org/html/0910.1944); [Bibliography II](https://ar5iv.labs.arxiv.org/html/math/0608208)
- Tao (2019/2022):
  - **Prop. 1.9**: the n-Syracuse valuation vector is close in total variation to i.i.d. Geom(2), with error about 2^(-c1 n), provided N is roughly uniform modulo 2^(n') with n' >= (2 + c0) n. This is control "for times n up to a small constant multiple of log N" only.
  - **Prop. 1.14** (fine-scale mixing): an oscillation bound ≪_A m^(-A) for Syrac(Z/3^n Z) for 1 <= m <= n.
  - **Prop. 1.17** (Fourier decay): for n >= 1 and xi in Z/3^nZ not divisible by 3, |E e^(-2 pi i xi Syrac(Z/3^n Z)/3^n)| ≪_A n^(-A), "uniform in the parameters n >= 1 and xi". The proof uses a two-dimensional renewal process and a union of triangles for each frequency.
  - The deep reach comes from approximate transport of first-passage measures across scales, in logarithmic density.

  — [Tao html v7](https://arxiv.org/html/1909.03562v7); [abs](https://arxiv.org/abs/1909.03562)
- Lagarias–Soundararajan (2006): quantitative Benford's law for the first N iterates; discrepancy below 2N^(-1/36) except for an exceptional set of size at most c(B) N^(-1/36) X. Kontorovich–Miller (2005): Benford's law for ratios of iterates in a double limit, using Baker's theorem. — [Bibliography II](https://ar5iv.labs.arxiv.org/html/math/0608208)
- Rozier, "The 3x+1 problem: a lower bound hypothesis" (arXiv:1510.01610, v4 Nov 2016, "to appear in Functiones et Approximatio"): a **hypothesis** that the first terms of finite sequences with given length and number of odd terms have a lower bound depending on the binary entropy of the "ones-ratio". It implies upper bounds for total stopping time and maximum excursion and agrees with all computations. **[conjecture]** — [arXiv:1510.01610](https://arxiv.org/abs/1510.01610)
- Siegel, "(p,q)-adic Analysis and the Collatz Conjecture" (arXiv:2412.02902): a Fourier-analytic program on (p,q)-adic functions attached to Collatz-type maps. Content not examined. **[unrefereed]** — [arXiv:2412.02902](https://arxiv.org/pdf/2412.02902)

### Inferences
- Taken together, the sources show that no published equidistribution statement concerns n restricted to an interval [0, 2^t) **and** to a survivor class of length t, for parities beyond position t. The project's continuation, most-lengths and decay notes appear to be the only results of this type. They use Fourier coefficients of 2-adic points X_w of survivor classes, the Erdős–Turán inequality and averaging over t, up to L ≈ c log t on almost all t and L ≈ (log t)^(1/3) at every t.
- Tao's Prop. 1.17 is the closest structural analogue to the conjecture in Section 10 of the project's continuation note (decay of the survivor-class exponential sums F_{t,k}(h;L) at the specific frequencies h·3^(-k)). The analogy has three parts:
  - Tao bounds the characteristic function of a 3-adic sum of 2^(-a_i)-weighted powers of 3 under i.i.d. geometric a_i.
  - The project needs a 2-adic sum of 3^(-k_i)-weighted powers of 2 under the survivor conditioning, a random walk conditioned to stay above a line of irrational slope.
  - Tao's renewal/"triangle" argument is the natural template. The survivor conditioning (a Doob-type conditioning of a negative-drift walk) is the new ingredient that no source handles.
- Rozier's lower bound hypothesis is the literature's closest statement about where the least start of a parity-vector class lies, which is the binary-horizon question. It is an unproved hypothesis, phrased with entropy, and it would bound total stopping times.

### Gaps
- I could not check the v6/v7 (July 2026) changes to Tao's paper.
- I found no survey after 2009 of exponential sums over Collatz residue classes; the search quota was exhausted.
- Wirsching's LNM 1681 (1998) 3-adic predecessor-density analysis was not reached (it lies in the truncated part of Bibliography I). It may contain relevant 3-adic equidistribution machinery for the backward direction.

## Q6. Heuristics and conjectures on the maximal (total) stopping time of n <= x, and what is proved

### Takeaway
The Lagarias–Weiss constant 41.677... (natural log, steps of the shortcut map T) is a prediction for the maximal **total** stopping time sigma_inf(n) (time to reach 1), not for the stopping time sigma(n) (first drop below n). It is a theorem for the repeated-random-walk model and a conjecture for 3x+1. Proved towards it: infinitely many n with sigma_inf(n) >= 6.14316 log n (Applegate–Lagarias 2003). For the first-drop stopping time I found no published constant. The density #G_k/2^k ≈ 2^(-(1-gamma)k) suggests max_{n <= x} sigma(n) ≈ log2 x/(1 - gamma) ≈ 19.98 log2 x ≈ 28.8 ln x (an inference, not sourced).

### Cited Findings
- Lagarias–Weiss (1992), "two stochastic models": c0 = 41.677..., "almost surely only finitely many m need (c0 + eps) log m steps, while infinitely many need at least (c0 - eps) log m"; mean alpha0 log n with alpha0 ≈ 6.9. — [Bibliography I, entry 112](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Kontorovich–Lagarias (2009):
  - gamma_RRW ≈ 41.677647 is the unique root above 6.952 of gamma·g(1/gamma) = 1 (Thm 4.1, rigorous for the repeated random walk);
  - Conjecture 4.1 extends it to 3x+1;
  - the branching-process model also gives gamma_BP ≈ 41.677647 (Thm 6.4, heuristic for 3x+1);
  - maximum excursion: rho_RRW = 2 (Thm 4.3), with Conj. 4.2 for 3x+1;
  - mean 6.95212 log n.

  — [arXiv:0910.1944 (ar5iv)](https://ar5iv.labs.arxiv.org/html/0910.1944)
- Applegate–Lagarias (2003): sigma_inf(n) >= 6.14316 log n infinitely often, and at least c x^(1/60) integers <= x with sigma_inf(n) > 5.9 log n. The trivial bound is log n/log 2. **[theorem]** — [Kontorovich–Lagarias Thm 2.3](https://ar5iv.labs.arxiv.org/html/0910.1944); [Bibliography II](https://ar5iv.labs.arxiv.org/html/math/0608208)
- Merlini–Sala (1999), heuristic: the longest orbits take at most about 67.1 log n steps, with tree-growth constant ≈ 1.2637 (as does Nivergelt 1975, alpha = ½(1 + sqrt(7/3))). This **conflicts** with the 41.677 prediction; the step conventions may differ. — [Bibliography I, entries 125, 134](https://ar5iv.labs.arxiv.org/html/math/0309224)
- Eliahou, Fromentin & Simonetto, "Is the Syracuse falling time bounded by 12?" (arXiv:2107.11160, 2021):
  - glide records are maintained by Roosendaal and are complete to at least 2^60; there were 34 at the time;
  - stopping-time records coincide with glide records, verified to 2^32;
  - they conjecture that the number of "jumps" of length ell = binary length needed to fall below n is bounded (sft(n) <= 12 for n ≡ 3 mod 4; ft(n) <= 4 for n >= 2^500);
  - all known glide records have ft <= 15 and sft <= 10;
  - nothing is proved beyond computations.

  **[conjecture/computation]** — [arXiv:2107.11160 (ar5iv)](https://ar5iv.labs.arxiv.org/html/2107.11160)
- A 2025 paper citing heuristics uses alpha = 41.677... + eps for the total stopping time and beta = 2 + eps for the excursion. — [arXiv:2502.00948](https://arxiv.org/pdf/2502.00948)

### Inferences
- The ft conjecture of Eliahou et al. says that ft(n) jumps of log2 n steps suffice. If true, it gives sigma(n) <= C log2 n for all n with C ≈ 12–16 in jumps, consistent in order of magnitude with the density heuristic constant 1/(1 - gamma) ≈ 20 (in shortcut steps per bit). The two are not directly comparable, because ft counts jumps of length ell while the heuristic counts steps.
- Any proof that max_{n<2^t} sigma(n) <= C t would require controlling the survivor-class least starts at depth L ≈ (C - 1) t beyond the horizon. That is linear depth, far beyond the logarithmic depth reached by the project (c log t) or by any source found.

### Gaps
- No source found states a predicted constant for the maximal **first-drop** stopping time; the figure 19.98 log2 x above is my inference.
- Roosendaal's glide-record values were not fetched, so the inference cannot be compared numerically here.
- The convention mismatch between Merlini–Sala's 67.1 and Lagarias–Weiss's 41.677 is unresolved.
