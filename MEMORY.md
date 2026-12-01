# Collatz project memory

## Memory files (read this first)

On 2026-11-21 this memory was split across several files so that each stays
well below tool read limits. All text was moved verbatim; nothing was
deleted or reworded. This file holds the current status and standing
context. The numbered archives are historical, numbered oldest first.
Newer entries, source files and verification records take precedence.

| File | Dates | Contents |
|---|---|---|
| [MEMORY.md](MEMORY.md) | 2026-11-21 to 12-01 | Current status; 2026-12-01 Claude lane (Lean KERNEL PROOF of the two-sided ballot bounds; an EFFECTIVE rate at every length from Yu's theorem, with a bound below the sieve count; decay of the survivor coefficients at EVERY length, ineffective; two-sided ballot bounds for survivor classes); 2026-11-30 Claude lane, two milestones (digit-run lineages of h*3^-n with the subspace-theorem bound; survivor count for most lengths: record, referee, docs; new Mac build notes; pair-swap route for every-length decay); 2026-11-27 Claude lane, two milestones (survivor collision criterion with the family of additive constants; survivor binary continuation: exact structure and certified cancellation); concurrent Claude lane (first-passage count kernel theorem, power-saving descent, natural-density review); latest Codex milestone (central record residue response); standing context at the end |
| [MEMORY_8.md](MEMORY_8.md) | 2026-11-21 | Previous 2026-11-21 milestones: fair record transfer back to first-passage distortion without a time cap |
| [MEMORY_7.md](MEMORY_7.md) | 2026-11-20 to 11-21 | Superseded headers: central-moment barrier back to profinite ergodicity |
| [MEMORY_6.md](MEMORY_6.md) | 2026-10-21 to 10-26 | Handoff chain: 10-26 even-exit pause back to the 10-21 negative-cycle handoff |
| [MEMORY_5.md](MEMORY_5.md) | 2026-10-14 to 10-15 | Return-ladder handoff: the top memory as of 2026-10-15 |
| [MEMORY_4.md](MEMORY_4.md) | 2026-10-14 to 10-15 | Dated log: pre-arrival costs to residue-20 visits |
| [MEMORY_3.md](MEMORY_3.md) | 2026-10-13 to 10-14 | Dated log: gap-boundary corrections to signed arrival windows |
| [MEMORY_2.md](MEMORY_2.md) | 2026-10-12 to 10-13 | Dated log: uniform predecessor approximation to return-image moments |
| [MEMORY_1.md](MEMORY_1.md) | 2026-10-08 to 10-12 | Base memory (resume list, established structure, mask rank) and the dated log from 2026-10-08 |

To find a topic across all parts: `grep -n "keyword" MEMORY*.md`.

Maintenance: add new milestones at the top of this file, as before. When
this file grows past about 100 KB, move its oldest whole milestone blocks
verbatim into a new archive with the next number (MEMORY_9.md, then
MEMORY_10.md, ...), so existing archive numbers never change. Then add a
row to this table and link the new part from the previous newest part.
Keep the standing-context section at the end of this file.


2026-12-01 CLAUDE LANE, SIXTH ITEM (same session, same goal):
LEAN KERNEL PROOF OF THE TWO-SIDED BALLOT BOUNDS.
STATUS: THE CONJECTURE REMAINS UNRESOLVED.

Jean installed Lean on this Mac on 2026-12-01 (Homebrew elan-init,
elan 4.5.0; toolchain leanprover/lean4:v4.33.1, the one in
lean-toolchain). There is NO default toolchain: `lean` works only with
the repo as working directory. To compile a scratch file, run
`cd <repo> && lean /absolute/path/File.lean` (never `-o` into the repo).
All 186 Lean files of the repo are core Lean, no Mathlib, no lakefile.

Files: lean/SurvivorBallotBounds.lean (about 1860 lines, compiles in a
few seconds), lean/SurvivorLocalLaw.lean (about 250 lines),
src/lean_kernel.rs (shared checker, six unit tests),
results/survivor-ballot-bounds/axioms.txt and
results/survivor-decay-every-length/axioms.txt (Lean's output).
Run: cargo run --release --locked --bin verify-survivor-ballot-bounds
(about 11 s) and ... --bin verify-survivor-decay-every-length (7 s), or
`lean lean/SurvivorBallotBounds.lean`, `lean lean/SurvivorLocalLaw.lean`.

THE CHECKER, AND WHAT NOT TO CLAIM ABOUT IT. Two referees each built
hostile Lean files that an earlier version of the check accepted (forged
output behind a silenced warning; comment markers hidden in strings; a
rogue `LE Nat` instance; an unexpander; an open outer namespace with
`_root_` decoys). DO NOT describe the check as a defence against hostile
Lean files or as "not trusting what the file prints". It is a check of
ONE file: src/lean_kernel.rs accepts only the Lean file whose SHA-256 is
the constant LEAN_SHA256 in the calling verifier, then (i) checks the
Lean version against lean-toolchain, (ii) static checks: outside
comments no `"`, no «», no `#`, no `@[`, none of 44 words (sorry, axiom,
native_decide, set_option, import, open, local, notation, macro, syntax,
elab, class, inductive, _root_, ...), every `instance` is Decidable, one
namespace block, (iii) compiles a temp copy + its own `#check`,
`set_option pp.all true in #check`, `#print axioms` per root, (iv)
compares each statement with LEAN_ROOTS and the SHA-256 of each pp.all
statement, (v) allows only propext / Classical.choice / Quot.sound,
(vi) kernel-evaluated spot values (`by decide +kernel`) against native
counts. TO CHANGE A LEAN FILE: edit it, re-read it, then run the
verifier with --lean-constants (for example
./target/release/verify-survivor-ballot-bounds --lean-constants); it
prints LEAN_SHA256 and LEAN_ROOTS for the file as it is; paste them over
the constants in that verifier, rebuild and run. New root theorems must
first be added by name to LEAN_ROOTS (any statement) and to the
`#print axioms` footer of the Lean file. The meaning of the statements
rests on reading the definitions.

REFEREES of the Lean work (independent model agents, own code):
(1) first version of the ballot file (11 roots): proves the bounds of
Theorem 1 as described; no statement vacuous; Lean m = note's m for all
classes with s <= 60. (2) the local-law file: sound, one_probability is
part 1 of Lemma 7. Both found checker weaknesses (above), now fixed and
the notes corrected. NOT YET READ by a referee: the generalised core
`Walk`, the walk read backwards (rballot_*, goodRotR*), N_begin_one, and
the final version of the checker.

KERNEL PROVED (all lengths, natural numbers only):
- ballot_bounds / m_unique: for j < s with 2^s < 3^j there is exactly one
  m >= 1 with 3^(m-1) 2^s < 3^j 2^(m-1) and 3^j 2^m < 3^m 2^s, and
  m * choose s j <= s * G s j and (j+1) * G s j <= m * choose s j.
  m_is_largest / m_note_form: this m is the largest n >= 1 with
  2^(s+1-n) < 3^(j+1-n) (for n <= j+1, n <= s+1), the note's definition.
  (G s j = number of Boolean lists of length s with j trues all of whose
  nonempty prefixes have 2^len < 3^ones; choose by Pascal's rule.)
- goodRot_lower, goodRot1_upper (every word, every length): with Gamma
  survivor rotations, 3^j 2^Gamma <= 3^Gamma 2^s; with Gamma_1 of them
  ending in a one, 3^Gamma_1 2^s <= 3^j 2^Gamma_1.
- Walk.good_count_lower / Walk.good1_count_upper: the cycle lemma for
  ANY periodic sequence of positive naturals W with up-step ratio p/q > 1
  (q W(i+1) = p W(i)), decreasing down-steps and period ratio Q/P > 1:
  Q q^Gamma <= p^Gamma P and p^Gamma_1 P <= Q q^Gamma_1.
- rballot_lower / rballot_upper' (the walk read backwards = Theorem 5 of
  the decay note for u = 1, d = beta - 1; one = U, zero = D): with
  GR A B = number of words with A ones, B zeros, every prefix
  3^(zeros) < 2^(length), and 2^(m-1) 3^B < 2^(A+B) < 2^m 3^B:
  m choose(A+B, A) <= (A+B) GR A B and (A+1) GR A B <= m choose(A+B, A).
NOT formalised: Corollaries 2-4, m = floor(eta/(beta-1)) + 1 with reals,
arbitrary real steps, existence/uniqueness of m for the backwards walk,
Lemma 6 (completions), anything else.

HOW (useful for the next formalisation):
- Heights k*log2(3) - i are modelled by W i = 3^(ones i) * 2^(N - i) for
  a fixed N >= 3s: plain Nat order, an up-step is 2*W(i+1) = 3*W(i), a
  down-step 2*W(i+1) = W(i), a period 2^s * W(i+s) = 3^j * W(i). `omega`
  then does all order reasoning, treating products of powers as atoms.
- Next good index = last minimiser of W on an interval (no need for
  distinct heights). Lemma B by multiplying 2 W(g') <= 3 W(g) along the
  good indices with an invariant "2^c * W(L) <= 3^c * W(g0)".
- Rotation defined as (List.range n).map (fun i => ext w (g + i)) with
  ext w i = w.getD (i % n) false: all index reasoning is mod arithmetic.
- Double counting via List.perm_ext_iff_of_nodup + Perm.countP_eq; sums
  as hand-rolled lsum / gsum.
- Core Lean 4.33 facts: hypotheses declared with `variable` are NOT
  included unless used in the statement (pass them as explicit
  arguments); `ac_rfl` proves product rearrangements; `rw [Nat.pow_add]`
  rewrites too much, state the instance first; List.take_add_one,
  getElem?_append, perm_ext_iff_of_nodup, Pairwise.filter exist;
  List.Nodup.filter and List.Nodup.map_on do not.

SECOND LEAN FILE (same day): lean/SurvivorLocalLaw.lean (about 240
lines), part 1 of Lemma 7 of the decay note for ALL states:
one_probability: (a'+1) * N s k (a'+1+z) (a'+1) <= (a'+1+z) * [count of
completions that begin with a one]; via ratio_adjacent:
(a'+1) * N s k n (a'+1) <= (z+1) * N s (k+1) n a' for a'+1+z = n, proved
by induction on n with the first-letter recursion (N_succ_zero,
N_succ_succ). This inductive proof is shorter than the note's injection.
comp_iff links the letter-by-letter definition of completions to the
prefix description. The decay verifier now runs Lean too (6 roots, 82
completion counts of the classes (8,6), (9,7) evaluated by the kernel).
SHARED CHECKER: src/lean_kernel.rs (new module of the lib crate, two
unit tests) holds the hardened check; both verifiers call it and pin its
hash. Spot values use `by decide +kernel` (plain `decide` hits
maxRecDepth for the custom Decidable instance and is 10x slower).

THE GENERAL CORE IS DONE (structure `Walk`, see above). NEXT IDEAS:
Lemma 6 of the decay note (completions between the two ballot bounds):
needs list reversal to map completions to backwards-positive words, the
injection "put q ones in front", and binomial comparisons; then Lemma 5
of the effective note. A referee pass on the unread Lean parts.


2026-12-01 CLAUDE LANE, FIFTH MILESTONE (same session, same goal):
AN EFFECTIVE RATE FOR THE SURVIVOR COEFFICIENTS AT EVERY LENGTH.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo for this milestone, no new crate.

Files: docs/SURVIVOR-DECAY-EFFECTIVE.md,
  src/bin/verify-survivor-decay-effective.rs,
  results/survivor-decay-effective/{finite-checks.json,verification.json},
  one README row, ATTEMPT paragraphs, one reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-survivor-decay-effective (about 1 s, 400 MB).
  Re-run after ANY edit of the note or the verifier.

WRITTEN (effective; the subspace theorem is NOT used; rests on the decay
note's Proposition 3 and Lemmas 4, 6, 7, 9-11, on Lemma 1 of the lineage
note, the ballot bounds, (1.2)/(3.5) of the count note, Robbins,
Hoeffding, and K. YU'S THEOREM on linear forms in p-adic logarithms):
- Lemma 4: every run [a,b] of h*3^(-n), n >= 3, has
  b + 1 < C_1 max(a, log2 h, 1) log n, C_1 = 1.17e11. No exceptional
  runs, uniform in h. From Yu (Forum Math. 19 (2007), p. 190) as QUOTED
  by Gherga-Siksek, arXiv:2207.14492, Thm 5.4: for nonzero rationals,
  v_p(prod alpha_i^b_i - 1) < (16e)^(2m+2) m^(5/2) log(2m) log 2 *
  p/(log p)^2 * prod max(h(alpha_i), 1/(16e^2)) * log B, B = max|b_i| >= 3;
  p = 2 allowed, no independence needed. The original was not opened.
- Lemma 5 (local law, polynomial constant): at a state with H >= eta+2,
  P(next letter is 0) >= 1/(1 + rho_0(q)), rho_0(q) = 7 j_0(q) + 6q + 25,
  j_0(q) = least j with (3/2)^j >= (3(1+q))^q. Via the EXACT identity
  N(s+1,k+1)/N(s+1,k) = sum_j P(a uniform completion from (s+1,k) begins
  with j ones) = expected number of leading ones. (Lemma 7 of the decay
  note had a constant exponential in q.)
- Lemma 6 (bulk on a long range): for n_0 >= 50(R+3), t >= 2 n_0,
  P(some s in [t/2, t-n_0] has H_s < eta+5 or H_s > (t-s)/2 - 2)
  <= c_1(R)/sqrt(n_0 - 1) + 21 t e^(-n_0/21),
  c_1(R) = 57 (R+5.2)(2.71R+12.3)(2R+7) 25^(R+1).
- Lemma 7 (trials): a deep stretch stays in one lineage (common top), so
  by Lemma 4 it lowers the depth by at most the factor
  Lambda = C_1 log(t+2); hence every survivor has
  J = floor(log((t-1)/(6 n_0)) / log Lambda) close positions between
  position t/2 and t - n_0 - 3, spaced by >= 3.
- Theorem 1: for n_0 >= 50(R+3), t >= 8 n_0, odd |h| <= 2^n_0,
  1 <= L <= n_0, r0 <= R: |F_(t,K)(h;L)|/#G_(t,K) <=
  c_1(R)/sqrt(n_0-1) + 21 t e^(-n_0/21) + lambda_R^J. (Also a second
  proof of decay at every length without the subspace theorem.)
- Theorem 2: E_t(h;L) <= eps_t = 40 (R_t+1)(beta-1)^(R_t+1) for
  |h| <= 2^sqrt(t), L <= sqrt(t), where J_t =
  floor(log(sqrt(t)/7)/log(C_1 log(t+2))) and R_t is the largest R with
  1e4 (R+1)^3 log^2(6R+9) <= J_t. R_t ~ 0.0766 (log t)^(1/3)/log log t.
- Corollary 3: if eps_t <= 2^-10 then |M(t,L)/P(t,L) - 1| <=
  6 eps_t^(1/10) for 1 <= L <= (1/10) log2(1/eps_t).
- Lemma 8 (added later): for s >= 500,
  0.4266 * 2^(gamma s)/s^(3/2) <= #G_s <= 80.3 * 2^(gamma s)/s^(3/2), so
  P(t,L) <= 190 * 2^(-(1-gamma)L) #G_t. In truth #G_s s^(3/2)/2^(gamma s)
  is between 9.66 and 10.97 for 500 <= s <= 2000.
- Corollary 4 (added later; BELOW THE SIEVE COUNT): M(t,L) is
  nonincreasing in L, so for L_t = floor(log2(1/eps_t)/10) and EVERY
  1 <= L <= infinity: M(t,L) <= 760 * 2^(-(1-gamma) min(L, L_t)) #G_t.
  The sieve gives only M(t,L) <= #G_t. The factor tends to zero, slower
  than any power of t; the exponent gamma is NOT improved; first below
  the sieve count at log t = 1.96e18 (L_t = 192). Checked by a second
  independent model referee (own exact code): proved; it corrected one
  false sentence about the rate and four minor points.

CERTIFIED (exact integers): rho_0 table; Lemma 5 at 218,336 states of 22
classes (identity, 10,694,560 tail inequalities, rho <= rho_0; largest
rho 2.863, so P(zero) >= 0.258 in truth); Lemma 6's counting
inequalities on six ranges (t = 1200..2400): largest n^(3/2) mu at a low
state 310..650 against bounds 6e4..8.5e7; exact P(leave bulk) 0.49, 0.31,
0.20 for n_0 = 150, 300, 600 (about 5.5/sqrt(n_0)). Floating point: the
numeric inequalities between constants; runs data (largest
(b+1)/(max(a,log2 h,1) log n) on the grid is 2.885, so C_1 = 3 would do
there); the sizes table.

REFEREE (independent model agent, own exact Python, 30 tool runs; not a
human): NO ERROR, NO SUBSTANTIVE GAP; judged Theorems 1, 2 and
Corollary 3 proved given the cited results and the quoted form of Yu's
theorem. It confirmed the quotation against the LaTeX source of
arXiv:2207.14492 (no hypothesis on p, none on independence; Yu's original
is paywalled and was not read). It checked Lemma 5 on 33 classes outside
the grid (56,930 states; largest rho 3.219 at t = 160), Lemma 6 on six
other ranges, and simulated Lemma 7 on real digits (empirical Lambda
2.0). Ten MINOR findings, all fixed (wording of two summary bullets;
dependency list; "at least j ones"; the high states use ONE Hoeffding
bound per s; the O(1) in the lineage theorem; one unjustified trivial
step in Corollary 3; the label of the last sizes column; numeric
inequalities that the note called checked are now asserted by the
verifier, as is the first inequality of (4.1); which t the products
belong to). Fixes not re-read.

SIZES (do not oversell): J_t >= 48278 needs log t >= 3.93e6; eps_t < 1
needs log t >= 3.2e10 (t has 1.4e10 decimal digits); Corollary 3 needs
log t >= 4.7e11. No power saving. Depth at most about (log t)^(1/3).

DO NOT CLAIM OR RETRY:
- Not testable by any computation; the verifier checks counting lemmas.
- The value of C_1 rests on a secondary quotation of Yu's theorem.
- Nothing at depth proportional to t; verbatim for 3x-1; no orbit.

THE "LEVELS" PICTURE (heuristic, worked out this session; explains why
the rate is stuck at the Diophantine input):
Along a lineage, r = (depth of the scan point) - (bottom of its run)
equals H_p - H_* + O(1), where H_p is the walk's height and H_* a
constant of the lineage. So in height coordinates every lineage is a
horizontal LEVEL H_*, alive for a range of columns; its top rises with
slope beta per column, so the walk can enter a lineage only through its
top and leave only through its bottom or when the lineage dies (then the
next column alternates and gives a bottom point). Each run is born as a
run of length 1-2 at its top and grows by beta per column while 3 | q.
The walk is silenced exactly while it is >= 2 above the nearest level
below it. Heuristically levels are dense (every O(1) heights) and the
gains happen every few steps (rate 2^(-0.07 t) observed). The only
proved facts about the sparsity of levels are: subspace theorem (a
lineage's height extent is <= eps*t; ineffective) and Yu (extent
<= C_1 * depth * log t; only useful near the end of the corridor, one
trial per multiplicative scale). A power saving would need: no run of
length > t^(1/2 - delta) along the corridor, i.e.
v_2(3^n q - h) <= a + t^(1/2-delta) for |q| ~ 2^a: far beyond known
results. A purely probabilistic bound on stretch lengths does NOT work:
after a bottom position the scan can land arbitrarily deep in a long
run, and a random walk's longest excursion above a level is of order t.

NEXT IDEAS:
(a) Lean proof of the ballot bounds: DONE, see the sixth item above.
    Still open: the identity of Lemma 5 and the general-step version.
(b) A referee pass by a human on the five notes.
(c) Any improvement of the rate needs new Diophantine input on runs of
    h*3^(-n) (see the levels picture); do not look for it in the walk.


2026-12-01 CLAUDE LANE, FOURTH MILESTONE (same session, same goal):
DECAY OF THE SURVIVOR COEFFICIENTS AT EVERY LENGTH.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo for this milestone, no new crate.

Files: docs/SURVIVOR-DECAY-EVERY-LENGTH.md,
  src/bin/verify-survivor-decay-every-length.rs,
  results/survivor-decay-every-length/{finite-checks.json,verification.json},
  one README row, ATTEMPT paragraphs, one reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-survivor-decay-every-length (about 2 s, 240 MB).
  Re-run after ANY edit of the note or the verifier.

WRITTEN (ineffective; rests on Theorem 5 of DIGIT-RUN-LINEAGES, i.e. the
p-adic subspace theorem, on Theorem 1 of SURVIVOR-BALLOT-BOUNDS, on (3.5)
of SURVIVOR-COUNT-MOST-LENGTHS, Robbins' binomial bounds and Hoeffding):
- Theorem 1: h odd, L >= 1, R >= 0: max over kmin(t) <= k <= kmin(t)+R of
  |F_(t,k)(h;L)|/#G_(t,k) -> 0; hence E_t(h;L) -> 0 for every h not
  divisible by 2^L and S_t(h;L) -> 0. EVERY length, no averaging.
- Corollary 2: for fixed L, M(t,L)/P(t,L) -> 1 at every length.
- Proposition 3 (pairing inequality, exact, any adaptive rule):
  |F_(t,k)|/#G_(t,k) <= E prod gamma over free swappable pairs; 2^f words
  per profile; given the revealed symbols the rest is a uniform completion.
- Lemma 4: a free swappable pair at a run bottom has gamma <= 2^(-1/2).
- Theorem 5 (ballot bounds for general steps u, d): m = ceil(theta/u),
  m C(A+B,A)/(A+B) <= W <= m C(A+B,A)/(A+1).
- Lemma 6: completions N(s,k) <= (ceil(theta)+q) C(n+q,a)/(z+q+1) and
  >= ceil(theta) C(n,a)/n if theta = H - eta > 0 (q = ceil(eta)).
- Lemma 7: P(next=1) >= a/n; P(next=0) >= 1/(1+C(eta)) for
  eta+2 <= H <= n/2, C(eta) = 14(4+q)(1+eta)(3(1+q))^q.
- Lemma 8: mu(some s in [t/3,2t/3] has H_s < H0 or H_s > (t-s)/2-2) -> 0
  (low states: O(H0^3/sqrt t); high states: Hoeffding).
- Lemmas 9-12: alternation on the WHOLE range [a,b] after a run with
  3 not | q; rule "pair iff the point is a run bottom"; a deep stretch
  (r >= 2) stays in one lineage, loses one depth per step, so has at most
  b-a+1 <= eps*t positions for t >= t1(h,L,eps).
- Section 5: trials at close positions spaced by 3, success probability
  >= p* = c0^2/(2 beta) given the past, M = floor(1/(4 eps)) - 1 trials,
  binomial domination, bound mu(B^c) + lambda^M.

CERTIFIED: Theorem 5 for the reversed walk (113,456 classes, A+B <= 600;
1,793,846 words up to length 20); Lemmas 6-7 at every state of 16 classes
(t = 60, 120, 200, 300; r0 <= 3): least P(0) 0.258..0.380, least P(1)
0.318..0.372; probability of leaving the bulk in the middle 0.948, 0.839,
0.784, 0.662 for r0 = 0 (so the regime of the proof is far beyond
computation); scans of every survivor of lengths 14, 18, 22 for
h in {1,3,5,7}, L in {1,2}; Lemma 9 for 2,799,031 runs; pairing bounds
|F_(t,kmin)(h;1)| <= 2^(-x) #G: x = 2..3, 6, 13, 27, 55 at t = 50, 100,
200, 400, 800 (h = 1, 3, 5), rate about 2^(-0.069 t). True values (float
scratch) are near 2^(-t/2): 2^-46 at t = 100.

REFEREE (independent model agent, own Python, 26 tool runs; not a human):
NO ERROR, NO SUBSTANTIVE GAP; judged Theorem 1 and Corollary 2 proved by
the text given the cited results, at every large t with no averaging. It
verified Proposition 3 (parts 1-3 and the inequality) from the definition
for all t <= 14 and four rules, Lemmas 6-7 at 235,663 states, Lemmas 9-11
on digits and scans, the domination argument, and every table entry.
Seven MINOR findings, all fixed (index range in the proof of Lemma 6; the
unused hypothesis H <= n/2 in Lemma 7(2); scope of Lemmas 10-12; status
wording; two sentences of Section 6; the pairing table is an upper bound
for the right side of Proposition 3; verifier coverage, now including the
same-lineage check and the stretch-length bound). Fixes not re-read.
Its side computations (not in the record): the right side of Proposition
3 with the true factors is 2^-6.2, 2^-14.9, 2^-31.6 at t = 50, 100, 200
(h = 1); the union bound of Lemma 8 is about 400/sqrt(t), below 1 only
for t of order 1e5; for R = 0, p* is about 1e-9.

DO NOT CLAIM OR RETRY:
- No rate, no threshold: ineffective. The bulk event still fails with
  probability 2/3 at t = 300.
- Depth L is FIXED. Nothing at depth proportional to t; the survivor
  exponent is unchanged. Holds verbatim for 3x-1. No orbit controlled.
- The pairing bound's certified rate (0.069) is a property of the
  inequality, not of the coefficients.

HOUSEKEEPING DONE AFTER THE REFEREE REPORT: dated "Update, 2026-12-01"
pointers to the decay note were added to DIGIT-RUN-LINEAGES (summary and
Section 6), SURVIVOR-COUNT-MOST-LENGTHS (limits bullet) and
SURVIVOR-BINARY-CONTINUATION ("Open" bullet), and their verifiers were
re-run so the pinned hashes match (finite checks unchanged). If the
continuation record's timestamp is older than 2026-12-01T01:10Z, its
re-run did not finish: run verify-survivor-binary-continuation again
(about 15 minutes on this Mac).

NEXT IDEAS:
(a) EFFECTIVE slow rate from Yu's theorem: DONE, see the fifth
    milestone above (the rate is exp(-(log t)^(1/3)/(30 log log t)), and
    the argument had to be rearranged).
(b) Uniformity in L up to L <= t looks available in Theorem 1 (the walk
    does not depend on L); Corollary 2 would still need rates.
(c) A referee pass on the fixes; Lean proofs of the ballot bounds (the
    cycle-lemma argument is short and elementary).


2026-12-01 CLAUDE LANE, THIRD MILESTONE (same session, same goal):
TWO-SIDED BALLOT BOUNDS FOR SURVIVOR CLASSES.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.

Files: docs/SURVIVOR-BALLOT-BOUNDS.md,
  src/bin/verify-survivor-ballot-bounds.rs,
  results/survivor-ballot-bounds/{finite-checks.json,verification.json},
  one README row, one ATTEMPT paragraph, one reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-survivor-ballot-bounds (about 1 s). Record 2026-12-01T00:42Z,
  hashes matched then. Re-run after any edit of the note or verifier.

WRITTEN: Theorem 1: for 1 <= j < s, 3^j > 2^s, eta = j*beta - s,
m = floor(eta/(beta-1)) + 1: m C(s,j)/s <= #G_(s,j) <= m C(s,j)/(j+1).
(For j = s-1 the bounds coincide: #G_(s,s-1) = m.) Corollaries: at most
(m-1) C(s,j)/s survivors of the class end in a one; #G_(s,j+r) <=
beta (1+3r) (beta-1)^r #G_(s,j) for j+r < s; C(s,kmin)/s <= #G_s <
97 C(s,kmin)/s. Proof and general-step version: see the bullets "KEY NEW
TOOL" and "COMPLETE PROOF PLAN" in the first 2026-11-30 block below.
CERTIFIED: all 737,511 classes with j < s <= 2000 (equalities: 2,003 lower
and 5,985 upper; 5 and 3,987 outside j = s-1); good-rotation statements
for all 1,102,093 words of length 2..22 with 3^j > 2^s; Corollary 4 for
2 <= s <= 2000; s #G_s / C(s,kmin) in [4.07, 21.02] for 8 <= s <= 2000.
REFEREE (independent model agent, own exact code): NO ERROR; three gaps of
wording or scope (the "read backwards" sentence, the all-ones class in a
remark, an overstated status line) and minor points, all fixed, fixes not
re-read. It also confirmed the general-step version by brute force on two
other walks (zero = +1, one = -(beta-1); and a 5^k > 2^i walk).

FOLLOWED BY the fourth milestone above (decay at every length), which is
finished, recorded and refereed.


2026-11-30 CLAUDE LANE, SECOND MILESTONE (Opus 5.5, same goal):
DIGIT-RUN LINEAGES OF h*3^-n ALONG THE SURVIVOR CORRIDOR.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo for this milestone, no new crate.

Files: docs/DIGIT-RUN-LINEAGES.md,
  src/bin/verify-digit-run-lineages.rs,
  results/digit-run-lineages/{finite-checks.json,verification.json},
  one README row, one ATTEMPT block before "## Reproduction", one
  reproduction line.
  Run (with the SDKROOT export): cargo run --release --locked --bin
  verify-digit-run-lineages (about 10 s on 10 cores, 545 MB;
  --quick PATH and --checks-only PATH as in the other verifiers).
  Re-run after ANY edit of the note or the verifier. Section 7 was written
  by hand from finite-checks.json.

WRITTEN (h odd; Y_n = h*3^-n in Z_2; a run [a,b] is a maximal block of
equal binary digits, a>=0; a run with a=0 has digit 1):
- Lemma 1: q = signed residue of Y_n mod 2^a; 2^(a-1)<=q<2^a or
  -2^a<=q<-2^(a-1) (q=-1 if a=0); Y_n = q+2^(b+1) mod 2^(b+2);
  3^n q = h mod 2^(b+1); v_2(3^n q-h) = b+1 exactly. (n,q) determines
  the run.
- Lemma 2: 3^n q != h and 2^(b+1) <= |3^n q-h| <= 3^n 2^a+h, so
  b-a <= n*beta+log2(h+1)-1 (beta = log2 3). This allows a run of
  length ~n*beta in every column, i.e. a fixed proportion of the corridor.
- Lemma 3 (proved through tails: for an integer N, 2^p>|N|, 3 not | N,
  the digits of N/3 from p alternate and those of N/9 are a rotation of
  000111 repeated): (1) digits a+2..b of Y_(n-1) equal the run digit;
  (2) if 3|q, Y_(n+1) has a run with the SAME top b, bottom <= a-1 and
  number q/3 (the successor); (3) if 3 not | q, digits a+1..b of Y_(n+1)
  alternate; (4) and no four consecutive positions of [a+1,b] carry
  equal digits of Y_(n+2). Lineage = maximal chain of successors; it
  ends exactly where 3 does not divide q; constant top; bottoms drop by
  1 or 2 per column to the right; width W <= (b-a_R+1)/beta+1
  (3^(W-1) 2^(a_R-1) <= 2^b), also for stretches.
- Lemma 4 (repulsion): runs of different lineages (q1 != 3^d q2) in
  columns at distance d satisfy 2^(min b+1) <= |q1-3^d q2| <=
  2^a1+3^d 2^a2, so 2^(overlap+1) <= 3^d+1. Not used; structural.
- Theorem 5 (p-adic subspace theorem, S={inf,2,3}, x=(3^n q, 3^n q-h),
  forms X1-X2, X2 at inf and X1, X2 at 2 and 3; INEFFECTIVE): for every
  eps>0 all but finitely many runs have
  b-a <= log2(h(h+1))-1+eps(n*beta+a+log2(h+1)).
- Corollary 6: for t >= t0(h,L,eps) every lineage with a run meeting
  R_(t,L) = {1<=n<=t, t+L-(n-1)beta-1 <= D <= t+L} has at most eps*t
  columns inside 1..t. Proof uses the stretch ending at min(n_R,t) and
  only its bottom a_2 <= a_0 <= t+L.
- Section 6 is an OUTLINE (not a proof) of every-length decay: needs
  (P1) entropic repulsion, (P2) local gap bounds at typical states,
  (P3) an occupation bound, and a combining argument. See the "BETTER
  ROUTE" paragraph in the first 2026-11-30 block: pair swaps make (P3)
  unnecessary and reduce everything to one hypothesis (Q).

CERTIFIED (h odd <= 31, n <= 512, 1024 digits): 4,194,657 runs (8,192
start at position 0); 1,395,626 with 3|q, each with a successor of number
q/3 and the same top; 2,799,031 lineage ends, part 4 checked at
2,793,518; widths geometric with ratio 1/3 (1,869,063; 621,216;
206,619; ...), widest 14; Lemma 4 for 145,396,995 overlapping pairs at
column distance <= 24 (closest: overlap 10 at distance 7); the ratio
(b-a)/(n*beta+a) falls from 2.52 (column 1, runs at position 0) to
0.012 at n=512; longest runs about 20 digits. Walk laws (exact path
counts, k=kmin(t)): P(slack<=2 somewhere in the middle third) =
0.727, 0.535, 0.404, 0.329 at t=60,120,200,300; mass of states whose
two-step gap law is off by a factor 2: mean 0.401, 0.193, 0.110, 0.075.

DO NOT CLAIM OR RETRY:
- Decay at every length is NOT proved. Theorem 5 is ineffective, so even
  the full route gives no rate.
- Lemma 2 or Yu's effective bound cannot replace Theorem 5 (they allow
  lineages covering most of the corridor).
- Short windows plus forward propagation E_(t+1)(h;L) <= 2 E_t(h;L+1)
  cannot give every t: propagation raises the depth, and Theorem 1 of the
  count note is empty beyond depth gamma*log2(window).
- The averaging argument uses the BOTTOM of the corridor (last log t
  letters), where low digits of h*3^-n can form long runs for special n
  (e.g. 3^-n = 1 mod 2^m); the Diophantine input works in the middle.
  The two do not combine.
- (P2) cannot be uniform: NEAR the barrier the gap laws are truncated
  (the off-law mass is almost all at slack <= 3: 0.4009, 0.1934, 0.1109,
  0.0753 at t=60..300, against 2.5e-4 .. <1e-9 at slack >= 4). An earlier
  draft said "far behind the barrier, heavy tails": that was WRONG (the
  referee caught it). (P1) and (P2) are two sides of one fact. Hitting
  the slack <= 2 zone in the middle third still has probability 1/3 at
  t=300.
- After a lineage ends the walk is NOT always active: if it lands within
  five positions above the old bottom a_R it gains nothing and can be
  quiet in another lineage (digits below a_R+1 are uncontrolled; example
  h=1, run [271,277] ending in column 10, ones at 259..270 in column 12).

REFEREE (independent model agent, two passes, own Python brute force; not
a human): pass 1 found Theorem 5 correct and two errors (runs at position
0 excluded, breaking the successor for q=-3; an invalid step in the proof
of Corollary 6), one false outline claim, two gaps; pass 2 confirmed
Lemmas 1-4, Theorem 5, Corollary 6 and every Section 7 number (including
an independent recomputation of the walk table) and found two new false
explanatory statements plus minor issues. All fixed; the last fixes were
not re-read. Nine lineages begin in column 0 (h = 5, 11, 13, 17, 19, 21,
23, 27, 29); their recorded widths are one short.


2026-11-30 CLAUDE LANE (Opus 5.5, user goal "solve the conjecture"):
SURVIVOR COUNT FOR MOST LENGTHS, FINISHED AND REFEREED.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.

MACHINE: the repo is now on a Mac (macOS 26.6, arm64, 10 cores, 16 GB).
Rust 1.100.1 via Homebrew (installed 2026-11-30). EVERY cargo command
needs `export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk`
(the default 27.0 SDK has .tbd stubs the CLT linker rejects). Lean/elan
NOT installed; Jean prefers to run installs himself: give him the
commands (`brew install elan-init`, then
`elan toolchain install leanprover/lean4:v4.33.1`).

The previous session had left docs/SURVIVOR-COUNT-MOST-LENGTHS.md and
src/bin/verify-survivor-count-most-lengths.rs committed but unrun, with
Section 5 a placeholder and no README/ATTEMPT/MEMORY entry. Done now:
- verifier extended: bound for L=1 checked below one at T=2^j for EVERY
  43<=j<=400 and >=1 for 4<=j<=42 (previously only the least j).
- record results/survivor-count-most-lengths/{finite-checks.json,
  verification.json} written (about 3 s, 36 MB on this Mac).
- Section 5 filled from the record (scratch script, not in repo): exact
  M(t,L), 16<=t<=36, L<=8; max (M-P)^2/P = 0.708027 at (21,8), so
  |M-P| < 0.8415 sqrt(P) in all 168 cases. NOT smaller than random:
  at (17,1) the deviation is about one binomial s.d. Eight lengths give
  M(t,1)=P exactly (kmin(t+1)=kmin(t)). Window 16..31 mean squares <=
  2^-18, 2^-17, 2^-16 (L=1,2,3), <= 2^-14 (L<=8).
- independent model referee (Opus, 38 tool runs, brute force t<=20):
  NO ERROR, NO GAP in Sections 1-4, 6, nor in continuation-note Lemmas
  1, 2, 3, 9 and the proof of Theorem 10, nor in the Section 7.4 lower
  bound #G_s >= 2^(gamma s)/(4 s^2). Seven MINOR findings, all fixed:
  T^(-0.95) -> T^(-gamma) (gamma=0.94995 < 0.95; also in the continuation
  note summary and README row), O(X^(1-kappa)), the unstated step "only
  k'<=t'<2T carry mass" (both notes), Lemma 6 now names ONE boundary set
  B_(t,r) for all f, the 2^43 claim is only for L=1 at T=2^j, Section 6
  wording (each k' serves <=2(J+1) lengths; E_t within 0.03..6 times
  classes/#G_t in the referee's float runs).
- continuation note re-verified after its edits (see record timestamp).
- README row, ATTEMPT block before "## Reproduction", reproduction line.

STRATEGIC NOTES (reasoning this session, not new theorems):
- Under external PLD (Mazur, replayed), no divergent orbit <=> the set of
  starts with unbounded orbits has lower density 0, and Collatz <=> p_1=1.
  But PLD's constant is astronomically small (c_a ~ 3^-(132 r C), r >=
  16^(2^80)), so explicit-constant comparisons are hopeless, and
  SPARSE-COLLATZ-PERTURBATION shows a sparse change of C keeps PLD and the
  inverse structure yet has a divergent orbit: density arguments alone
  cannot exclude divergence.
- Digit runs of h*3^-n (the obstruction to decay at every length): a run
  [a,b] in column n gives 3^n q = h mod 2^(b+1), |q|<=2^a. Hence
  (elementary) b-a <= n*log2(3)+log2(h)+1; (elementary REPULSION) runs of
  different lineages (q1 != 3^(n2-n1) q2) in columns n1<=n2 overlap in
  depth by at most (n2-n1)log2(3); (p-adic subspace theorem, ineffective)
  all but finitely many runs have b-a <= eps(n log2 3 + a) + log2 h + eps.
  Scratch check (not in repo): repulsion held for ~3.7e8 pairs, h in
  {1,3,5,7,11}, n<=200, 360 digits, never within 1 of the bound.
- A qualitative "S_t(h;L) -> 0 at EVERY t" proof outline exists (Ridout
  bounds lineage widths by eps*t; at each lineage exit the walk gains with
  probability >= c; jumps out of quiet runs gain ~1/G; the run-distance r
  is a driftless walk inside a lineage, so jump exits from level r cost
  ~ r rho^r). The renewal/conditioning details are NOT written; hardest
  part: uniform gap probabilities need the walk away from the barrier.
- BETTER ROUTE FOR THE PROBABILISTIC HALF (worked out 2026-11-30, NOT
  written in any note, NOT refereed; write it next):
  Pair swaps. Condition on the unordered content c_j in {0,1,2} of the
  letter pairs (2j,2j+1). A pair with content 1 can be 01 or 10; the
  choice changes k_i only at i=2j+1, so given the contents the swaps are
  independent, and 01 is allowed iff 3^(k_2j) > 2^(2j+1) (height > 1).
  Hence EXACTLY |F_(t,k)|/#G_(t,k) <= E_mu prod over free swappable j of
  gamma_j, gamma_j = |omega(n,D)+omega(n,D+1)|/2 with n = k_2j+1,
  D = t+L-2j-1, and gamma_j <= 1/sqrt2 iff digits D, D-1 of Y_n differ,
  i.e. the point (n,D) is the BOTTOM of a run of column n.
  The walk (n_j,D_j) moves by depth -2 and column +c_j in {0,1,2}:
  bounded steps, so it cannot jump over a run boundary and (P3) of the
  lineage note is NOT needed. Inside a lineage r = D - bottom changes by
  -2 + (drop of the bottom over c_j columns, 1 or 2 per column; never
  three 2s in a row); from r>=3 the next r>=1; the walk spends at most
  about (W*beta+2W)/2 = 1.8W steps in a lineage of width W; it leaves
  only via the right side (next column alternates: every position there
  is a run bottom) or within 2 of the bottom. So every walk has, per
  1.8*eps*t+O(1) steps, a "favourable" time from which a specific pattern
  of <= 4 contents produces a gain. Needed hypothesis (Q): at bulk
  states (height in [s0, t^(2/3)]) each content 0,1,2 has conditional
  probability >= c, and the walk is in the bulk on the middle third with
  probability -> 1. With (Q) and Corollary 6 of the lineage note the
  number of gains dominates a binomial with ~1/(10 eps) trials, giving
  S_t(h;L) -> 0 at EVERY t (qualitative).
  About (Q): with N(k,s) = number of survivor completions from k ones at
  time s, P(next=1 | s,k) >= (remaining ones)/(remaining length) EXACTLY
  by the injection "change a one of the completion to a zero" (valid:
  counts only go up). The reverse (P(next=0) >= c) is the hard half:
  rho(s,k) = N(k+1,s)/N(k,s) must be bounded ABOVE; injections that
  change a zero to a one are (run length)-to-one or need the path to
  stay above beta for a macroscopic time, i.e. (P1)-type information.
  Exact facts found: from a state of height >= m+1 the next m letters
  are EXCHANGEABLE; rho(s,k) = rho(s+1,k)(1+rho(s+1,k+1))/(1+rho(s+1,k)).
  The survivor measure is the Vervaat-type re-rooting of the free bridge
  at a good rotation index (cycle lemma), so (P1) would follow from a
  two-sided ballot bound #G_(s,k) <= C(eta+1) binom(s,k)/s; the upper
  bound is NOT proved (good rotation indices can cluster because
  a*beta-b can be small; worst case uses the irrationality measure).
- REFINEMENT OF THE BETTER ROUTE (same day, also unwritten, unrefereed;
  the pair-swap inequality itself was brute-force checked in scratch for
  all 648 classes with t<=16, L<=3, h in {1,3,5,7}: holds, and factors
  are <= 0.690 < 1/sqrt2 wherever the two digits differ):
  (a) ADAPTIVE pairing: the rule that decides, at time s, whether to pair
  (s,s+1) or to leave letter s unpaired may depend on the swap-invariant
  past (contents of earlier pairs, earlier unpaired letters). The product
  structure survives. An unpaired letter 0 moves the walk one position
  down in the same column, so from r <= R0 above a run bottom the walk
  reaches the bottom with probability >= c^R0, then gains with
  probability >= c. Hence: the walk is either "close" (r <= R0, R0 = 3
  suffices) or "deep" inside ONE lineage; leaving the deep zone through
  the bottom passes the close zone (r changes by at most -2), and through
  the right side lands in the alternating column or the no-four-equal
  column, where every position of [a_R+1,b] is within 2 of a bottom. No
  "fourth exit", no (P3). (The referee's fourth exit of the lineage note
  exists only for the fixed even/odd splitting.) To use r = 3 at a
  lineage end one wants alternation on [a,b], not only [a+1,b]: true for
  odd h (|q| < 2^a for a >= 1, and -1/3 alternates from position 0); the
  note states [a+1,b] only.
  (b) So every-length decay <= Corollary 6 + (Q'): at bulk states the next
  letter is 0 with conditional probability >= c, and the walk is in the
  bulk on the middle third with probability -> 1. P(next=1) >= c is the
  proved injection bound.
  (c) EXACT IDENTITY for the hard half: for a state (s,k) of positive
  height, N(k+1,s)/N(k,s) = E[R], R = length of the initial run of ones
  of a uniform completion from (s,k). Proof: "change the first zero of a
  completion from (s,k+1) to a one" maps onto the completions from (s,k)
  that start with a one, and the fibre of v has exactly R(v) elements
  (u_i = 1^i 0 1^(R-1-i) rest, all valid). In the free model both sides
  are a/(z+1). Consequently P(next=0 | s,k) = 1/(1+E_(s+1,k)[R]) and
  E[R] = sum_r prod_(i<r) P(next=1 | s+1+i, k+i): the bound at (s,k)
  follows from the same bound at the LATER, HIGHER states on the
  diagonal. A backward induction from the end fails naively because near
  time t the local laws degenerate. Other attempts that gave only
  trivial identities: pair-counting with exchangeability, early-window
  surgery. A two-sided ballot bound for slope log2(3)-1 (Takacs-type,
  irrational slope) or the local limit theorems for conditioned walks
  would give it; neither is done.
- KEY NEW TOOL (found 2026-12-01, scratch-verified, NOT yet in a note):
  TWO-SIDED BALLOT BOUNDS FOR SURVIVOR CLASSES. For 1 <= j < s with
  3^j > 2^s, beta = log2 3, eta = j*beta - s and
  m = floor(eta/(beta-1)) + 1 (the largest m with 3^(j+1-m) > 2^(s+1-m)):
      m * C(s,j) / s  <=  #G_(s,j)  <=  m * C(s,j) / (j+1).
  So the proportion of words with j ones that are survivors lies between
  m/s and m/(j+1): pinned within the factor s/(j+1) < beta. (For j = s
  the class has one word.)
  Proof (cycle lemma, both directions). For a word v with j ones let
  S_i be its heights, extended periodically (S_(i+s) = S_i + eta). An
  index g is good iff S_i > S_g for all i > g iff the rotation starting
  after g is a survivor. Good indices have strictly increasing heights,
  rising by exactly eta over a period. From a good g the next step is up.
  If g+1 is good the gap is exactly beta-1; otherwise the next good index
  is the last future minimum after g+1, with gap < beta-1. So (i) every
  gap is <= beta-1, hence every word has >= eta/(beta-1) good rotations
  (LOWER bound, summing over words: s*#G_(s,j) >= m*C(s,j)); (ii) a good
  index entered by an up-step makes its predecessor good with gap exactly
  beta-1, so each word has <= eta/(beta-1) good rotations that END in a
  one, hence #{survivors of class (s,j) ending in 1} <= C(s,j) eta /
  ((beta-1) s); and survivors of class (s+1,j+1) ending in 1 are exactly
  G_(s,j) followed by a one (UPPER bound).
  Scratch checks (Python, not in repo): both inequalities for all 2,620
  classes with j < s <= 120 (equality is frequent); the per-word
  statements (i), (ii) for all 6,332 words with s <= 14.
  The same argument works for any up-step u and down-step d (gaps <= u),
  in particular for the time-reversed walk (up 1, down beta-1).
- EXACT MARTINGALE IDENTITY (scratch-verified at every state for
  t = 20, 40, 60, 90): with N(k,s) = number of survivor completions from
  k ones at time s to the class endpoint, rho(s,k) = N(k+1,s)/N(k,s)
  satisfies rho(s,k) = P(0)rho(s+1,k) + P(1)rho(s+1,k+1) when both
  letters are possible and rho(s,k) = 1 + rho(s+1,k+1) when a zero is
  impossible, and rho = 0 at the end. Hence
      N(k+1,s)/N(k,s) = E[number of forced-one steps in a uniform
      completion from (s,k)]
  (barrier contacts plus the final run of ones). Observed max about 5.
  And P(next=0 | s,k) = 1/(1+rho(s+1,k)).
- PLAN FOR THE PROBABILISTIC HALF, now apparently elementary: with the
  ballot bounds (for the walk and its reversal) the counts of paths with
  one endpoint near the barrier are known up to constants; then
  E[barrier contacts from a bulk state] <= C sum_i P_hyp(i) * n/(x_i y_i)
  with P_hyp a hypergeometric point probability <= 1/sqrt(1+variance)
  (log-concave), giving sum_i (n/(x_i y_i))^(3/2) = O(1): this is (Q').
  The same computation gives (P1): P(height <= s0 somewhere in the middle
  third) <= C(s0,eta)/sqrt(t), which matches the recorded walk data
  (0.727, 0.535, 0.404, 0.329 times sqrt(t) is about 5.7 at t = 60, 120,
  200, 300). Class masses decay geometrically with absolute constants,
  so finitely many classes (eta = O(1)) carry all but delta of G_t and
  the log t window J is not needed. With the pair-swap inequality
  (adaptive pairing), Lemma 3 and Corollary 6 of the lineage note this
  should give S_t(h;L) -> 0 at EVERY length (ineffective). NOT WRITTEN.
- COMPLETE PROOF PLAN FOR DECAY AT EVERY LENGTH (2026-12-01; simplified;
  NOT yet written as a note; write docs/SURVIVOR-DECAY-EVERY-LENGTH.md):
  Claim: for odd h and L >= 1, |F_(t,k)(h;L)|/#G_(t,k) -> 0 uniformly over
  the classes k = kmin(t)+r, r <= R (which carry all but delta(R) of G_t by
  Corollary 3 of the ballot note), hence E_t(h;L) -> 0, S_t(h;L) -> 0 and
  M(t,L)/P(t,L) -> 1 for fixed L. Ineffective (subspace theorem).
  (1) GENERAL BALLOT BOUNDS: for up-step u, down-step d, u/d irrational,
  A ups, B >= 1 downs, theta = A u - B d > 0: the number W(A,B) of words
  with all prefixes of positive height satisfies
  ceil(theta/u) C(A+B,A)/(A+B) <= W <= ceil(theta/u) C(A+B,A)/(A+1).
  Same proof as Theorem 1 of the ballot note. Forward walk: u = beta-1,
  d = 1. REVERSED walk: u = 1, d = beta-1 (ups are the zeros).
  (2) COMPLETIONS N(s,k) from height H to the class end height eta (n =
  t-s letters, a ones, z zeros): reversed paths from eta to H staying
  positive. Lower: N >= (floor(H-eta)+1) C(n,a)/n (reversed survivors
  shifted up by eta). Upper: prepend q = ceil(eta) reversed up-steps:
  N <= (floor(q+H-eta)+1) C(n+q,a)/(z+q+1). So N is known up to C_R(H+1)
  factors, and rho(s,k) = N(s,k+1)/N(s,k) <= C_R when H >= 2 eta+1 and
  z >= c n. Hence P(next=0 | s,k) = 1/(1+rho(s+1,k)) >= c0(R) at bulk
  states; P(next=1) >= a/n by the injection "turn a one into a zero".
  No martingale needed (the martingale identity is true but unnecessary).
  (3) BULK: mu(state (s,k)) = #G_(s,k) N(s,k)/#G_(t,K) <= C_R (H+2)^2
  P_hyp(k) t/(s n); P_hyp <= C sqrt(t/(s n)) near the mean (Robbins'
  Stirling bounds); so mu(height < H0 at some middle-third time) <=
  C_R H0^3 / sqrt(t). Upper side (height > n/2): Hoeffding for the
  hypergeometric law.
  (4) PAIRING: exact inequality |F|/#G <= E prod gamma over free
  swappable pairs, for ANY rule that decides "single letter" or "pair"
  from the symbols revealed so far (letters of singles, unordered
  contents of pairs). Given the symbols the future is uniform over
  completions. A pair at time p with content 1 and height > 1 gains
  (gamma <= 1/sqrt2) iff the point (n,D) = (k_p+1, t+L-p-1) is the bottom
  of a run of Y_n. RULE: pair iff the current point is a run bottom,
  else reveal one letter. Then with r = D - bottom: r = 1 and letter 0
  -> bottom; r >= 2: letter 0 -> r-1 same run; letter 1 -> successor run
  with r' >= r, or (lineage ends) the next column alternates on [a,b]
  so the new point is a bottom. This needs alternation on the FULL range
  [a,b] (true for odd h: |q| < 2^a for a >= 1; the lineage note states
  [a+1,b] only; prove and check it). So a deep stretch (r >= 2) stays in
  one lineage and ends at a close time (r <= 1); depth drops by one per
  step, so it has at most (run length)+1 <= eps t steps by Theorem 5 of
  the lineage note (the points lie in the corridor region).
  (5) Trials at close times (spaced by 3 steps) succeed with conditional
  probability >= c0*c1 in the bulk; at least about 1/(21 eps) trials in
  the middle third; binomial domination; conclude.
  Verifier ideas: reversed ballot bounds (exact, classes and words);
  completion sandwich (exact) at t <= 300; the product structure of
  profiles as an exact identity in Z/2^(t+L); the gain criterion in exact
  integers; the deep/close transition table on a digit grid; alternation
  on [a,b]; minima of P(0|state) and P(content 1|state) over bulk states.
- Cheap corollary not yet written: Theorem 1 holds on windows
  [T,T+W) with W >= (log T)^(1/gamma+delta), using l = log2(W+J)+2
  (needs W+J+1 <= T). Numerically vacuous until about W = 2^43 at
  T = 2^1000 (scratch evaluation), so it was not added.
- SOURCE AUDIT DONE: the C1, C2, C3, W1 findings on
  docs/NATURAL-DENSITY-ALMOST-BOUNDED.md (2026-11-21 Claude block, "NEXT
  SOURCE AUDIT") are already applied in the committed note (grep
  2026-11-30: Tao's (6.2) at line 117, "Tao's Lemma 2.2(i)" at 154,
  "Vaaler's Theorem 20" at 199, a Wu-Wang two-sided logarithm bound; the
  unsupported "mu<=5.2" sentence is gone). Do not redo it.

2026-11-27 CLAUDE LANE, SECOND MILESTONE (Fable 5.2, same goal):
SURVIVOR COLLISION CRITERION AND THE FAMILY OF ADDITIVE CONSTANTS.
STATUS: THE CONJECTURE REMAINS UNRESOLVED. Nothing staged or committed.
No Python in the repo, no new crate (Cargo.lock unchanged).

Files: docs/SURVIVOR-COLLISION-CRITERION.md,
  src/bin/verify-survivor-collision-criterion.rs,
  results/survivor-collision-criterion/{finite-checks.json,verification.json},
  one README row, one ATTEMPT block (seven paragraphs before "## Reproduction")
  and one reproduction line.
  Run: cargo run --release --locked --bin verify-survivor-collision-criterion
  (about 60 s on 16 cores, about 6.1 GB; --quick PATH and --checks-only PATH
  as in the other verifiers). Record regenerated 2026-11-27T17:57Z; its
  three pinned hashes matched then. Re-run after ANY edit of the note or of
  the verifier. Sections 5 and 7 of the note were generated from
  finite-checks.json by scratch scripts that are not in the repo. If a
  number changes, edit those sections by hand from the record.

WRITTEN (elementary; referees below): v_w = T^t(N_w), C_(t,k)(L) = number
of ordered pairs in G_(t,k) with v_w = v_w' mod 2^L, diagonal included.
- Lemma 1: 2^t v_w = 3^k N_w + c_w, 0 < c_w < (k/3)3^k, 0 <= v_w < 3^k.
- Lemma 2: fibres of w -> v_w have at most ceil(k/3) words;
  C <= ceil(k/3) ceil(3^k/2^L) #G_(t,k).
- Prop 3: for w != w' with common prefix p, delta = (N_w'-N_w)/2^p,
  q = c_x - c_x': collision mod 2^L iff 2^(t-p+L) | 3^k delta - q (a run of
  L equal digits in q*3^-k).
- Prop 4: common suffix with n ones outside it and 3^n <= 2^(L-1): a
  collision mod 2^L forces EQUAL images, so |N_w - N_w'| < m_1/3.
- Theorem 5: M(t,L) <= sum_k sqrt(|A_(t,k)(L)| C_(t,k)(L)). Under the
  collision hypothesis CH(P): C <= P(n^2/2^L + n) for all k, Corollary 6:
  M(t, floor(gamma t)) <= sqrt(P)(3+2 sqrt t) 2^(gamma(1+gamma)t/2),
  exponent 0.9262 against 0.9500. CH IS NOT PROVED.
- Section 7, the family T_D(n) = n/2, (3n-D)/2 over odd D (D = -1 is 3x+1,
  D = 1 is 3x-1), with -T_D(n)/D = T(-n/D). Parity words, the sieve bound
  #G_s, Theorem 5 and Corollary 6 are the same for every D.
  Prop 7: D = 3^k - 2^t > 0: every w in G_(t,k) gives the periodic point c_w
  with parity word w repeated. Prop 8: D = 3^k: every w in G_(s,k) gives
  the start 2^s + c_w, which follows w and then sits at the fixed point 3^k.
  For both, the exponent gamma is attained and the analogue of CH fails by
  2^(gamma(1-gamma)t). For D = 3^k even the fibre bound fails.
  Identity (7.2): the mean of M_D(t,L) over ALL odd D mod 2^(t+L) is exactly
  the density prediction #G_(t+L)/2^L.
  Theorem 9: if 0 <= e <= t and 2^(gamma e) #G_(t+L) >= 11*2^(L+gamma t),
  then for each sign the sum of M_(+-D)(t,L) over odd 0 < D < 2^(L+e) is at
  most 12*2^e #G_(t+L), i.e. the mean is at most 24 times the density
  prediction. The range is 2^(L/gamma) t^O(1), below 2^t for L < gamma t.
  Proof: for each survivor residue x = N_u count lattice points (n,D) with
  n + xD = 0 mod 2^(t+L) in the box [0,2^t) x (0,A); residues with a short
  lattice vector are 2-adically close to a fraction m/E of small height,
  and those are counted by the sieve bound for T_E.
  Corollary 10: for all but 1/t of the odd |D| < 2^(ct/gamma) t^O(1),
  M_D(t, ct) <= 2^((gamma-(1-gamma)c)t + O(log t)); exponent -> gamma^2.
  The exceptional set depends on t.
  Theorem 11 (no hypothesis besides 0 <= e <= t): the mean over odd
  0 < D < 2^(L+e) of M_(+-D)(t,L) differs from #G_(t+L)/2^L by at most the
  relative error 87 rho^(1/(1+gamma)), rho = 10.4*2^(L+gamma t) /
  (2^(gamma e) #G_(t+L)). So the mean is ASYMPTOTIC to the prediction once
  A >= 2^(L/gamma) T^3. Proof: lattice count with error
  |#(Lambda cap R) - XY/Delta| <= 2/lambda + 2 lambda XY/Delta + 1, the odd
  D via the index-2 sublattice, Minkowski, and the same bad-set bound.
  THESE ARE AVERAGES OVER THE CONSTANT. NOTHING IS PROVED FOR D = -1.
  Prop 12 (bounded constants): the least start under T_(-D) is 2^t minus
  the one under T_D and its image is 3^k minus that image, so the collision
  counts for D and -D are EQUAL (3x+1 and 3x-1 have the same counts). For
  D >= 1 the image is 3^k ceil(D N_w/2^t) - D v_w, hence
  C/|D| <= C^D <= |D| C. CH is one statement for all bounded constants.
  Prop 13: for 2^(t-1) < 3^k < 2^t and D' = 2^t - 3^k, every w' in
  G_(t-1,k) gives the periodic point c_w' of 3x + D' with word w'0
  repeated (NOT a survivor); least-start image 2c_w' - 3^k j, j < k.
  Corollary 14: let |3^k - 2^t| < 2^(t-1), t >= 9, t_0 = t or t-1 so that
  k = kmin(t_0), n = #G_(t_0,k), L = floor(log2 n). If C_(t_0,k)(L) <=
  P(n^2/2^L + n) for T, then |3^k - 2^t| >= 2^(gamma(1-gamma)t)/(6 t^1.11 P),
  gamma(1-gamma) = 0.0475. Proof: under D = 3^k - 2^t, words with the same
  shift j and the same first L letters collide, so C^D >= n^2/(k #G_L);
  Prop 12 gives C^D <= |D| C. CH as defined (L' = floor(gamma t_0)) gives
  the same with 48 t^3.11 P, since C(L) <= 2^(L'-L) C(L') and
  2^(L'-L) <= 8 t^2. So A PROOF OF CH WOULD YIELD AN EXPONENTIAL LOWER
  BOUND FOR |3^k - 2^t|. Such bounds are known by Diophantine
  approximation: |3^k - 2^t| >= 2^k ||(3/2)^k||, and Zudilin 2007 gives
  ||(3/2)^k|| > 0.5803^k for large k (abstract checked by the referee),
  i.e. more than 1.16^k; also Baker, Rhin, Beukers, Ridout (recalled). No
  elementary proof known. This is an implication, not evidence against CH.

CERTIFIED (exhaustive, every length 20..36, 527,682,754 survivors at 36):
ratio C/(n^2/2^L+n) <= 1.230770 over every class and every L>=1 (worst is
a 23-word class at t=25); below 1.013083 in classes with >= 10% share, and
below 1.002466 for t = 27..36. Deviations are structural, not noise.
M(36,L) 2^L/#G_(36+L) within 0.11% for tabulated L <= 96. (4.1) with exact
counts at t=36 is smallest at L=23: 262,750,387 vs M = 132,094,330.
Equal images: 10, 40, 100 ordered pairs at t = 34, 35, 36, all with starts
differing by 4. Prop 7 for ten (t,k) up to (30,19), part 3 for every
L <= t, class collision ratios up to 21.8 at (30,19), L=16. Prop 8 for
k in {2,4,7,11,12,16,19}. Direct counts: under D = 7153 (t=19) 10,180
starts below 2^22 survive 4000 further steps, under T none survive 256;
under D = 3^12, 61,727 of the 93,222 survivor classes mod 2^22 do.
M_D(t,L) for EVERY odd D mod 2^(t+L) at (10,8), (10,12), (12,12), (14,10):
mean exactly the prediction, variance within 1% of independent indicators,
3x+1 and 3x-1 within 1.5 sd, largest counts at 3^6 and 3^7 (about twice
the mean), partial means over |D| < 2^j within 12% for j >= 6.
4T^2 #G_T >= 2^ceil(0.949957 T) for 8 <= T <= 4136.
Theorem 9 beats the sieve bound only when 24 #G_(t+L) < 2^L #G_t; least
such L: 47 (t=14), 50 (20), 60 (36), 73 (100), 88 (1000). So the record
cannot test Theorems 9 and 11 themselves. It tests the steps of their
proofs for (t,L) = (8,6), (10,8), every survivor residue, both signs, every
e: lambda <= 2^(-e/2), both per-residue inequalities, the bad-set bound,
and agreement with M_D counted by direct iteration for A <= 2^14.
Prop 12 by direct iteration at t = 12, 16 for fifteen constants each
(largest C^D/C is 46.2 at D = 3^7). Prop 13 for every word at (t,k) =
(8,5), (13,8), (16,10), (21,13), (27,17). Prop 7 now for sixteen (t,k).
The chain of Corollary 14, n^2/(k #G_L) <= C^D <= |D| C at
L = floor(log2 n), in both families (fourteen instances of the corollary
up to t = 30); the class collision ratio there reaches 22.0 at (30,19)
and 21.0 at (27,17).

REFEREES (independent model agents; no human review):
(1) re-derived Sections 1-4 and reproduced the record by brute force;
three false side statements, one proof gap and several overstatements,
all fixed. (2) reviewed Prop 7, the remarks and every table: two errors
(the meaning of s in the Section 7 table; Remark 3 again, which needs 2^t
in place of 3^k), one gap (which statements carry over to T_D), wording;
all fixed. (3) reviewed Prop 8, the first lattice lemma, Theorem 9,
Corollary 10 and Section 7 with 62 tool runs of independent brute force:
NO ERROR IN ANY PROOF STEP; two minor errors in descriptive sentences
("L near one hundred", "fall onto the same cycles") and wording, all
fixed. Its follow-up (38 more tool runs) covered Theorem 11, the lattice
lemma with error, Props 12 and 13 and Corollary 14: NO ERROR; one missing
line (Corollary 14 used the modulus floor(log2 n), not the floor(gamma t)
of the stated hypothesis; fixed with the factor 8t^2), wording ("has to
contain" -> "would yield"; literature sentence) and notes, all applied.
Every statement of the note has now been through an independent model
referee. The final texts of the fixes were not re-read by a referee.
Also: I re-derived SURVIVOR-BINARY-CONTINUATION Sections 2-9 by hand
(model self-review), no error found; Prop 7 there not re-derived.

DO NOT CLAIM OR RETRY:
- CH is open. One-sided (only 3-adic or only 2-adic) counting gives
  exactly gamma. A saving over Lemma 2 helps only beyond the power
  1-gamma. Large sieve, Parseval, transfer operators give nothing for
  frequencies below 2^L. Averaging over lengths (Host-type, Theorem 10)
  gives at most polynomial savings and L <= c log t.
- Any argument that works for every odd additive constant cannot beat
  gamma (Props 7, 8). CH does not follow from the affine branch structure,
  the fibre bound or the divisibility criterion. A proof must use a
  property of the constant 1 that 3^k - 2^t and 3^k lack; the only part
  that does not carry over to T_D is |N_w - N_w'| < m_1/3 for equal images.
- Averaging over D proves nothing for one D. Exceptional constants are
  2-adically open sets around the constants of Props 7, 8 (example
  -13085 = 3^9 - 2^15 at t=14, L=10).
- For D < 0 (the 3x+|D| maps) every rational point of the forever-survivor
  set is excluded by sign: eventually periodic survivor words give negative
  2-adic rationals. Forever-survivors for D < 0 would be divergent orbits.
  This is a remark, not in the note.
- Constant-factor gains from finite certificates do not compound across
  scales. Swap-pair collisions are abc / Subspace-type; nothing
  unconditional and effective is known.
- Lagarias citations (1985 Theorem D and companion; 1990 rational cycles)
  are recalled, not re-read.

NEXT IDEAS: (a) DONE as Theorem 11; (b) a second moment over D, to get
M_D ~ prediction for almost all D (needs a multiplicative-energy type
bound for the survivor residues; not attempted); (b') the range
2^(L/gamma) cannot be improved by bootstrapping Theorem 9 inside the
bad-set bound: the recursion needs the theorem below its own range;
(c) class-resolved window version of Theorem 10 and the count
theorem M(t,L) ~ #G_(t+L)/2^L for most t in every window, L <= 0.45 log2 W
(sketched only); (d) qualitative S_t(h) -> 0 for fixed h via Ridout plus a
uniform site-probability bound; (e) Lean proofs of Lemmas 1, 2, Prop 3,
Theorem 5 and the lattice lemma.


2026-11-27 CLAUDE LANE (Fable 5.2, user goal "solve the conjecture"):
SURVIVOR BINARY CONTINUATION. Inserted above the Codex header, which is
unchanged. STATUS: THE CONJECTURE REMAINS UNRESOLVED. This turn is
progress on the horizon barrier only: exact structure, one unconditional
written theorem on average over lengths, certified finite cancellation,
one conjecture. Nothing is kernel checked.

Files of this milestone (Claude lane; no Python, no Lean, no new crate):
  docs/SURVIVOR-BINARY-CONTINUATION.md
  src/bin/verify-survivor-binary-continuation.rs
  results/survivor-binary-continuation/{finite-checks.json,verification.json}
  plus one README row, one ATTEMPT block before "## Reproduction" and one
  reproduction line. Run: cargo run --release --locked --bin
  verify-survivor-binary-continuation (about 12 minutes on 16 cores;
  `--quick PATH` is a one-second smoke test on a reduced grid and never
  writes the record; `--checks-only PATH` is the full grid, no manifest).

Question answered at finite range: CONDITIONAL-FOURIER-OBSTRUCTION left
open whether the binary continuation of coefficient survivors mixes.
Setting: shortcut map, parity words w of length t, ones at positions
tau_0<...<tau_(k-1), G_t = {3^(k_i) > 2^i for 1<=i<=t}.

EXACT (written, elementary, checked on every survivor through t=20):
- X_w = -sum_i 2^(tau_i)/3^(i+1) in Z_2 has parity sequence w then zeros.
  So N_(w 0^L) = X_w mod 2^(t+L), and the next L parities of the least
  start N_w are a k-dependent bijective image of bits t..t+L-1 of X_w
  (L=1: next parity = bit t of X_w). Fair continuation is therefore
  archimedean equidistribution of the points X_w/2^(t+L).
- F_(t,k)(h;L) = sum over G_(t,k) of e(h X_w/2^(t+L)) obeys
  Psi_s(k) = [3^k>2^s](Psi_(s-1)(k) + omega(k,t+L-s+1) Psi_(s-1)(k-1)),
  omega(n,D) = e(-(h 3^-n mod 2^D)/2^D), omega(n,D-1)=omega(n,D)^2.
  Phases are read from the binary digits of h*3^(-n).
- Reciprocity (2^-D mod 3^n)2^D + (3^-n mod 2^D)3^n = 1 + 2^D 3^n turns
  these into Tao-type characteristic functions at ternary frequencies
  h*2^(-L) mod 3^k. The obstruction note's frequency 2^t is the image of
  the trivial binary character h=2^(t+L).
- For odd h, F_(t+1)(h;0) = -(sum over forced w in G_t); mean square of
  |S_t(h;1)| over all odd h is exactly 1/#G_t.

CERTIFIED (Rust, fixed point with exact integer error bounds; recursion
agrees with direct sums at t=10,14; independent float and mpmath scratch
scripts agreed inside the enclosures):
- h in {1,3,5,7}, t in {64,...,2048}: 2^(-t/2-5) < |S_t(h;1)| < 2^(-t/2+14).
  At t=2048, #G_t has 1933 bits and log2|S| is in [-1015.75,-1010.88]:
  45 to 49 bits BELOW the root-mean-square level (#G_t)^(-1/2).
- Given Erdos-Turan in the weak form D <= 6/(m+1) + 6 sum |S_h|/h:
  t=400 (m=16383): every L-block of next parities, L=1,4,8, has
  probability within 6/16384+2^-33 of 2^-L; t=1000 (m=4095): L=1,4 within
  6/4096+2^-33. Number M(t,L) of starts below 2^t that survive L more
  steps equals #G_(t+L)/2^L up to relative error 12/16384 (t=400,L=1),
  96/16384 (L=4), 1536/16384 (L=8), 12/4096 and 96/4096 (t=1000).
  Main term over #G_t: 0.919, 0.872, 0.739 (t=400); 0.961, 0.855 (t=1000).
- Exact rational splitting bound (no trig): log2|S_1024(1;1)| <= -45.38,
  rate about -0.043 t on 64..1024.
- Digit-run rule (Prop 7) on 15,449 runs; longest run 17.

WRITTEN THEOREM, UNCONDITIONAL (Theorem 10, Corollary 11 of the note):
for odd h, L>=1, T>=16, l=ceil(log2 T)+2, J=ceil(4.1 log2 T)+8,
  sum_{T<=t<2T} |S_t(h;L)|^2 <= 2(J+1)(l(l+3)/2+1) 2^(l+L)/#G_l + 1,
so the mean square over lengths is T^(-0.95+o(1)); the mean-square parity
bias of survivors over T<=t<2T is <= 12/#G_r^2 + 2(1+ln T)^2 M_T + T^-2,
r=floor(log2(T)/2)-1. Proof: X_(w'u) = X_w' + 2^t' 3^-k' X_u splits F_t
into suffix sums Phi_A(h 3^-k' mod 2^(l+L)); Parseval for each of the
<= l(l+3)/2+1 admissible suffix sets A (each contains G_l); the residues
h 3^-k', k'<2T, are distinct; cycle lemma #G_(s,k) >= binom(s,k)/s and
binom ratio <= 3/5 confine the mass to J classes. Explicit: mean square
coefficient < 2^-28 and parity < 2^-13 at T=2^60; < 2^-339 and < 2^-318
at T=2^400. Vacuous below about T=2^50. Says nothing about one length.
Not written out: class weights zeta^k give L-step continuations too.

WRITTEN, UNREVIEWED: splitting inequality (Prop 6: an odd-indexed site is
conditionally uniform on an interval, so Tao's pair splitting survives
survival conditioning; a factor gains where digits D and D-1 of
h*3^-(i+1) differ); digit runs are triangles of slope log2 3 (Prop 7);
the survivor walk is PARALLEL to them, the critical case of Tao's
transversal argument; Prop 8 turns class-wise decay into two-sided counts
of least starts surviving beyond the horizon.

SCRATCH ONLY, floats, NOT in any record (/tmp, not kept): |S_t(h;L)| is
2^(-t/2 +- 16) for t<=2000, also for h up to 65537, h=3^j, L up to 20,
and at t=400 for random h~2^L with L up to 300. The unconstrained
ensemble (all words) has typical |F| about 2^(0.47t), below its RMS
2^(t/2), so the exponent 1/2 for survivors may not be exact. The splitting
bound with exact local factors decays like 2^(-0.15t).

DO NOT CLAIM OR RETRY:
- Decay at EVERY t is NOT proved at any rate (only the mean square over
  lengths above). Exponential decay for all t needs Diophantine control
  of digit runs of 3^-n (2-adic closeness of 3^n to rationals of small
  height). Ridout would give a qualitative statement, 2-adic linear forms
  a very slow rate; neither is written. Longer suffixes do not help the
  averaging argument: with l = C log2 T the Parseval total 2^(0.05 l)
  grows, so l = log2 T is optimal and the rate stays polynomial.
- L2 / large sieve / Parseval give only trivial bounds at low frequency.
  The length recursion does not close on finitely many frequencies.
- No every-orbit consequence. With 2^(0.95t) points at most about 0.95t
  continuation bits can be controlled; the density heuristic needs about
  19t more steps to expect no survivor below 2^t.
- 3x-1 gives complex-conjugate coefficients: no separation.
- The Erdos-Turan constants were not re-verified online; the verifier
  uses the weak form above (implied by Kuipers-Niederreiter Ch. 2 Thm 2.5).

NEXT, if this lane continues: (a) write the uniform lower bound for the
probability that an odd site sits at a digit change (survivor measure is
a nearest-neighbour Gibbs measure in the site index), then combine with
Ridout for S_t -> 0; (b) per-class decay uniform for h <= t*2^L with
L=c't would give a power saving beyond the horizon exponent via Prop 8;
(c) explain the exponent; (d) optional Lean core proofs of Lemma 1, 2, 4.

REVIEW STATUS: an independent model referee was started on Sections 1-8
of the note and on the verifier, but the session hit its usage limit and
the referee was stopped before reporting. NO referee result exists.
Section 9 (Theorem 10, Corollary 11) was never sent for review. First
task of the next session in this lane: referee the whole note, Section 9
first. The record on disk is from the final run (2026-11-27T00:29Z) and
its three pinned hashes matched at that time.

Process notes: `pkill -f <pattern>` kills its own shell when the pattern
appears in the command line; wait with `tail --pid`. Observed, not
touched: results/record-residue-second-order/ is absent although
docs/RECORD-RESIDUE-SECOND-ORDER.md, its Rust binary and its Python file
are present and untracked.


Last updated: 2026-11-21 local time (Africa/Johannesburg), by Codex,
after bounding the signed residue response's variation linearly in depth,
in addition to sublinear-depth central residue control and the bias obstruction.

STATUS: ACTIVE. The full goal remains to prove or disprove the
positive-integer Collatz conjecture. IT REMAINS UNRESOLVED. Previous
turn and this turn: progress. WRITTEN results now control the central
actual residue law on every m=o(n) ternary digits at O((m+1)/n),
without Tao or (J). At fixed depth its normalized signed correction
is explicit and nonzero, so the 1/n rate is sharp. A nearby geometric
gap bias cannot absorb that correction modulo nine. These statements
concern canonical word populations, not every deterministic orbit.
Fine uniformity, a suitable integer-scale restart and individual
convergence remain unresolved. All probability limits are WRITTEN. New refinement this turn: the signed
response obeys ||Gamma_m||_1<=8*(m+3/4*sqrt(2m)+13), and combining
its explicit cutoff remainder with M=floor(sqrt(n)/4) yields
||nu_n^[m]-sigma^[m]-Gamma_m/n||_1=o(1/n) whenever m=o(n^(1/4)).
This is still far below integer-scale depth. The attempted verifier replay
was blocked before tests: authenticated parent hash mismatch for
'docs/NATURAL-DENSITY-ALMOST-BOUNDED.md' in central-bridge-density;
no verification manifests were rewritten. Python compilation and diff
whitespace checks pass. Next, seek centered-moment cancellation in the
likelihood remainder (the current crude O(m^4/n^2) suggests the n^(1/4)
cutoff may be nonoptimal), then determine if any strengthening helps a
restart. It does not establish individual convergence.
Concurrent work now has an end-to-end KERNEL finite first-passage
bound; read the separate handoff below. Its review also flags older
density-note citation cleanup, queued as the next source audit.
All this turn's verification jobs are terminal; no live handle remains.

2026-11-21 CONCURRENT CLAUDE LANE (inserted by Claude at 06:15 local;
Codex's header above and milestones below are unchanged)

FILES OWNED BY THIS LANE: docs/POWER-SAVING-DESCENT.md,
lean/PowerSavingDescent.lean (14 kernel roots, propext/Quot.sound),
verify_power_saving_descent.py, results/power-saving-descent/.
FINAL at 04:06:30Z. Its review field is now FILLED; older remarks
below that it reads REVIEW-STATUS-PLACEHOLDER are superseded.
Editing any of those files changes the record hash; then re-run, in
this order: power_saving_descent, central_moment_barrier,
record_minimum_transfer, uniform_minimum_bootstrap,
central_bridge_density, record_correction_tail, record_waiting_law,
record_renewal, record_stationarity, record_height_transport,
record_scale_mixing, record_tilt_singularity. This was done once at
04:07-04:08Z: all passed and all manifests were consistent.

CONTENT (WRITTEN; second version, first-passage route):
Theorem 1: for 0<zeta<(1-alpha)/b, a=b(1/2+zeta), N_s=ceil(3s/(1-a)),
s>m>=1+3/(1-a), 2^(m+1)>=N_s:
 #{1<=x<2^s: T^i(x)>=2^m for all i<=N_s} <= s*N_s^2*2^s*exp(-2 zeta^2 m).
Corollaries: x^theta with a power saving for every theta>0;
(log x)^C outside X/(log X)^A; every threshold X(log X)^3 N0^-c.
Codex's RECORD-MINIMUM-DESCENT sharpens the last to (log X)^2 and
drops the conditions N<=h and 2^(m+1)>=N_s.
Lemmas: 2.1 bounded distortion, 2.2 multiplicity at a first passage,
2.3 linear first-passage transfer (factor N^2), 3.1 one stage,
4.1 chain. Section 5 keeps the fixed-time second-moment material:
same-total collisions sum_t 3^n 4^-t C_(n,t) <= 1+2n/3 (Lemma 5.2),
transfer 3^(n+1) N^2 <= (2n+3) 4^t #(A cap [1,3^n 2^d)) (Lemma 5.3),
and Proposition 5, for every L:
 P(parity block at times s..s+L-1 in B)
   <= P(Binom(s,1/2)<1+L/b) + 2^(1-s) + 5 s^1.5 sqrt(|B|/2^L).
HEADINGS AND NUMBERS ARE FROZEN: other notes link to
#53-the-transfer-inequality-and-the-stage-inequality.

REVIEW (model referee, own code, two rounds): all lemmas, Theorem 1,
Corollaries 2-4 and Proposition 5 reported correct as stated. The
constants of Section 1 were reproduced: N_s<=ceil(61.2 s) and rate
0.028854 bits per bit at zeta=1/10, first non-vacuous s=1511, and
(1.5) non-vacuous from s=27. No step uses uniformity or independence
of passage locations. Fixes were wording and checks that could not
fail. No earlier source was found for Corollaries 2-3 (not a priority
claim). NOT a human review. An explicit form of Theorem 1 is now
KERNEL-PROVED end to end (next paragraph).

KERNEL THEOREM (added 06:30-06:55 local): docs/FIRST-PASSAGE-COUNT.md,
lean/FirstPassageCount.lean (77 theorems, 1598 lines; propext,
Quot.sound, and Classical.choice in the counting roots; core Lean, no
native evaluation), verify_first_passage_count.py,
results/first-passage-count/ (passed 04:52:28Z).
KERNEL-PROVED, with NO external theorem (descent_count):
 for m>=70, s>=m, 50*s <= 2^(m+1):
 #{x<2^s : T^i(x)>=2^m for all 0<=i<=50*s}
     <= 3*(1+s*(50*s)^2)*2^s*(3125/3456)^floor(m/5).
Rate (1/5)log2(3456/3125) = 0.02905 bits per bit of m; non-vacuous
from s=1541 (m=s-1); at s=10^4, m=5000 the proportion is <= 2^-92.5.
This is an explicit form of Theorem 1 of POWER-SAVING-DESCENT.md
(k = floor(3(sigma-1)/5), i.e. zeta=1/10; next scale
ceil(8(k+1)/5) from 3^5<=2^8; time 50 s).
Ingredients, all kernel: class_count, transfer_count (Lemmas 2.2,
2.3 as bounds on lengths of strictly increasing lists),
stage_descent, block_word_count (the two halves of Lemma 3.1),
chain_count (Proposition 4.1 for any admissible chain, with exact
word counts atLeast = Pascal recursion), chernoff
(atLeast L j * p^j * q^i <= (p+q)^L for q<=p, i+j=L) and
tail_three_fifths (replace Hoeffding), block_descent.
KERNEL COROLLARIES: polylog_descent: m>=70, s>=m,
7503*s^(A+3) <= 2^floor(m/35) imply
#{x<2^s : T^i(x)>=2^m for all i<=50 s} * s^A <= 2^s (uses
(3456/3125)^7>=2, rate_two). million_bits: below 2^1048576 at most
one integer in 1048576 stays >= 2^3255 for 52428800 steps.
ten_thousand_bits: below 2^10000 at most 2^9908 stay >= 2^5000 for
500000 steps (kernel decides one inequality of 11,700-bit integers
by `decide`; needs `set_option exponentiation.threshold 20000`).
STILL WRITTEN: only the versions with real exponents:
Col_min(x) < 2(log2(2X+2))^C outside O(X/(log X)^A) for
C > 34.43(A+3); power saving for X^theta.
LITERATURE POSITION (searches of 2026-11-21; NOT a priority claim):
Korec 1994 has natural density for Col_min(N) < N^theta only for
theta > log 3/log 4 = 0.7924. Tao 2022 has every f -> infinity but in
LOGARITHMIC density, and writes that iterating Korec fails because
uniform measure has no invariance under the map. arXiv:2111.06170
(generalised Collatz maps, 2021) extends Korec with the same kind of
exponent and calls natural density for Tao's theorem out of reach.
arXiv:2603.11066 (2026, exploratory, human-LLM) has no N^epsilon or
polylog natural-density statement in the parts read. No source was
found for natural density with thresholds N^epsilon (all epsilon>0)
or (log N)^C, which is what Corollaries 2-3 and the kernel statement
polylog_descent give. Stronger claims (any f, natural density) exist
only on Tao's method: this repo's written ND note and the external
unreviewed Nashida preprint cited in UNIFORM-MINIMUM-BOOTSTRAP.
The step that makes the iteration work is the first-passage transfer
(Lemma 2.3 / transfer_count): a quasi-invariance of counting measure
with loss N^2, affordable while exceptional sets are below N^-2.
Lean notes: `generalize` of a term containing big numeral powers hit
maxRecDepth; pass the terms to a small general lemma (cancel_rate)
instead. Unifying 2^1048576 with 2^(a+b) warns about the
exponentiation threshold; rewrite a+b first.
NOT REPLAYABLE: the final bound is vacuous below s=1541; replays
cover only the intermediate statements. No independent review of the
formal statement's reading is recorded.
Nothing hashes this record. It authenticates the power-saving record,
so re-run verify_first_passage_count.py after any change there.
Core-Lean techniques that worked (reuse): sets as lists with
Pairwise (<); length bounds by filter splitting; the integer
inequality (3h+1)^k*2h <= (3h)^k*(2h+k) for k<=h in place of e^(1/3);
word count through the two lifts r and r+2^L of a residue, with no
bijection; Chernoff by induction on Pascal's rule; first passage as a
bounded search function; chains as lists of (sigma,k) with a
recursive validity predicate; generalize large subterms, then calc
with Nat.mul_le_mul and ac_rfl; omega treats products as atoms.

FLOAT OBSERVATIONS (scratch, not certificates). All starts of D_s,
first passage below 2^mu, density relative to uniform on D_mu:
- squared L2 norm 2.79 (mu=8), 2.98 (12), 3.02 (16), 3.03 (20),
  constant in s for s<=27; sup about 1.1*mu (7.5, 14.6, 17.4, 21.2).
- TV between the laws from D_s and D_(s+1) is about
  0.36*2^(-(s-mu)/2): 0.178, 0.113, 0.071, ..., 0.0012 at gaps 2..15,
  the same for every mu. This is the size of counting noise among
  2^(s-mu) ancestors. Integer s only, so it says nothing about other
  dyadic phases.
  CORRECTION (referee enumeration, 2026-11-21): this law is a
  TRANSIENT. At mu=8 it holds to gap about 19 and then flattens:
  sum|p-q| = 4.85e-4, 3.19e-4, 2.48e-4, 1.94e-4, 1.82e-4 at gaps 20,
  22, 24, 26, 27 (1.95 to 8.3 times the law). Same crossover at
  mu=12. Do not extrapolate it.

HEURISTIC, NOT A THEOREM: in the branching picture of the inverse
tree the weights satisfy sum_a 3*4^-a = 1, the critical case for an
L2-bounded density. That matches the linear growth of the fixed-time
energy. With a floor (first passage) the size-biased backward walk
drifts down, 1/4 - (3/4)(b-1) = -0.189 per step, and is killed. This
is the expected reason the passage density looks L2-bounded.

DO NOT RETRY (analysed; blocked for elementary methods):
- an s-uniform transfer bound P(Pass in A) <= C(mu)*delta^eta. Any
  such bound gives bounded minima in natural density, so it is at
  least as hard as Tao's theorem. Every bounded-distortion count
  carries the passage-time and distortion factors N ~ log X.
- multiplying stage events along one orbit. An event on the first t
  parities after a passage factorises only against passages at least
  t bits lower, while t parities descend about 0.21 t bits.
- improving the exponent 2 zeta^2 log2(e) < 0.0494. It is the density
  of non-descending integers at the bottom scale (classical 0.95).
- an explicit positive density of convergence from the 2^68
  computation: the explicit bounds are vacuous below s about 1500.
REVIEW OF THE NATURAL-DENSITY NOTE (finished 06:50 local). A separate
model instance (adversarial brief, read-only; NOT a human) refereed
docs/NATURAL-DENSITY-ALMOST-BOUNDED.md with Tao's paper at hand, then
UNIFORM-MINIMUM-BOOTSTRAP (3)-(6) and RECORD-MINIMUM-DESCENT (5)-(10).
VERDICT: no error and no gap found. Lemma 2.1, Cor 2.2, Prop 2.3,
Lemma 3.1, every step of Prop 4.1 (including uniformity over all real
y, z in [x^alpha, x^(alpha^2)], hence all dyadic phases), Sections
5-6 and the bootstrap/record deductions were re-derived and judged
correct, CONDITIONAL on the cited external results (Tao Props 1.9 and
7.3 as published, Petrov's local limit theorem, a finite
irrationality exponent of log_2 3, the measure form of Erdos-Turan).
NOT checked: Tao's own proofs; the primary sources (quoted from
memory); any Lean file; verify_natural_density.py; the ten other
notes citing the target. Nothing was tested in its asymptotic regime
(m_0>=1 already needs log x >= 1e5).
FINDINGS, all citation or wording (the notes are Codex's: relayed by
hardline, NOT edited by this lane):
 C1 lines 181-183: "the repository's explicit bound gives mu<=5.2
    for h>=10^4000" is unsupported. EXPLICIT-LOG-GAP (1) assumes
    lambda>0 (one side); Lemma 3.1 needs ||h beta|| from both sides.
    Delete the sentence; Rhin suffices. (One-sidedness confirmed by
    me.)
 C2 lines 113-114: Tao's event E is his (6.2), not (6.1). (Confirmed
    in the local copy.)
 C3 lines 172-177: the weighted Erdos-Turan bound needs a reference
    (Niederreiter-Philipp 1973, or Selberg-Vaaler majorants); its 1/H
    term carries the total mass.
 W1 line 150: "Lemma 2.2(i)" is Tao's. W2 lines 189-193: the four
    float values understate sup over real tau of |R - 1/ln(4/3)|
    (2.1e-2 at tau=20, 2.8e-3 at 1e3, 1.1e-3 at 1e5). W3: the window
    k^0.6 holds only 38-55% of the mass for tau<=5000. W4 lines
    55-56: "uses nothing else about the family" is loose.
 N1 lines 343-345: the note's proof of c'(Z)<<1 departs from Tao's
    Lemma 5.3, whose last line in the local copy sums
    2^(-a_[1,m0]/2) over all words, which is (1+sqrt 2)^m0 and not
    O(1). The note's version (sum 2^-A (a+1) = 3 plus a tail) is
    right. (Last line of Tao's proof confirmed by me in the local
    ar5iv copy; his lemma holds with the unweakened bound
    2^-a_[1,m0] * a_m0.)
CALIBRATION (referee's exact enumeration, scratch /tmp/cz_referee_nd):
laws from windows with DIFFERENT dyadic phases do not approach each
other at feasible sizes: sum|p-q| about 3.7e-3 (x=2^8) and 5.5e-3
(x=2^12), flat in log2(y/x) up to 26, and the same for a phase shift
of 1/106 as for 1/2. This is the Fourier sum of Lemma 3.1: mode h has
amplitude 2/((2-beta)|ln 2 - 2 pi i h|) and decays at rate
(2 pi ||h beta||)^2/(2-beta)^3 per bit: h=53 gives 0.42% with e-fold
200 bits, h=665 gives 0.033% with e-fold 4.6e5 bits. The log^-c
stability of Prop 4.1 is consistent with the data and invisible in
any computation.

2026-11-21 LATEST MILESTONE: CENTRAL RECORD RESIDUE RESPONSE

New artifacts:
- docs/RECORD-RESIDUE-RESPONSE.md
- lean/RecordResidueResponse.lean
- verify_record_residue_response.py
- results/record-residue-response/{verification.json,axioms.txt,finite-checks.json,exit-residues.json}
README and ATTEMPT, including reproduction, are updated.

UNCONDITIONAL SUBLINEAR-DEPTH CONTROL:
Let nu_n=law(Y_w | A_n=2n,E_n) be the central actual canonical
record law; sigma=law(F_infinity | R_infinity), q=Pr(R_infinity)>1/4.
The chronological word(1,3,2,...,2) proves Pr(E_n|A_n=2n)>0 for
all n>=2: the first pair descends, cannot end at1, and its gap-two
tail stays above1 and descends. Supporting arithmetic is KERNEL.

For a prefix of length m<n,total s, its central/fair likelihood is
R(n;m,s)=Pr(A_(n-m)=2n-s)/p_n. The negative-binomial maximum is
b_(n-m-1)/2,where b_k=4^-k binom(2k,k),and p_n=b_n/2.
For m<=n-2, max R=b_(n-m-1)/b_n, whose square is<=n/(n-m-1).
Telescope4k^2(k-1)<=k(2k-1)^2. Hence the prefix TV is
  <=(m+1)/(2*(n-m-1)).
Kernel mode and ratio budgets support the WRITTEN count/probability.

For first exit T=j,total H_j=floor(j log_2 3), u_j=Pr(T=j)<=r^j,
r35/36. Forj<=n/2,n>=4, the exact product gives
|log R(n;j,H_j)|<=3j^2/n and0<R<=2, thus|R-1|<=6j^2/n.
The preceding exact counts plus tails enclose M2=sum j^2u_j<13
(partial about12.837341392263841). For unnormalized residue vectors
G_(n,m)=Pr(F_m=.,R_n | A_n=2n),G_m=q*sigma_mod3^m,
decompose R_m minus the disjoint later exits. Then
  ||G_(n,m)-G_m||_1 <=(m+1)/(n-m-1)+78/n
                         +36(4n+1)r^(floor(n/2)+1).
Forj>n/2 use R<=1/p_n<=4n; forj>=n useR0.
Adding the previous actual discrepancy
chi_n=4(n+1)^3*(3/8)^floor(n/36),n>=36,and normalizing gives
  TV(nu_n mod3^m,sigma mod3^m)
   <=4*[(m+1)/(n-m-1)+78/n+36(4n+1)r^(floor(n/2)+1)+chi_n].
It is O((m+1)/n) uniformly for m=o(n). At n4608,m64 the upper
bound is<1/8: use r^256<1/1000,r^2305<10^-27,chi_n<2^-128.
Those constants are kernel checked, population NOT ENUMERATED.
No Tao or(J) input. This is comparison with sigma's own projection,
NOT uniform lifting from coarse classes, nor full-depth convergence.

SIGNED RESPONSE AT FIXED DEPTH:
Use h(j,s)=(2j+3(s-2j)-(s-2j)^2)/4. Put
  B_m(z)=E[h(m,A_m)1_(R_m,F_m=z)]
       -sum_(j>m)h(j,H_j)Pr(T=j,F_m=z).
It has mass c from the preceding central mass theorem. For1<=j<=s,
n>=16s^2, |R(n;j,s)-1-h(j,s)/n|<=8s^4/n^2. Proof:
|h|<=s^2, logarithmic remainder<=2s^3/n^2, |log R|<=1/8,
then the elementary exponential remainder. All analytic steps WRITTEN.

An explicit unnormalized L1 remainder, for M>=m,16M^2<=n, is
  8*(V_m+M4)/n^2+(4n+1)*(a_mM+T0(M))
    +((9m^2+6m)*a_mM+T2(M))/n,
where V_m=EA_m^4=16m^4+48m^3+60m^2+26m,
a_mM=2^m*(3/4)^M, M4=sum j^4u_j<15080,
Tk(M)=sum_(j>M)j^k r^j. The base tail uses E(4/3)^A_m=2^m
and E[A_m^2*(4/3)^A_m]=(9m^2+6m)*2^m. Choose M=floor(sqrt n/4).
Exponential actual transfer and normalization prove, for fixed m,
  nu_n_mod3^m = sigma_mod3^m+Gamma_m/n+O_m(n^-2) in L1,
  Gamma_m=(B_m-c*sigma_mod3^m)/q.
The signed vectors have mass0 and are consistent under projection.
New written bound: D=A_m-2m has mean0 and variance2m, while
h=m/2+3D/4-D^2/4, so E|h|<=m+3/4*sqrt(2m). The later-exit
score L1 is <13. Thus ||B_m||_1<=m+3/4*sqrt(2m)+13 and, since
q>1/4, ||Gamma_m||_1<=8*(m+3/4*sqrt(2m)+13). This is a linear
growth bound, not uniform bounded variation or a finite-variation
signed measure on full 3-adics. Combining the explicit remainder (9)
with M=floor(sqrt(n)/4) gives the written growing-depth strengthening:
for every m=o(n^(1/4)), ||nu_n^[m]-sigma^[m]-Gamma_m/n||_1=o(1/n).
Indeed the polynomial contribution is O((m^4+1)/n^2), and both
cutoff tails decay like polynomials times 2^m*(3/4)^M+r^M; actual
transfer is exponentially small. This improves the zeroth-order bound
but says nothing at integer-scale depth. New exact rational checks
averaging the absolute base-prefix likelihood remainder (record-free)
for (m,n)=(1,100),(2,100),(4,100),(8,256),(16,1024) give n^2 times
remainder 0.719885,2.109127,7.004702,25.555072,95.377594, consistent
with O(m^2) instead of the pointwise O(m^4); this is only a finite
check, not a proved estimate, and ignores first-exit remainders.
Rigorous cutoff remains m=o(n^(1/4)). No new result about individual
orbits. Python compilation and diff check pass.

BIAS DERIVATIVES AND WHY ONE BIAS PARAMETER IS INSUFFICIENT:
For p near1/2, define G_p,m=Pr_p(F_m=.,R_infinity),q_p=sumG,
sigma_p=G_p,m/q_p,using positive gaps p(1-p)^(a-1).
On p in[15/32,17/32], the rational envelope expectation is
35p/(8+20p)<=595/596<1. First-exit weights and derivatives have
uniform geometric tails times polynomials; base prefix moments
are finite. Thus the finite projections are C2 near1/2 (WRITTEN).
For weightw of lengthj,total s,D=s-2j, at p1/2:
  w'/w=-2D, w''/w=4(D^2-s), h(j,s)w=-w''/16-w'/4.
So B_m=-(1/16)G''_(1/2,m)-(1/4)G'_(1/2,m).

Exact interval results at modulus9, approximate values:
 z       sigma          Gamma           D=d sigma_p/dp at1/2
 1   .311368016974   .182587790194    .185872921958
 2   .199518904207   .092212726974    .100064322507
 4   .145861128038  -.048849538134   -.048995127031
 5   .187852245957   .002196196559   -.002140388902
 7   .102110176623  -.101255278665   -.107181138815
 8   .053289528200  -.126891896928   -.127620589717
Other residues are exactly0. Projection to1mod3 gives
  .0324829733946<Gamma_1(1)<.0324829733948.
Hence actual normalized mod3 TV equals Gamma_1(1)/n+O(n^-2),
making the fixed-depth1/n rate SHARP even after conditioning E_n.
The mod9 leading TV coefficient lies in
(.2769967137273,.2769967137277).

Intervals certify abs(Gamma1*D5-Gamma5*D1)>3/4000 and
abs(D1)+abs(D5)<19/100. Thus for ANY realdelta,
max_(z1,5)|Gamma_z-delta*D_z|>1/256. Rational budget is KERNEL.
For EVERY sequence p_n->1/2,
  liminf n*TV(nu_n_mod9,sigma_p_n_mod9)>=1/256.
Bounded n(p_n-.5) uses convergent subsequences and the determinant;
unbounded magnitude makes scaled error diverge at residue1.
This is a WRITTEN asymptotic obstruction to a nearby one-parameter
bias adjustment, not to every richer conditional restart law.

COUNTING/INTERVAL CERTIFICATE DETAILS:
At modulus9, surviving prefix counts satisfy
 c_j(t,z)=1_(t>H_j)*sum_(v<t)c_(j-1)(v,z-3^(j-1)*2^-t),
with shifts zero forj>2. Independent binary recurrence retains
the first two odd-letter contributions, then freezes the residue.
They agree in all2048*9 cells through total3246, and their sums
match the authenticated old scalar counts. Base prefix total cutoff
is256; its probability tail<=4*(3/4)^256, and score tail<=48 times
that. Exit tail errors use Tk(2048). Weight-derivative tail bounds
are2*T1 and12*T2; base errors2 and8 times the second-moment tail.
Rational interval operations prove the signs and determinant.
A separate closed depth-one base (G=1/3,B=4/27 for1mod3), followed
by later exit subtraction, agrees with the projected intervals.

VERIFICATION passed2026-11-21T04:54:16.148681+00:00:
- 21 new kernel roots,3 reused mode/score/exit roots; six fresh
  sequential modules,4.461s,standard axioms only,no native evaluation.
  Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- 18432 independent exit-residue cells,2048 lengths,clock3246.
- 256 central residue vectors (n3..256,512,1024) agree with an
  independent first-exit decomposition; ten exact coefficient-record
  samples through n2048 illustrate but do not prove the asymptotics.
- 2551 pointwise prefix peak checks;31 exact prefix TV checks,
  24 informative bounds;254 exit likelihood checks;128 general
  first-order likelihood remainder checks.
- 65535 words,total<=16;20130 actual records,90 independent finite
  exit-residue cells;127 positive central witness lengths n2..128.
- Authenticated81 parent manifest entries;new manifest20.
- Reproduce: python3 verify_record_residue_response.py --threads 16

All this lane's jobs are terminal. No new external analytic input,
agents, installations, credentials, staging or commits. Concurrent
first-passage proofs and the Claude handoff were preserved. Index
entries SHA256 still a1f6bc103d56331babe273089d9a096f708aea4114f6909f8c909c90b7d62aea.
NEXT RESEARCH: retain the signed conditional law, not merely a changed
geometric bias. The result controls any sublinear coarse depth,
but still leaves finer integer digits and exceptional orbits open.

NEXT SOURCE AUDIT (concurrent review received during this milestone):
Before using the old natural-density note as a fresh dependency,
address the citation/wording findings in the Claude block above.
C1 is independently confirmed: EXPLICIT-LOG-GAP(1) is ONE-SIDED and
does not justify the claimed two-sided irrationality exponent5.2.
Do not reuse that sentence; the finite Rhin exponent is the intended
remaining input. C2 changes the Tao exceptional-event reference to
(6.2). C3 should display total weighted mass/H and cite a primary
Erdos-Turan majorant source. W1 must name Tao's Lemma2.2(i).
W2/W3 are warnings not to extrapolate the four finite renewal values
or the finite k^0.6 window. W4 qualifies the scale-family assertion.
No older source or manifest has been changed yet. Editing
docs/NATURAL-DENSITY-ALMOST-BOUNDED.md affects14 directly referencing
records (including central-bridge-density and uniform-minimum-bootstrap)
and their downstream hash chain; prepare one complete correction and
refresh verification sequentially, reusing prior checks where allowed.
The current residue theorem uses NONE of those external density inputs.
Local review sources are /tmp/cz_referee_nd/tao.txt and the other
/tmp/cz_referee_nd files. The separate model review found no proof gap
conditional on external inputs, but did not recheck those primary
sources; it is not a human review. Tavily skill was reread while
scoping the audit, but no search or installation was run this turn.


---

## Standing context (moved here from the 2026-10-08 base memory)

These durable sections were in the original base memory. They were moved
verbatim to keep them with the current status. Workspace paths and tool
details in them are dated; check them before relying on them.

## Objective and honest status

The long-term objective is a proof or disproof of the positive-integer
Collatz conjecture. No complete proof or positive-integer counterexample has
been found. Follow the latest user request when deciding what work to do next.

Two broad possibilities still require exclusion: nontrivial positive integer
cycles and nonperiodic divergent orbits. Ruling out the remaining mechanical
mask family would not by itself settle either broader problem completely.

On 2026-09-13 the user asked whether progress felt nearer 30% or 70%.
The assistant's explicitly subjective answer was nearer 30%, possibly below,
as a description of the maturity of the approach. This is **not** a measured
completion percentage, a probability of success, or a mathematical result.
We have useful restrictions but no convincing complete proof strategy with
only a few manageable gaps. Preserve this candid assessment rather than
inferring that a proof is imminent from the user's encouragement.

## Working preferences and environment

- The user wants continuity with the research direction in
  [codex-session-transcript.md](codex-session-transcript.md), rather than
  repeatedly restarting the initial analysis. Search relevant transcript
  sections when needed; current corrected notes supersede historical claims.
- The user stages and commits during ongoing work. HEAD and the index can
  change between commands. Inspect status, preserve their work, and leave
  staging/committing to them unless they explicitly request otherwise.
- Current workspace (2026-10-21):
  `/home/jeannaude/Documents/collatz-conjecture--expansion`, Linux, bash,
  timezone Africa/Johannesburg. Earlier macOS descriptions in dated
  entries are historical. Allow longer Rust/Lean runs. On 2026-10-21
  the user explicitly authorized increasing Lean threads for speed;
  the latest verifier uses16 threads per process, with dependent builds
  in sequence. A short tool timeout is not a mathematical or build failure.
- The user has cloned `/Users/jean/Personal/collatz-two-coordinate-obstruction`.
  Prefer this local source for further review. On 2026-10-13 its clean HEAD
  was `a7275d5a73814d3d9a400c6fe6577de9542b03a3`. The local review and
  exact source/finite-check scope are in `docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md`.
- [lean-toolchain](lean-toolchain) pins `leanprover/lean4:v4.33.1`.
  The last verified compiler commit is
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
  The latest verified executable is `/tmp/lean-4.33.1-linux/bin/lean` on
  Linux; this temporary path may need restoration in a later session.
  The installed elan directories had4.33.0 and4.31.0, and `lean` was not
  on PATH. The new verifier accepts `--lean /path/to/lean` and enforces
  version4.33.1 and the recorded commit. Recheck Rust if needed.
- The research Lean modules use standalone Lean without Mathlib or a Lake
  project. Build imported `.olean` files into a temporary directory and
  supply that directory through `LEAN_PATH`.
- The user said the local `.env` contains a `SUDO` credential and authorized
  its use for necessary package installations. The password itself has not
  been copied into this memory. Access it only when needed for an authorized
  installation; never echo it, embed it in visible command arguments or
  artifacts, or stage the file. Recent research checks needed no installs.

## Known implementation issues and research cautions

Two tooling issues were reproduced during the initial analysis and remain
unfixed in the code inspected on this date:

- [src/bin/residue-sieve.rs](src/bin/residue-sieve.rs): canonical-path
  comparison misses distinct hard links to the same inode. Aliased
  certificate and manifest destinations can overwrite the certificate.
- [bench/compare.py](bench/compare.py): the certificate path from a
  historical manifest can be an absolute path from the previous Mac.
  The check-only path then fails on Linux.

These are separate from the current mathematical research. Recheck their
current status before fixing them.

Keep these distinctions explicit when continuing:

- Distinct subset sums as ordinary integers need not be distinct modulo `D`.
- Compatible local residues and positive rational cycles are not integer cycles.
- An equivalent normalized equation is not a new exclusion.
- Finite bounds, however large, do not measure distance to a universal proof.
- Kernel lemmas do not automatically certify the written analytic or
  combinatorial arguments that use them.
- Progress on a restricted cycle family does not settle wider cycles or
  nonperiodic divergence.

The next research advance must address the remaining full-denominator
equation or add an argument covering every positive-integer orbit. Fixed
small-modulus consistency alone has the limitations recorded above.
Treat this as a direction to investigate, not a promised proof strategy.

## Persistence mechanism

[AGENTS.md](AGENTS.md) points future repository sessions to this file.
Repository-level AGENTS.md discovery is documented in
[the official OpenAI instructions guide](https://learn.chatgpt.com/docs/agent-configuration/agents-md).
This is explicit file-based project memory, not a claim that a separate
account-level memory service was updated.

