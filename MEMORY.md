# Collatz project memory

## Memory files (read this first)

On 2026-11-21 this memory was split across several files so that each stays
well below tool read limits. All text was moved verbatim; nothing was
deleted or reworded. This file holds the current status and standing
context. The numbered archives are historical, numbered oldest first.
Newer entries, source files and verification records take precedence.

| File | Dates | Contents |
|---|---|---|
| [MEMORY.md](MEMORY.md) | 2026-11-21 to 11-27 | Current status; 2026-11-27 Claude lane, two milestones (survivor collision criterion with the family of additive constants; survivor binary continuation: exact structure and certified cancellation); concurrent Claude lane (first-passage count kernel theorem, power-saving descent, natural-density review); latest Codex milestone (central record residue response); standing context at the end |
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

