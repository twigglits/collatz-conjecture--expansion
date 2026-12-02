# Collatz project memory — archive part 10 (2026-11-27)

Archived verbatim from MEMORY.md on 2026-12-01, when that file reached
about 100 KB. Contents: the two 2026-11-27 blocks that were then its
oldest, both of the Claude lane (Fable 5.2, user goal "solve the
conjecture"): its second milestone and, below it, its first.
Original MEMORY.md lines 1183-1508 (as the file was on 2026-12-01).

This is historical handoff text. Words such as "latest", "top memory",
"above" and "below" refer to the file as it was when written. Current
status and the file index: [MEMORY.md](MEMORY.md). Older part: [MEMORY_9.md](MEMORY_9.md). Newer part: [MEMORY_11.md](MEMORY_11.md).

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

---

