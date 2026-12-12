# Low-value audit of this repository

Date: 2026-12-12. Audited commit: `8a37a48` (working tree clean, so every file
named here can be restored from git).

Question asked: which parts add little toward proving or disproving the
positive-integer Collatz conjecture, are duplicate work, or are Lean statements
that give only a weaker bounded answer, and so should be deleted to cut the
context that agents spend reading the repository.

**Outcome, same day.** The delete tiers were removed from the working tree
(2,863 files, 43.0 MB, leaving 225 tracked files and 3.3 MB). The change is on
branch `cleanup/remove-low-value-lanes`; `git show 8a37a48:<path>` or
`git checkout 8a37a48 -- <path>` brings any removed file back. `ATTEMPT.md`,
`README.md` and the top of `MEMORY.md` were rewritten short. Section 6 lists
every other change. The tier of every file that was tracked at `8a37a48` is in
[low-value-audit-paths.tsv](low-value-audit-paths.tsv) (columns: tier, bytes,
path).

## 1. Answer in brief

- **About 92% of the repository by size (43.0 MB of 46.7 MB, 2,863 of 3,088
  files) adds little toward the conjecture.** A quarter is clutter with no
  research content. The rest is bounded checks, three long chains of work that
  each ended at a restatement of the original problem, and closed dead ends.
- **None of the lanes moves the conjecture forward.** Seven independent
  reviews, one per group of lanes, each reached that conclusion for their
  group. This matches the repository's own statement in `AGENTS.md` and
  `MEMORY.md`.
- **What is worth keeping is about 3.3 MB (225 files):** the survivor-count
  work with its kernel proofs, one kernel theorem on how many starts fail to
  descend, a small cycle core, the orbit-packing bound, the literature survey
  and the shared tooling.
- **The largest context cost is not the bulk.** `AGENTS.md` tells every agent
  to read `MEMORY.md` and then `ATTEMPT.md` at the start of a session: 366 KB,
  roughly 90,000 tokens, before any work. After the rewrite the two files are
  77 KB, roughly 19,000 tokens.

## 2. Where the context went before the cleanup

| File | Size | What it holds |
|---|---|---|
| `ATTEMPT.md` | 269 KB | One section, "The two unresolved possibilities", is 193 KB: a running log with a paragraph per lane, including every abandoned lane |
| `MEMORY.md` | 97 KB | 37 KB is the log of removing the Python files (batches 9 to 11), with no mathematics. Lines 617 to 1446 restate the survivor write-ups |
| `README.md` | 95 KB | 89 KB is a table with one long row per file |

No verification record held a current hash of these three files (all such pins
were already stale, per `record-dependencies --pinned-by`), so rewriting them
broke no verifier. The table shows the sizes before the rewrite.

## 3. Tiers

Sizes are tracked bytes at `8a37a48`.

| Tier | Size | Files | Verdict |
|---|---|---|---|
| T0 clutter, no research content | 11.6 MB | 599 | Deleted |
| T1 bounded checks and the generalized `ax+c` study | 3.6 MB | 74 | Deleted |
| T2 abandoned chain: minimum lanes | 7.1 MB | 1,119 | Deleted, summary paragraph kept |
| T2 abandoned chain: return, deficit and clock lanes | 3.8 MB | 457 | Deleted, summary paragraph kept |
| T2 abandoned chain: record and profinite lanes | 7.6 MB | 138 | Deleted, summary paragraph kept |
| T3 dead ends: early aperiodic lanes | 4.8 MB | 193 | Deleted, summary paragraph kept |
| T3 dead ends: density and weighted lanes, external replay | 3.2 MB | 218 | Deleted, summary paragraph kept |
| T3 dead ends: restricted cycle families | 1.3 MB | 68 | Deleted, summary paragraph kept |
| Rewrite: `MEMORY.md`, `ATTEMPT.md`, `README.md` | 0.46 MB | 3 | Rewritten short |
| Keep, core | 2.4 MB | 95 | Kept |
| Keep, secondary | 0.7 MB | 118 | Kept; cut later if you prefer |
| Infrastructure | 16 KB | 6 | Kept |

Four files counted in the record and profinite row were put back afterwards
(section 6), and one unused helper in the core row was removed.

Inside the delete tiers, 31 MB of the bulk is `results/`. About 1,800 of its
2,482 files are Lean build logs, and most are copies of the same few logs
repeated in every lane that re-validated them.

### T0. Clutter with no research content

- `codex-session-transcript.md` (3.2 MB): raw transcript of the first session.
  Only `MEMORY.md` refers to it.
- `MEMORY_1.md` to `MEMORY_11.md` (1.0 MB): archived handoff logs.
- `results/python-removal/` (1.5 MB, 129 files): records of the Python removal.
- `results/rust-port-validation/` (3.2 MB): includes two more copies of the
  384 KB search certificate and two more of the 1.2 MB search output.
- `results/lean-4.33.1/` (1.7 MB): toolchain migration logs.
- `results/predecessor-density-review/build/` (389 logs) and `progress.json`,
  which is byte-identical to `verification.json` in the same directory.
- `COLLATZ-EXPANSION.pdf` (the README says it is stale), `RUST-PORT.md`,
  `tools/python-rust-inventory.sh`.

One point for you to decide: the 141 `rust-parity.json` files are the evidence
that rule 4 of the Python to Rust rule asked for. They go with their lanes when
a lane is deleted. For kept lanes I left them in place.

Not tracked, on disk at the time of the audit: `__pycache__/` (1.3 MB of
compiled files from Python sources that no longer exist), the two GPU binaries
(2.4 MB each) and `target/` (102 MB).

### T1. Bounded checks and the generalized family

These are the "weaker bounded answer" items.

- **Counterexample search.** 1,257 chosen starts above 2^71 reach 1. These are
  isolated points; the published verification covers every `n` below 2^71
  (cited in `REPORT.md`). Files: `CollatzSearchCerts.lean` and
  `CollatzSearchCertsRust.lean` (two near-identical 384 KB files),
  `src/main.rs`, `src/search.rs`, `src/seeds.rs`, `src/certificates.rs`,
  `results/counterexample_search*.json` (two files of 1.2 MB).
- **Residue sieve to depth 26.** A standard sieve of residue classes that
  descend, shallower than published ones (reviewer's recollection).
  Files: `CollatzResidueCerts.lean`, `lean/ResidueSieveBody.lean`,
  `src/residue.rs`, `src/bin/residue-sieve.rs`.
- **July study of `ax+c`.** `REPORT.md`, `COLLATZ-EXPANSION.md`,
  `CollatzTheory.lean`, `CollatzFrontier.lean`, `CollatzCerts.lean` (range
  certificates for `n` up to 100,000), `Period2Certs.lean`,
  `Period3Certs.lean` (window certificates), `collatz.cu`, `universal.cu`,
  the `analyze`, `verify-universal` and `verify-frontier` programs and the
  loose files in `results/`. It is about other maps, its theorems are
  elementary, and no later Lean file imports any of it.

### T2. Three abandoned chains

Each chain is a sequence in which every lane closes one gap and opens the next.
In all three the final target is equivalent to the conjecture, and nothing
written later uses the chain.

- **Minimum lanes** (32 write-ups, 32 Lean files, 31 verifiers,
  2026-10-14 to 10-26). First target: a uniform linear budget for orbit minima,
  which `MINIMUM-TAIL-RIGIDITY` shows is the conjecture itself. Second target:
  every least counterexample has a smaller predecessor that merges with it,
  again equivalent. The "ladder", "five" and "seventeen" lanes treat the
  families `8^R-5`, `2*8^R-5` and `4*8^R*w-5`. These have zero density and
  nothing places a least counterexample in them. Each lane settles one residue
  of a 2-adic split and leaves the opposite one. Paused on 10-26 and never
  resumed. No Lean file, write-up or Rust source outside the chain uses it.
- **Return, deficit and clock lanes** (34 write-ups, 37 Lean files,
  2026-10-13 to 10-16). Start: bound the refinement energy of the escape
  weight. The method tops out at `E_s = O(sqrt s)`. The return-density
  exponents were meant for a pairing that a later lane shows cannot exist if
  the conjecture is true. End: a statistic `b` with "`b = 0` if and only if
  the conjecture holds". All headline results are written proofs averaged over
  residue classes; none is a kernel proof or a statement about one orbit. Only
  the minimum lanes build on it.
- **Record and profinite lanes** (17 write-ups, 2026-11-20 to 11-21). The
  profinite theorems are corollaries of Tao's 2019 result and hold equally for
  `3x-1`, so they cannot decide the conjecture. The record chain tried to make
  each record minimum a fresh, well-mixed population; three of its own lanes
  show that this restart fails. It ends at expansions of residue laws on a
  vanishing fraction of the digits. Two of its tables are 3.7 MB and 1.3 MB.

### T3. Closed dead ends and restricted families

- **Early aperiodic lanes** (`APERIODIC-ATTEMPT.md` sections 4 to 24 and the
  Lean files behind them). Ranking functions, Büchi automata, bounded meeting
  horizons, inverse-tree counts, half-slope and first-slope certificates. Every
  template tried is excluded, or the hypothesis left is as hard as the
  conjecture. Two parts are superseded inside the set (the linear and quadratic
  rank templates by the orientation lemma).
- **Density and weighted lanes.** The density results are conditional twice
  over: on an unrefereed written upgrade of Tao's theorem to natural density,
  and on an external claim that predecessor sets have positive lower density.
  Two explicit modified maps keep every density, passage and packing property
  used and still have an escaping orbit, so this toolkit cannot exclude
  divergence. The replay of the external proof (389 build logs) is an audit
  trail.
- **Restricted cycle families.** `CYCLE-ATTEMPT`, `CYCLE-EXTREMA`,
  `CYCLE-WORDS`, `GENERAL-CYCLE-DEFECTS`, `PERIODIC-OBSTRUCTION` and
  `PREFIX-REPETITION` restate or are weaker than classical results. The
  mechanical one-swap and distance lanes and several mask lanes are either
  superseded by the cycle core below or show that a test cannot decide
  integrality. Six of the notes in this group were kept after all, because
  the proofs of the cycle core cite them (see section 4).

## 4. What to keep, and why

**Core.**

- **Survivor lane** (2026-11-27 to 12-02): `docs/SURVIVOR-BALLOT-BOUNDS.md`,
  `SURVIVOR-BINARY-CONTINUATION.md`, `SURVIVOR-COUNT-MOST-LENGTHS.md`,
  `SURVIVOR-DECAY-EVERY-LENGTH.md`, `SURVIVOR-DECAY-EFFECTIVE.md`,
  `SURVIVOR-DECAY-UNIFORM.md`, `SURVIVOR-COLLISION-CRITERION.md`,
  `DIGIT-RUN-LINEAGES.md`;
  `lean/SurvivorBallotBounds.lean` (57 root theorems, no proof holes),
  `lean/SurvivorLocalLaw.lean`, `lean/challenge/`, `tools/lean-compare/`,
  `src/lean_kernel.rs`, `tests/lean-hostile/`, and their verifiers and
  records. Its records depend on no other lane. The reviewer would have cut
  the collision note to a few lines; it stays because the most-lengths note
  takes one lower bound from it and the reviewer had not read all of it. The
  two notes that posed the lane's question,
  `CONDITIONAL-FOURIER-OBSTRUCTION.md` and `INTEGER-HORIZON-TRANSITION.md`,
  stay as notes; their Lean files and verifiers went with the profinite
  lanes.
- **`lean/FirstPassageCount.lean`** with its write-up: a kernel theorem, for
  every `m >= 70`, bounding how many starts below `2^s` stay above `2^m` for
  `50s` steps. It is a count of starts, not a bound on any orbit.
- **`docs/COEFFICIENT-STOPPING.md`** and its Lean file: finite (19,456 steps)
  and weaker than published work, but the survivor write-ups cite it.
- **`CollatzAffine.lean` and `CollatzContradiction.lean`**: the shared
  definitions and the formal statement of the conjecture.
- **Literature survey**: `reports/` and three of the five notes in
  `research_notes/` (the reviewer would drop `other_routes_and_recent_work.md`
  and `openai_math_repository.md`; I left all five in the keep list).

**Secondary.** Results about all cycles or all orbits that nothing later uses.
Keep or cut as you prefer.

- Cycle core: `EXPLICIT-LOG-GAP`, `NARROW-CYCLE-MASKS`, `MASK-RESONANCE`,
  `MASK-SPAN-BOUND` and their Lean files. They give `20M > 49m` for every
  nontrivial cycle (`m`, `M` the least and greatest odd elements). The
  excluded region is one where no cycle is expected, and the proof rests on an
  in-house written logarithm bound that nobody has reviewed. Kept with them,
  because their proofs cite them: `MECHANICAL-MASKS`, `MASK-CYCLE-OBSTRUCTIONS`,
  `MASK-TRANSITIONS`, `MASK-DENSITY`, `MASK-FOLDED-ORDER`, `FOLDED-CYCLES` and
  the five small Lean files their records pin.
- Orbit packing: `ORBIT-PACKING-BOOTSTRAP`, `FINITE-PATH-PACKING`,
  `CollatzPacking.lean`. A necessary condition that fast-growing orbits also
  satisfy.
- `POWER-SAVING-DESCENT` (the written proof behind the first-passage theorem)
  and `NATURAL-DENSITY-ALMOST-BOUNDED` (a claimed strengthening of Tao's
  theorem; the weakest-supported strong claim in the repository).

**Honest limit of the kept material.** The survivor lane sharpens the classical
stopping-time sieve. Its exponent is classical; the explicit two-sided
constants appear to be new. Its own write-ups show it cannot reach the
conjecture: every estimate is identical for `3x-1`, the proved depth is about
`log t / log log t` against a needed depth near `19t`, and the theorems say
nothing below `t = exp(280,000)`. Only the counting lemmas are kernel-checked;
no person has read the written proofs.

## 5. Text to carry forward

If the delete tiers go, these paragraphs replace them so that nobody redoes the
work. They are the reviewers' summaries, lightly trimmed.

**Divergent orbits, necessary conditions only.** `U^l` is injective on a
nonrepeating orbit `O`, so each parity-weight class of an aligned `2^l` block
holds at most `min(C(l,j), 3^j)` points. Hence `O` has at most `C * L^sigma`
points in any window of length `L`, with `sigma = H_2(log_3 2)`, about 0.95; the
reciprocals of its values converge; and `3^k / 2^(H_k)` tends to infinity.
Exponential growth satisfies all of this. Nothing bounds growth from above.

**Dead ends for ranking and search.**
1. Büchi models of parity streams: sound ones accept only eventually cyclic
   orbits.
2. Ranking functions: with a well-founded rank and a verified base, "some
   forward or inverse neighbour decreases" forces a forward decrease at every
   step. That is impossible for ranks monotone in `n` at finitely many fixed
   valuation or residue features, for finitely many affine formulas, and for
   additive binary-window scores.
3. Bounded search: for `n = -1 (mod 2^K)` and `n = 0 or 1 (mod 3^K)` no
   smaller `m` meets the orbit of `n` with both times at most `K`.
4. Residue classes modulo `2^A * 3^B` cannot separate convergent from
   nonconvergent starts.
5. A time `K <= n` with `3^w / 2^K <= 1/2` gives descent; proving that it
   exists is as hard as the conjecture.
6. The real sum of the Collatz series of a parity word does not determine its
   2-adic value (explicit aperiodic word: real sum -2, odd 2-adic sum).

**Density toolkit.** External input (Mazur, Lean replayed here, not refereed):
for `a > 0` not divisible by 3 the predecessor set of `a` has positive lower
natural density. With it, upper density one of convergence would prove the
conjecture; that premise is unproved. Under the unrefereed natural-density
version of Tao's theorem, the law of orbit minima exists and the conjecture
holds if and only if its mass at 1 is one. Two explicit modified maps keep all
these density, passage, packing and congruence properties and still escape, so
a proof must use the exact arithmetic of `3n+1`. Also closed: contraction of
weighted survivor mass (equivalent to the conjecture), a spectral gap for the
killed operator (none exists), finite exit certificates, odd and even credit
bounds.

**Return, deficit and clock lanes.** The escape-weight refinement energy
satisfies `E_s = O(sqrt s)` and coalescence caps cannot do better. Reversed
drift is the whole difficulty and no pointwise charge to parent losses works.
The return-image density lies in `L^p` for `p < 5/4`; `L^2` is open. The
intended pairing with accumulated gradients is closed: if the conjecture holds,
no uniform `L^p` bound (`p > 1`) on those gradients exists. A bounded pointwise
lifetime deficit is stronger than the conjecture. End point: the conjecture
holds if and only if a limiting constant `b` is zero, and every identity found
holds for every `b`.

**Minimum lanes.** With `m(n)` the orbit minimum, the budget
`sum over n <= N of m(n) * [m(n) > H] < N` for all `N` holds if and only if
all minima are at most `H`. Nothing weaker suffices. Proved without
hypotheses: the mean of that sum is at most `2 * (29/15)^k + k/2` with
`k = floor(log2 N)`. No fixed inverse even-budget gives a least counterexample
a smaller merging predecessor. `8^R - 5` is never a least counterexample; the
partial exclusions for `2*8^R-5` and `4*8^R*w-5` each leave an opposite-residue
branch. Do not resume.

**November lanes.** Syracuse densities lie in `L^p` only for `p < 2`. Fourier
decay fails after conditioning on survival (a coefficient above 4/5). A record
minimum is not a fresh start: its law sits on `3^n` of `3^(n+j)` points, and
height and residue stay dependent at order `r^(-1/2)`. The profinite theorems
hold equally for `3x-1`.

**Cycles.** Classical, do not redo: a positive halving word gives a cycle if
and only if `D = 2^N - 3^k > 0` and `D` divides `W` (kernel-checked in
`CollatzCycleCriterion.lean`); an eventually periodic itinerary forces an
eventually periodic orbit; mechanical words maximise the rational cycle
minimum. Where it stops: unrestricted "mask" words beyond period `10^4000` are
open; closing them needs an effective irrationality exponent for `log_2 3`
below 3.82 (best cited 5.12) and would give only `M/m >= 8/3`. Residues modulo
`2^a * 3^b`, fixed small divisors of `D`, rank order, height and count budgets
cannot decide integrality: rational mask cycles pass all of them.

**Survivor lane, what not to retry.** Every estimate is the same for `3x-1`,
so no bound on coefficient moduli can show that no start survives. Fourier
methods cap near `gamma * t` bits against about `19t` needed. The rate is
capped by a barrier unchanged since Stewart 1980; the subspace theorem and
`abc` give no rate. Averaging over lengths, or over `D` in `3x-D`, proves
nothing for one length or for `D = 1`.

## 6. What was changed besides the deletion

- `src/lib.rs`: now only declares the six shared modules. The search, sieve
  and rank-search modules and three unused helper functions are gone.
  `src/verify_helpers.rs` had no user left and was removed.
- `Cargo.toml`: `default-run`, the `z3` feature and the `search-graph-ranks`
  entry are gone. The dependencies and `Cargo.lock` are unchanged.
- `ATTEMPT.md`: rewritten, 269 KB to 16 KB. Section 4 holds the paragraphs of
  section 5 above.
- `MEMORY.md`: the Python-removal log (37 KB) and the archive index were
  replaced by one entry for 2026-12-12; the survivor-lane blocks and the
  standing context are as they were, apart from two references to removed
  files. 97 KB to 61 KB.
- `README.md`: rewritten, 95 KB to 3 KB.
- `AGENTS.md`: the sentence about the memory archives now points to git.
- `CLAUDE.md` was not touched. Its list of existing Python and Rust pairs
  names programs that are gone.
- The kept notes in `docs/` were not edited, because verification records pin
  their digests. Ten of them still link to removed notes.

State of the checks afterwards:

- `cargo build --release --locked --all-targets` and
  `cargo test --release --locked` pass. 19 programs are left in `src/bin`.
- No kept Lean file imports a removed one.
- Every kept Lean file compiles with Lean 4.33.1.
- 25 verification records are left, with no stale pin between records; 17
  have a program. All 17 were run in a private copy of the trimmed tree and
  16 passed, including every survivor verifier, `verify-first-passage-count`
  and `verify-power-saving-descent`.
- `verify-coefficient-stopping` stops: it re-hashes the files of its parent
  record `conditional-fourier`, which was removed. Its Lean file still
  compiles.
- Four files of the removed profinite lane were put back byte for byte,
  because the record of `power-saving-descent` pins them and
  `verify-first-passage-count` re-hashes that record's pins:
  `lean/SyracuseEnergy.lean`, `lean/ProfiniteErgodicity.lean`,
  `results/syracuse-energy/verification.json`,
  `results/profinite-ergodicity/verification.json`. The first run of the
  check caught this; the static check before the deletion had missed it.
- Five records without a program pin notes that are gone (`packing-bootstrap`,
  `mask-decoder`, `folded-density`, `structural-restrictions`,
  `syracuse-energy`). They are history.

Not tracked: `__pycache__/` and the two GPU binaries were deleted afterwards
at the owner's request. They are not in git; the CUDA sources are, at
`8a37a48`. `target/` was left alone.

## 7. How far to trust this

- The reviews read statements, scope sections and theorem headers, not proofs.
  No Lean or verifier was run. They do not vouch for the written arguments.
- Comparisons with published work are the reviewers' recollection unless the
  repository itself cites the source. Whether the kept results are new needs a
  person to check.
- "Nothing later uses it" was checked mechanically for Lean imports, Rust
  module use and record pins, and by search for citations in the write-ups.
- The external positive-density claim would, if correct, go well beyond the
  published literature the reviewers know. Every conclusion that says "with
  the external input" inherits that.
