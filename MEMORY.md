# Collatz project memory

## Memory files (read this first)

On 2026-11-21 this memory was split across several files so that each stays
well below tool read limits. All text was moved verbatim; nothing was
deleted or reworded. This file holds the current status and standing
context. The numbered archives are historical, numbered oldest first.
Newer entries, source files and verification records take precedence.

| File | Dates | Contents |
|---|---|---|
| [MEMORY.md](MEMORY.md) | 2026-11-30 to 12-02 | Current status; 2026-12-02 the removal of the Python verifiers (Rust pairs, shared modules, what blocks the switch); 2026-12-01 Claude lane (Lean KERNEL PROOFS of the two-sided ballot bounds, the completions lemma and the zero law; an EFFECTIVE rate at every length from Yu's theorem, with a bound below the sieve count; decay of the survivor coefficients at EVERY length, ineffective; two-sided ballot bounds for survivor classes); 2026-11-30 Claude lane, second milestone (digit-run lineages of h*3^-n with the subspace-theorem bound); standing context at the end |
| [MEMORY_11.md](MEMORY_11.md) | 2026-11-30 | The first 2026-11-30 block of the Claude lane (Opus 5.5): the survivor count for most lengths, finished and refereed |
| [MEMORY_10.md](MEMORY_10.md) | 2026-11-27 | The two 2026-11-27 blocks of the Claude lane (Fable 5.2): its first and second milestones |
| [MEMORY_9.md](MEMORY_9.md) | 2026-11-21 | The last 2026-11-21 blocks: concurrent Claude lane (first-passage count kernel theorem, power-saving descent, natural-density review) and the Codex milestone central record residue response |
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


2026-12-03 (UTC): NO PYTHON LEFT IN THE REPOSITORY (BATCH 11)

- Jean chose to replay the external predecessor-density proof here and
  installed Lean v4.30.0-rc2. The assembled project was made from the two
  public archives at `/private/tmp/collatz-density-audit/assembled`
  (system temp space: it may be cleared; it can be made again with the
  companion archive's `scripts/assemble.py` and `lake exe cache get`).
- The Python replay and the Rust replay (`verify-predecessor-density-source`)
  each compiled all 389 modules; all compiled objects and logs are
  byte-identical between them and identical to the earlier machine's.
  The three dependents (sparse-collatz-perturbation,
  dyadic-coalescence-defects, known-basin-nonfusion-trace) were compared
  in the repository and switched. Record:
  `results/python-removal/2026-12-03-batch-11.json`. Stale pins between
  records: 0.
- The written review `results/density-to-pointwise/written-review.json`
  still carries hand edits (digests, and two entries renamed from the
  Python scripts to the Rust programs because `verify-predecessor-flow`
  requires every listed file to exist): see
  `results/python-removal/2026-12-02-hand-updated-digests.json`.
- The block below ("4 PYTHON FILES LEFT") is the state before this.

2026-12-02 NIGHT (UTC): PYTHON REMOVAL, BATCH 10 (4 PYTHON FILES LEFT)

- Jean's decisions that evening: digests may be updated by hand where a
  record cannot be rewritten here; `verify_profinite_ergodicity.py` may
  be compared with exact parts identical and floats within a tolerance;
  the Z3 script may be ported; a clone of the neighbour repository may
  sit at `~/Personal/collatz-two-coordinate-obstruction` (cloned, a7275d5).
- Batch 10 (record: `results/python-removal/2026-12-02-batch-10.json`):
  all 47 waiting lanes switched in one pass over every record, rehearsed
  in a private copy first; each lane compared in the repository (Python,
  then Rust, all equal under the rule) with `results/<lane>/rust-parity.json`.
  Stale pins between records: 22 before, 0 after. Also removed:
  `verify_predecessor_density_archives.py` (Rust has its own zip reader,
  no crate) and `search_graph_ranks.py` (Rust calls the system libz3
  behind the Cargo feature `z3`; build with
  `RUSTFLAGS="-L native=/opt/homebrew/lib" cargo build --release --locked --features z3 --bin search-graph-ranks`;
  `Cargo.lock` unchanged). 49 files removed, working tree only.
- Edits made BY HAND, not verification results, are listed one by one in
  `results/python-removal/2026-12-02-hand-updated-digests.json`: the
  written review `results/density-to-pointwise/written-review.json` and
  the records of sparse-collatz-perturbation, dyadic-coalescence-defects
  and known-basin-nonfusion-trace (their programs cannot run here).
- `results/coalescence-envelope/rank-search.json` is the old Z3 5.1.0
  output and was left alone: Z3 5.4.1 gives the same statuses and problem
  hashes but other unsat cores.
- Later that night Jean accepted the committed Python record as the
  Python side for `verify_profinite_ergodicity.py` (exact parts equal,
  largest float difference 1.05e-13 relative): switched and removed
  (`results/profinite-ergodicity/rust-parity.json`); its record must be
  run with the arguments in `docs/PROFINITE-ERGODICITY.md` section 9.
- Left: four files that need the Lean 4.30.0-rc2 + Mathlib replay of the
  external proof: `verify_predecessor_density_source.py` (does the
  replay: 389 modules, about an hour on the earlier Mac),
  `verify_sparse_collatz_perturbation.py`, `verify_dyadic_coalescence_defects.py`,
  `verify_known_basin_nonfusion_trace.py`. Jean chose to replay here.
  Needs `elan toolchain install leanprover/lean4:v4.30.0-rc2` (Jean's),
  then: assembled tree (companion archive's scripts/assemble.py) at
  `/private/tmp/collatz-density-audit/assembled`, Mathlib cache, Python
  replay, Rust ports, comparison, switch.
- The scratch script for such a pass was `full_pass.py` (scratchpad of
  that session, not kept in the repository): it only counts a document
  pin as stale if it was current before the pass, so old snapshot pins of
  ATTEMPT.md and the like are left as history.

2026-12-02 EVENING (UTC): PYTHON REMOVAL, BATCH 9 (read this first; the
blocks below are older and their counts are superseded).
STATE: 54 Python files are left (115 that morning). 61 verifiers were
replaced by their Rust pairs in one pass and their Python files removed
from the working tree: `results/python-removal/2026-12-02-batch-9.json`
lists them with digests. Every lane switched has `results/<lane>/rust-parity.json`.
GIT: commit d718310 (pushed to main at Jean's request) holds the Rust
pairs and their comparison records. Jean's own commit 9daecaa ("pushing
up latest work") was made while the pass was under way and holds most of
its rewritten records and documents; the Python files are still in both
commits. The rest of the pass (last records, removals, batch record)
came after it; check `git status` and `git log`.
WHAT WAS DONE THAT DAY
- Rust pairs for all 41 verifiers that had none and can run on this
  machine, each compared by a script of mine in a private copy (also with
  options where the program has any) and run once with overflow checks.
  26 of them stop on the repository's records; they were compared on a
  copy made consistent for the comparison only (records of the programs
  that cannot run here had their stale digests updated by hand there;
  that copy is an input for comparing two programs, not a result).
- The pass: 60 lanes chosen so that no file changes that is pinned with a
  current digest by a record that cannot be written again here or by a
  hand-written review file. In dependency order 69 records were written
  again by their programs (60 by the Rust pair, 9 by programs that were
  not switched). Per lane: Python first, lane put back, then Rust,
  compared under the rule of CLAUDE.md. Stale pins between records fell
  from 34 to 22; no record gained a stale pin. Rehearsed in a private
  copy first. `verify_record_residue_second_order.py` was added after the
  pass (its lane got its first record).
- Two lanes (minimum_five_inverse_cone, minimum_five_even_exit) could
  not be compared inside the repository: the Python takes helper entries
  from the previous lane's record by the ending `.py`, and that record
  is written by Rust now. Their evidence is the comparison in the
  private copy; their rust-parity.json says so. The even-exit Rust
  program was changed to read helper entries from a record written by
  either program, and compared again.
- Rust programs that wrote `python3 verify_x.py ...` under `commands`
  write `cargo run --release --locked --bin verify-x -- ...` now; the
  comparison counts that line as `own_command_line`. CLAUDE.md does not
  name this kind of exclusion: Jean should know.
WHAT IS LEFT (54 files)
- 45 in `results/python-removal/rust-pairs-waiting.json` plus
  `verify_uniform_inverse_branching.py`: Rust pair exists and matches,
  but switching would change a file that a record pins which cannot be
  written again here. 26 of these lanes stop today anyway, behind the
  records of the programs below.
- LATER THE SAME EVENING: the neighbouring repository is public
  (github.com/x1xhlol/collatz-two-coordinate-obstruction) and a clone at
  the pinned revision a7275d5 works. With a clone next to a private copy,
  `verify_two_coordinate_review.py` and `verify_integer_return_cesaro.py`
  ran, were ported (`src/bin/verify-two-coordinate-review.rs`,
  `src/bin/verify-integer-return-cesaro.rs`) and compared; pair records
  under `results/python-removal/pairs/`. Both Python files stay (their
  records write the clone's absolute path and are pinned by records that
  cannot be written again here). So 47 pairs wait, plus
  `verify_uniform_inverse_branching.py`.
- 7 without a Rust file:
  `verify_profinite_ergodicity.py`: numpy (sums, log, FFT in floating
  point). Bit-for-bit identity with numpy from Rust is not realistic;
  CLAUDE.md says to stop and ask in that case. Jean's choice: a
  tolerance, equal values of the exact parts only, or retire the lane.
  `search_graph_ranks.py`: z3 IS installed here (python3 has z3 5.4.1,
  /opt/homebrew/bin/z3). A Rust port needs the z3 library crate (new
  crates, a native library at build time, Cargo.lock changes) and the
  script is pinned by results/coalescence-envelope/verification.json:
  Jean's decision.
  `verify_sparse_collatz_perturbation.py`, `verify_dyadic_coalescence_defects.py`,
  `verify_known_basin_nonfusion_trace.py`, `verify_predecessor_density_archives.py`,
  `verify_predecessor_density_source.py`: need files of the earlier
  machine (/private/tmp/collatz-density-audit/assembled, built from
  /private/tmp/collatz-positive-density-baseline.zip and
  /private/tmp/collatz-predecessor-density-source.zip; digests in
  results/predecessor-density-review/archive-authentication.json). Not
  on this Mac (searched).
- THE TWO ARCHIVES ARE PUBLIC: the links on
  https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/
  (positive-density-log-time-collatz-v2.1-source.zip and
  positive-lower-density-collatz-predecessors-v1.1-source.zip) give files
  with exactly the pinned SHA-256 and sizes. The companion archive has
  scripts/assemble.py, which makes the assembled tree. But the three
  verifiers behind them also check the digests of the 389 compiled
  .olean files of the earlier machine's replay (paths under /private/tmp
  in results/predecessor-density-review/verification.json). Getting
  those means running that replay here: Lean v4.30.0-rc2 with Mathlib
  (a toolchain install, a long build), and the record would have to be
  written again since compiled files need not be identical across
  machines. Not done: Jean's decision.
- A run of all programs in dependency order with the neighbour present
  (private copy, that evening): 103 pass, 44 stop. The stops trace back
  to four things only: numpy (profinite_ergodicity); the compiled files
  above (sparse_collatz_perturbation and, behind it, dyadic and
  known_basin); the hand-written results/density-to-pointwise/written-review.json,
  which pins the natural-density record and so stops clocked_minimum
  and weighted_dissipation once that record is written again; and stale
  pins from commits before 2026-12-01 in the chain behind dyadic.
- To finish: the two zip archives from the earlier machine; Jean's
  decisions on numpy and z3; and either a clone of the neighbouring
  repository next to this one or agreement to digests updated by hand.
  Then the remaining records can be written again and the pairs that
  wait switched in one more pass.
A MISTAKE TO AVOID: never copy `target/` into a private copy of the
repository. The binaries carry the path they were built in and write
into the repository. It happened once that day in a rehearsal (17 files
of 16 lanes overwritten); they were put back from HEAD and nothing else
changed.
No Collatz proof in any of this.

2026-12-01 NIGHT TO 2026-12-02 MORNING (UTC): PYTHON REMOVAL, WHERE IT
STANDS AND WHAT BLOCKS IT (read this first; the block below is older).
GIT: df37e42 is a commit that JEAN made and pushed ("deleted some older
python files, as we have replaced them with the Rust equivalents"; it
holds batches 5 and 6). On 2026-12-02 about 07:40 UTC Jean said: "you
can go ahead and commit the work you've done up till now , and push it
up to main branch". On top of df37e42, committed and pushed to main at
that point: a9df3f0 (the Python-compatible helpers and the two tools),
e833fb8 (batches 7 and 8: five Python files removed), 4d38252 (62 Rust
pairs with their shared modules and comparison records), and one commit
with these notes. That consent covers the work up to then; whatever
this file describes after that point is uncommitted until Jean says so.

AFTER THE PUSH (2026-12-02, about 07:50 to 08:45 UTC; a usage limit ended
the session, so this is where to pick up). UNCOMMITTED:
- Four more pairs, each compared by me on rewritten records (default
  run and --lean ... --threads 4): verify_minimum_seventeen_separation
  (module src/minimum_seventeen_separation.rs),
  verify_record_stationarity (src/record_stationarity.rs: compositions,
  first_drop), verify_record_height_transport
  (src/record_height_transport.rs: actual_records),
  verify_record_fair_transfer (src/record_fair_transfer.rs: COMMIT,
  GEOM, r, comb, tail_moment). The three record_* ones were also run
  with overflow checks; seventeen_separation was NOT yet. Their pair
  records are in results/python-removal/pairs/. The scratch bookkeeping
  (book.py) was NOT run for them: rust-pairs-waiting.json, the overflow
  record and the counts in not-removed.json still say 64 pairs, and
  these pair records still hold a home path under "arguments" (book.py
  replaces it). Do that first; do not commit them as they are.
- src/bin/verify-minimum-seventeen-fourth.rs with
  src/minimum_seventeen_fourth.rs is in the working tree as an agent
  delivered it. MY comparison of it was still running when the session
  ended, and so were --cache comparisons of seventeen_transition and
  seventeen_separation. If results/python-removal/pairs/
  verify-minimum-seventeen-fourth.json exists with status "passed", it
  held; if the two files are gone, it failed and the script removed
  them. Read the records, do not assume.
- Three ports were with agents that I stopped at the limit:
  record_scale_mixing (exports shape_recurrence),
  record_residue_response (no module), minimum_seventeen_phase (exports
  coordinates, four_windows, secondary_window). Nothing of theirs is in
  the repository; start them again. After them:
  record_tilt_singularity, then minimum_five_transition,
  five_predecessor, five_inverse_cone, five_odd_exit, five_even_exit.
- --cache had been compared only for minimum_phase_cover; compare it
  for every later verifier of that family (a filled cache directory is
  the Lean objects of the prior record's sources; make it again if the
  scratch folder is gone).
verify_natural_density.py, MEASURED on this Mac (Homebrew Python 3.15.2,
clang, arm64) for a bit-for-bit port; nothing is written yet:
complex*complex is the plain unfused formula; complex*float and
complex/float work on each part; sum() of floats and of complex is
compensated (start 0 + first item); abs(complex) is the C library's
hypot, NOT math.hypot (12% of random cases differ); cmath.exp(iy)
differs from (math.cos, math.sin) in 0.24% of random cases, so it is
probably the paired C routine (__sincos_stret) and must be called as
such; math.lgamma is CPython's Lanczos routine WITH fused multiply-adds,
in the Horner loop for x < 5 and in the final
"r += (x - 0.5) * (log(x + g - 0.5) - 1)": that variant matched all
139,997 test inputs and each of the three other variants failed. So a
port that matches on this machine looks possible, but it leans on how
this one Python was compiled; whether to do that, accept a tolerance or
retire the verifier is still Jean's choice.

STATE (2026-12-02, about 07:45 UTC): 115 Python files left. 51 have no
Rust file; 64 have a Rust pair that waits (PAIRS WAITING below; the
first of them was verify_uniform_inverse_branching.py: 61 records
downstream). Seven of the 64 were compared on rewritten records. One of
them, verify_record_residue_second_order.py (a port of an earlier
session), differs in ONE more line: under "commands" the Python writes
"python3 verify_record_residue_second_order.py" and the Rust "cargo run
--release --locked --bin verify-record-residue-second-order". That is
not a difference the rule lists; its pair record flags it and it needs
Jean's word. (The other record_* pairs write the Python text.)
OF THE 51 WITHOUT A RUST FILE: 14 pass on rewritten records and are
being ported in two chains, each link needing the shared module of the
one before: record_stationarity (exports compositions, first_drop),
then record_height_transport (actual_records) and record_fair_transfer
(COMMIT, tail_moment), then record_scale_mixing (shape_recurrence) and
record_residue_response, then record_tilt_singularity; and
minimum_seventeen_separation (affine_seed, separated_windows,
paired_stream, weight; with an agent), minimum_seventeen_fourth
(SECOND_BRIDGE, endpoint, FOURTH_BRIDGE, full_meeting, weight),
minimum_seventeen_phase (coordinates, four_windows, secondary_window),
minimum_five_transition (N_BRIDGE, S_BRIDGE, FIVE_CYCLE),
minimum_five_predecessor (weight, coordinates),
minimum_five_inverse_cone (forward_check), minimum_five_odd_exit
(replay_word), minimum_five_even_exit. One is natural_density (not
started, see below). 32 stop either way and 4 have no record: nothing
can be compared for those on this Mac.
Removed in eight batches (results/python-removal/): on 2026-12-01
16 + 2 + 2, then the four original ports and bench/compare.py on Jean's
"same values is enough" (value comparison:
results/rust-port-validation/value-parity-2026-12-01.json; the test in
src/bin/analyze.rs reads tests/fixtures/analyze-python-reference/), then
verify_first_slope_budget.py, verify_parity_survival.py and
verify_mask_rank_arithmetic.py; on 2026-12-02 (batch 7, commit e833fb8)
verify_first_passage_count.py,
verify_gradient_orlicz_obstruction.py and verify_killed_operator_bounds.py;
then (batch 8, commit e833fb8) verify_basin_residue_shadow.py and
verify_residue_shadow_cost.py together: the second imported power_lift
and trace from the first; these are now in src/basin_residue_shadow.rs,
which both binaries include with #[path]. The cost record lists the
module in the place of the imported script; the basin record lists only
the binary (at first it also listed the module as one added line; taken
out the same day, see SHARED MODULES). I wrote these two ports in the
main session.
With batch 8 every verifier that runs today and that nothing depends on
has a Rust pair; what is left needs Jean's decisions (points 1 to 3).
PAIRS WAITING (results/python-removal/rust-pairs-waiting.json): for
verifiers that run today but whose record others depend on, the Rust
pair is written and compared in a private copy, the .rs is added, and
NOTHING else is touched (Python kept, record and documents as they are;
comparison records under results/python-removal/pairs/). So far:
verify_exit_certificate_budget, verify_density_branch_leakage,
verify_uniform_predecessor_approximation, verify_minimum_critical_clock_lift,
verify_coalescence_tail, verify_survivor_exit_mass,
verify_equal_weight_fibres, verify_prefix_coalescence,
verify_coalescence_grades, verify_fibre_prefix_bound,
verify_minimum_root_predecessors, verify_minimum_clock_barrier,
verify_finite_path_packing, verify_minimum_first_target,
verify_minimum_return_ladder, verify_minimum_population_majorant,
verify_minimum_root_spine, verify_clocked_progression_mixing,
verify_minimum_mixed_ancestry, verify_cutoff_descent,
verify_marked_preimage_audit, verify_minimum_inverse_escape,
verify_minimum_negative_cycle (also compared with --lean),
verify_clocked_minimum (also compared with --reuse-build-dir, on a
prepared directory), verify_density_time_truncation (the same),
verify_reversal_persistence and verify_annulus_height_coupling (both
write floats: see FLOATS below), then seven with shared modules (see
SHARED MODULES): verify_weighted_survivors, verify_weighted_basin_barrier,
verify_syracuse_collision, verify_syracuse_energy,
verify_syracuse_diagonal, verify_horizon_transfer,
verify_minimum_inverse_locality (the syracuse ones and inverse_locality
also compared with --lean and --threads), then eleven more, each also
compared with its options: verify_minimum_ladder_exit,
verify_minimum_ladder_block_exit (shared module), verify_minimum_ladder_window,
verify_minimum_ladder_cover, verify_minimum_ladder_complement,
verify_minimum_double_ladder, verify_central_moment_barrier,
verify_central_bridge_density (it writes the line "python3
verify_central_bridge_density.py ..." under "commands"; the Rust pair
writes the same text so that the outputs are identical; change it at the
switch), verify_coefficient_stopping (--cache compared on a fresh
directory per program and on the reuse path), verify_record_minimum_transfer
(random numbers through python_random), verify_weighted_dissipation
(shared module; its branch for the optional file
/tmp/collatz-tao-basin-densities.tex was not exercised: the file is not
on this machine), then five more: verify_prearrival_deficit_transfer,
verify_deficit_limit_law, verify_return_slope_occupation,
verify_density_countermodel (also with --reuse-build-dir),
verify_integer_horizon_transition (also with --max-height 16; it uses
erf), then verify_deficit_tail_profile, verify_deficit_clock_moment,
verify_conditional_fourier (three invocations),
verify_all_return_lower_energy, verify_lower_return_clock_moments,
verify_power_saving_descent (floats from log2, ln and pow; three
invocations), and, COMPARED ON REWRITTEN RECORDS (see THE RUN IN
DEPENDENCY ORDER; their pair records say so),
verify_uniform_minimum_bootstrap, verify_record_correction_tail,
verify_record_residue_second_order, verify_record_waiting_law,
verify_record_renewal, verify_minimum_phase_cover (also with a filled
--cache) and verify_minimum_seventeen_transition; and from batch 4
verify_uniform_inverse_branching.
64 pairs wait; 51 Python files have no Rust file. The record_* family
writes "python3 verify_record_x.py ..." under "commands"; the Rust pairs
write the same text (as verify-central-bridge-density does).
RUST PAIRS THAT STILL NAME A PYTHON FILE in what they write, so that the
output is identical today; each must change when that Python file goes:
verify-prearrival-deficit-transfer hashes verify_gradient_clock_obstruction.py,
verify_known_basin_nonfusion_trace.py, verify_dyadic_coalescence_defects.py
and verify_annulus_time_budgets.py (the import chain of a script it
imported from); verify-syracuse-collision and
verify-integer-horizon-transition hash verify_profinite_ergodicity.py;
verify-return-slope-occupation hashes verify_return_affine_budget.py;
verify-central-bridge-density writes "python3
verify_central_bridge_density.py ..." under "commands".
STILL TO PAIR (recounted 2026-12-02 from the as-is run of every
verifier; an earlier count of "ten left" was wrong, it came from a
listing that dropped scripts silently): 1 Python verifier passes today
as it stands and has no Rust file: natural_density. It is NOT started:
it is floating
point throughout (complex exponentials, Python's own lgamma, Python's
compensated sum() of floats and of complex numbers, hypot, random); a
bit-for-bit port would mean rewriting those CPython routines, and the
script itself says its roundoff is not certified. That is a question
for Jean (port it bit for bit, accept agreement to a tolerance, or
retire it); 56 records are downstream of its record.
THE RUN IN DEPENDENCY ORDER (results/python-removal/2026-12-02-order-run.json;
cargo run --release --locked --bin reverify-records -- --copy DIR
--mode order-repin): 20 Python verifiers that stop today PASS once the
records above them are rewritten (the minimum_five_* and
minimum_seventeen_* families and minimum_phase_cover, 70 to 240 seconds
each; nine record_* verifiers; uniform_minimum_bootstrap): a Rust pair
for them can be compared in such a rewritten copy (scratch scripts:
PAIR_BASE=<that copy>). 32 stop either way, and 8 that pass today stop
after the rewrite (seven Python ones and the Rust
verify-gradient-orlicz-obstruction): a record that could not be
rewritten still pins the old digest of one that was. All of it goes
back to the four programs that cannot run on this Mac
(verify_dyadic_coalescence_defects and verify_sparse_collatz_perturbation
need /private/tmp/collatz-density-audit/assembled, verify_two_coordinate_review
needs the sibling folder, verify_profinite_ergodicity needs numpy). So
a rewrite of ALL records cannot succeed until Jean restores those inputs
or retires those verifiers. 52 more stop today (stale
pins of other records, files of the old machine, numpy): for those the
two programs can only be compared after the records are written again,
or in a private copy where that was done. Four have no record
(search_graph_ranks, verify_predecessor_density_archives,
verify_predecessor_density_source, verify_predecessor_flow).
IMPORTS: 45 of the Python files import functions or constants from
another verifier (a first count of "two" was a bug in my scratch
script). Of the 12 above, two neither import nor are imported:
natural_density, power_saving_descent. The deficit family
(deficit_limit_law, deficit_clock_moment, deficit_tail_profile) imports
from prearrival_deficit_transfer; conditional_fourier from
integer_horizon_transition; the return family (return_slope_occupation,
all_return_lower_energy, lower_return_clock_moments) imports constants
or functions from verifiers that stop today (return_slope_tilt,
lower_return_energy, return_affine_budget): port the imported names
into a shared module with the importer (a list of sources is found by
python3 -B -c "import verify_x as m; print(m.SOURCES)").
src/lib.rs, src/verify_helpers.rs, Cargo.toml and Cargo.lock are pinned
by no record.
SHARED MODULES (rule in CLAUDE.md: imported Python helpers go into a
shared Rust module under src/): the names that other scripts imported
from verify_x.py are in src/x.rs, included by each binary with
#[path = "../x.rs"] mod x; (not in src/lib.rs). So far:
src/basin_residue_shadow.rs, src/weighted_survivors.rs,
src/syracuse_collision.rs (with the exact rational type Frac),
src/minimum_inverse_locality.rs (digest, save, step, ordinary, paired,
inverse_tree), src/minimum_ladder_block_exit.rs (Counts, inverse,
shortcut, factor, lift, seed), src/weighted_dissipation.rs (ordinary,
path_to_one), src/prearrival_deficit_transfer.rs (Deficits, ratio,
enclose, step, prearrival), src/signed_arrival_windows.rs (SOURCES),
src/deficit_limit_law.rs (independent_path), src/return_slope_occupation.rs
(log_precision, ln2_lo, ln2_hi, log2_bounds, step, v2),
src/return_slope_tilt.rs (SOURCES, solve_walk), src/density_countermodel.rs
(step, spine, spine_index), src/integer_horizon_transition.rs (sha,
shortcut, parity_code, uniform_distance, authenticate),
src/return_affine_budget.rs (precision, integer_root, power_bounds),
src/lower_return_energy.rs (SOURCES, power; uses the previous one),
src/all_return_lower_energy.rs (SOURCES). Where a script
imported from a verifier that cannot run today, the imported names
were ported with the importer (a list of sources is found by python3
-B -c "import verify_x as m; print(m.SOURCES)"). A shared module may
use another through crate::other; the binary then includes both. In the record of the Rust run the script's own entry under
sha256 becomes the binary's entry, and NOTHING is added: the record
corresponds to the Python one line for line. Where an importer's record
listed the imported script, the Rust record lists the shared module in
the same position. (Until 08:00 UTC on 2026-12-02 the binaries that own
a shared module also listed it, as one added line. A port then showed
that some verifiers print or record the NUMBER of manifest entries, of
their own record and of the records they build on, so an added line
changes values. I took the line out of all thirteen binaries and redid
their comparisons; the scratch comparison no longer accepts an added
line.)
A shared module must not change once a pair record
pins it: if it has to, re-run the comparison of every pair that uses it
(I added numerator() and denominator() to Frac that way).
HELPERS IN THE LIBRARY CRATE (mine, with tests against values recorded
from Python 3.15.2; no record pins them): collatz_search::python_float
(quotient = int / int and float(Fraction), round, repr, PyFloat for
JSON), python_decimal (quotient_text = str(Decimal(n)/Decimal(d)) at a
given precision), python_random (PyRandom: random.Random(int seed),
getrandbits, random, randbelow, randrange), python_fraction (Fraction:
exact, reduced, str as Python's, floor, ceil, pow, to_f64, all four
operations; its gcd is Lehmer's, because with plain Euclid one port
took two minutes where Python took seven seconds), python_dict (Counter
and OrderedMap, written to JSON in order of first use), and
python_float::erf (the C library's erf, which math.erf calls; a test
records that erf, ln, log2, powf and exp give Python's bits on this
machine). Tell port agents to use them and not to write their own.
A second agent stalled after its first matching run (density_countermodel)
and a third before any run (deficit_clock_moment); I stopped them, took
their files and compared them myself: both matched as written.
MY OWN MISTAKE (2026-12-02): the scratch comparison script removes the
Rust file it added when a comparison fails. Run on a pair whose Rust
file was ALREADY TRACKED (verify-record-residue-second-order.rs), it
deleted that file. I restored it at once from a copy made before the
run; git shows it identical to the commit. The script now puts back a
file that existed before instead of removing it. A connection outage
that morning also killed one agent mid-run (minimum_seventeen_transition);
I took its files over.
COMPARISONS AT THE SAME TIME: the scratch comparison scripts take
PAIR_COPY=<dir> so that several can run at once, each in its own copy.
The first time I did that, the with-options comparisons reported
"different new files": one comparison had added a pair record to the
repository between the two runs of another. The check now measures a
run's new files against the repository as it is at that moment; the
three affected comparisons were redone one at a time and pass.
EXIT STATUS: where a Python verifier stops with status 1 (an assertion),
most Rust pairs stop with 101 (a panic); both are failures. Standard
output and the files written up to that point agree as far as compared
(only successful runs were compared).
WHAT WENT WRONG WITH AGENTS on 2026-12-02, each caught by my own
comparison and not by the agent's report: a test that needed an
environment variable and failed under plain cargo test (reported as
"inert"); digests in a report copied from one run to another; one agent
stalled after its first matching run and left two JSON keys with the
wrong letter case (materialized_K_interval, first_nonanchor_R_at_r_1).
With --lean "$(which lean)" both programs fail in the syracuse family
(the elan proxy needs HOME, and the audit step clears the environment):
compare options with ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.
A scratch helper compares a pair once more WITH ARGUMENTS and appends
the outcome to the pair's record ("further_invocations").
FLOATS: where a script writes floats, the brief must say: float(Fraction)
is the correctly rounded quotient (do it over big integers); math.log is
the C library's log, which f64::ln also calls on this machine (a
property of the machine: say so); same order of operations, no mul_add;
Python's repr differs from Rust's shortest formatting in the exponent
layout AND on ties between two equally short digit strings (Python
rounds to even, Rust up); the agent must test its formatter against
Python on thousands of cases. Both float ports of 2026-12-02 met the tie
case and fixed it.
OVERFLOW: Rust release builds wrap silently where Python integers do
not. All seventy-five Rust programs of 2026-12-01/02 were rebuilt with
RUSTFLAGS="-C overflow-checks=on" and run once: no overflow
(results/python-removal/2026-12-02-overflow-check.json). Casts with `as`
are not caught by that; tell port agents to use try_from and checked_*
or BigUint. One port agent hung after writing a correct file; if an
agent runs far past five minutes, look in its work folder and take over.
Candidates for more: the stand-alone scripts of the class "runs today
and after everything upstream is written again" in the experiments
record (about 30 left; the scratch helper pair_only.py did the
comparison and may be gone: it is the integration procedure without the
switch).

HOW THE PORTS WERE MADE (it works; twelve files so far): one Sonnet
agent per verifier, in its own copy of the repo (rsync without target/
and .git/), told to make stdout and every written file byte-identical
apart from the time, elapsed seconds, the temporary path and the entry
for the program's own source, and to deliver only the .rs file; about
70k to 95k tokens and 2 to 4 minutes each (the larger scripts cost
more), identical on first delivery every time. Then, in the repo: build, run Python and Rust one after the other,
compare, write results/<lane>/rust-parity.json, switch the documents,
re-run the Rust program if its record pins a switched document, record
the batch, rm the .py. Before switching a document, check that no other
record pins it (point 4).

WHAT BLOCKS THE REST (found by experiment, not yet decided by Jean):
1. RECORDS PIN RECORDS, and a regenerated record has a new digest (time,
   temporary path). `cargo run --release --locked --bin
   record-dependencies` shows the web: 158 records, 112 name another, 26
   have a stale pin of another already, no cycles; it also lists pins of
   records in other JSON files: only
   results/density-to-pointwise/written-review.json (three pins, written
   by hand, current today). Only verifiers whose record nothing depends
   on can be switched alone. After batch 6 the stand-alone ones that
   still run are the three stopped above; three more fail today (next
   point).
2. THREE EXPERIMENTS in private copies on this Mac (scratch drivers, not
   in the repo; results in results/python-removal/
   2026-12-02-state-of-the-verifiers.json, which lists every file):
   - Each of the 120 Python files as the repo stands: 64 run, 56 stop
     (50 on a stale pin in a record they check, 3 on files of the old
     machine, 2 need input files as arguments, 1 needs numpy).
   - Every record's program in dependency order: 100 of 146 pass, and the
     stale pins between records go from 34 to 37.
   - The same with hand-written pins updated as a person would
     (written-review.json and the like): 106 of 146 pass. FOUR stop for a
     reason of their own and 36 stop behind them:
     verify_profinite_ergodicity.py (numpy),
     verify_two_coordinate_review.py (sibling folder
     ../collatz-two-coordinate-obstruction),
     verify_dyadic_coalescence_defects.py and
     verify_sparse_collatz_perturbation.py (they check the external Lean
     project of 389 modules under /private/tmp/collatz-density-audit/
     assembled, which was on the old machine and is not in the repo; see
     docs/PREDECESSOR-DENSITY-REVIEW.md).
   - Of the 115 Python verifiers that are the program of a record: 54 run
     today and after everything upstream is written again; 21 are stopped
     today only by stale pins and run after that; 8 run today but stop
     once upstream is written again (a record they check cannot be
     written again); 32 stop either way.
   So writing everything again in order does NOT make the records
   consistent on this machine unless the old machine's inputs come back.
   TOOL: `cargo run --release --locked --bin reverify-records -- --copy
   DIR --mode as-is|order|order-repin` (src/bin/reverify-records.rs, Rust
   only) does the three experiments in a private copy DIR. Its as-is mode
   was run once after batch 7: 146 programs, 94 pass (60 of 112 Python,
   all 34 Rust); it agrees with the scratch run. The two order modes of
   the tool have not been run.
3. So the remaining removal needs a decision of Jean's about the records
   themselves: either the whole web is regenerated once in order (records
   then carry today's date and this machine; hand-written pins are
   updated by hand; the three verifiers of (a) to (c) need numpy or their
   missing inputs, or are retired with their records kept as history),
   or another scheme. Until then: port only verifiers that nothing
   depends on, and do not regenerate records that others pin.

4. A MISTAKE OF MINE, REPAIRED (results/python-removal/
   2026-12-02-pin-repair.json). For batch 3 I changed
   docs/EXPLICIT-LOG-GAP.md. The coefficient-stopping record pinned that
   document, so verify_central_moment_barrier.py, which checks that
   record's pins, stopped. Repaired on 2026-12-02 by running, in the
   repo and in order, verify_coefficient_stopping.py,
   verify_central_moment_barrier.py and verify_central_bridge_density.py
   (three records written again; the stale pins between records are the
   same 34 in 26 records as before). RULE FROM NOW ON: before editing
   any document or source, run `cargo run --release --locked --bin
   record-dependencies -- --pinned-by PATH`; every record that pins it
   with a current digest has to be written again, in order, after the
   edit. (README.md, ATTEMPT.md and MEMORY.md are pinned by many records,
   none current, so editing them breaks nothing more.)

The positive-integer Collatz conjecture remains unresolved; none of this
bears on it.


2026-12-01, LATE EVENING (UTC): THE LEAN COMPARISON, A NEW LEAN THEOREM,
MORE PYTHON REMOVED (read this first; the block "EVENING: STATE AFTER
THREE THINGS" below is older and still describes items A to C).
The work of this block, and the seven files of the second review (block
below, B5), were committed and pushed to origin/main late on 2026-12-01
(UTC) at Jean's request ("you can go ahead and commit and push the
work"), in three commits on top of 439c122 whose subjects begin
"Survivor lane: Lean files compared with challenge files", "Remove four
more Python verifiers" and "Handoff notes"; see `git log`. Anything
changed after those commits is uncommitted until Jean says so.

D. THE COMPARISON WITH A CHALLENGE FILE (new check of the two Lean files).
- Files: lean/challenge/SurvivorBallotBounds.lean and
  lean/challenge/SurvivorLocalLaw.lean (definitions copied word for word,
  root statements with `:= sorry`); tools/lean-compare/Compare.lean (the
  program; its header says what it does); `compare`, `compare_files`,
  COMPARE_SHA256 in src/lean_kernel.rs; src/bin/verify-lean-comparison.rs
  with results/lean-comparison/. Both lane verifiers call `compare` and
  pin the challenge (CHALLENGE_SHA256 in each) and the program.
- WHEN A LEAN FILE CHANGES: add or change the statement in the challenge
  by hand (the statement up to its `:=`, then `:= sorry`; definitions
  word for word), re-pin CHALLENGE_SHA256 in the lane verifier, run
  `--lean-constants` for the roots, and if Compare.lean changes re-pin
  COMPARE_SHA256. verify-lean-comparison checks the text of the
  challenge against the Lean file. There is no generator in the repo
  (the one used was a scratch script).
- A referee (Opus, asked to break it) DID break the first version: a file
  importing only Init, with one `#eval`, compiled itself again, replaced
  the proof of `bad : False` by a forged term (a free variable whose
  stored data bit denies it) and wrote that compiled file in place of
  its own; the kernel in the comparison accepted it; PASS also against
  roots `1 = 2`, `2 = 3`, no axiom reported. The sandbox does nothing
  against it (the writable folder is where the forged file goes).
- Answer: Compare.lean now builds every name, level and term again from
  its parts before the kernel sees it; a free variable or metavariable is
  a failure; names are printed without control characters. The referee's
  two files are tests/lean-hostile/forged-compiled-file.lean (RUNS
  PROGRAMS WHEN COMPILED, inside the sandbox) and newline-in-name.lean:
  21 hostile files now, all fail the comparison. The program's self-test
  builds the forged term and requires: accepted as it is, rejected after
  rebuilding.
- STILL TRUE AND STATED IN THE NOTES: the comparison is NOT a defence
  against a file that runs code while it is compiled (such a file chooses
  the compiled file that is judged; a file malformed at the memory level
  could still mislead the program). The changed version has NOT been
  refereed. The scan of the text (first check) rejects `#` commands in
  the recorded file; the two checks lean on each other.
- Run times now: verify-survivor-ballot-bounds 2 minutes,
  verify-lean-comparison about 3 minutes, every-length verifier 22 s.

E. NEW LEAN THEOREMS in lean/SurvivorBallotBounds.lean (57 roots, digest
953ef6e5...): `NC_begin_zero` and `zero_probability_uniform`: under the
two hypotheses of zero_law_uniform (for S = s + 1) some completion from
(s, k) begins with a zero, and those that do number at least 49/505 of
all. This is the form in which Lemma 2 of the uniform note is used; the
note and the ballot note say so. NOT read by a referee.

F. PYTHON REMOVAL. Jean, 2026-12-01: "the eventual goal is to get rid of
the Python files and pythond verifier entirely , so that we just have
Rust and Lean and markdown files in this repo". State: 128 Python files
left (122 without a Rust file, 6 with one but blocked).
- Batch 3 (results/python-removal/2026-12-01-batch-3.json): new Rust
  pair src/bin/verify-explicit-log-gap.rs (identical output with and
  without --cover, apart from `seconds`); verify_explicit_log_gap.py and
  verify_mask_resonance.py removed; the four records that named them
  (explicit-log-gap, mask-resonance, narrow-cycle-masks, mask-span) name
  the Rust sources and are consistent with one another.
- Batch 4 (…-batch-4.json): three small verifiers were ported by three
  Sonnet agents, each in a private copy, about 70k tokens and 2 to 4
  minutes each, all three identical on the first delivery. Removed:
  verify_adaptive_inverse_barrier.py, verify_half_slope_descent.py.
  KEPT: verify_uniform_inverse_branching.py (Rust pair and parity record
  exist) because of the next point.
- RECORDS DEPEND ON RECORDS. 112 of the 158 results/*/verification.json
  name another one, and the verifiers check the pins of the records they
  build on. Regenerating one record makes every record downstream stale
  (61 downstream of uniform-inverse-branching; up to 96). 26 records
  already had a stale pin of another record (34 pins), all from commits
  of 2026-11-29 or earlier. TOOL: `cargo run --release --locked --bin
  record-dependencies` (src/bin/record-dependencies.rs, Rust only)
  prints, for every record, its program, the records it names, the
  number of records downstream, its stale pins by kind, and an order in
  which every record comes after the records it depends on; `--stale`
  makes the exit status 1 if a record pins another with a stale digest.
  CONSEQUENCE: port first, then ONE re-verification of all records in
  dependency order; a verifier with dependents cannot be switched alone.
- Scratch helpers (outside the repo, may be gone): pyremoval/switch3.py,
  pyremoval/integrate_port.py; the port brief is in the session
  transcript. The acceptance test is: stdout and every written file
  byte-identical except the time, the temporary path and the entry for
  the program's own source.
- JEAN'S ANSWERS, late 2026-12-01 (UTC): "you can go ahead and commit
  and push the work" (done, see the top of this block); "same values is
  enough" (for the four original ports analyze.py, verify_universal.py,
  verify_frontier.py, search_counterexample.py: they may be removed on
  equality of the result values, without byte-identical output); "Only
  the Python files are meant to go" (.cu, .sh and logs stay).
- BATCH 5, AFTER THE PUSH, UNCOMMITTED (…-batch-5.json): the four
  original ports and bench/compare.py are removed (123 Python files
  left: 121 without a Rust file, and verify_uniform_inverse_branching.py
  and verify_record_residue_second_order.py with one). Value comparison
  made fresh in a private copy and recorded in
  results/rust-port-validation/value-parity-2026-12-01.json. The test in
  src/bin/analyze.rs that ran analyze.py now reads reference outputs of
  that program in tests/fixtures/analyze-python-reference/. README,
  RUST-PORT.md, REPORT.md and COLLATZ-EXPANSION.md give the Rust
  commands. CLAUDE.md and AGENTS.md still list the four pairs as examples
  of the rule; they are Jean's files and were left alone.
- numpy is not installed on this Mac, so verify_profinite_ergodicity.py
  cannot run here (ask Jean before installing anything).
- STILL OPEN, FOR JEAN: whether to fan out the remaining ports to
  parallel agents (cost, rough: 70k to 150k tokens per file) or continue
  a few per session (the default until Jean says); the stale-pin lane
  record-residue-response (block below, item C).

The positive-integer Collatz conjecture remains unresolved. Nothing in
this block is a step towards it; D is about how the Lean files are
checked, E completes a formal statement, F is housekeeping.


2026-12-01, EVENING: STATE AFTER THREE THINGS (read this first; the
block "LATE: STATE AT A USAGE-LIMIT STOP" below is older, and its
paragraph "ONLINE RESEARCH" is superseded by item A here).
origin/main = 439c122: three commits made and pushed at Jean's request
on 2026-12-01 ("commit this milestone and work that has been done",
then "you can push the commites up to main branch"): 639a900
(milestone B), 249781e (research A), 439c122 (Python removal C).
Anything changed after those commits, this paragraph included, is
uncommitted until Jean says so; that is the answer to the second review
(item B5): seven files.

A. RESEARCH (Jean's request). Five notes in research_notes/Collatz
conjecture routes survey/ and the report reports/Collatz conjecture
routes survey.md. Outcome: no route to the conjecture exists in the
literature (December 2026). Tao's black triangles ARE this lane's digit
runs, phase for phase, but the survivor walk moves parallel to the
triangle edges (critical slope log2 3), so the hypothesis "walk slope
above triangle slope" of Tao's renewal argument (Goncalves-Greenfeld-
Madrid, Theorem 1.4) fails with equality: the idea in the block below
does NOT transfer. Every estimate of the lane is the same for 3x - 1,
which has the survivors 1, 5 and 17 at every depth, so no bound on the
moduli of the coefficients can show that 3x + 1 has no survivor. The
counting results (upper ballot bound for every class, survivor count
within a factor 30, asymptotics beyond the binary horizon) were not
found in the literature; nearest is Winkler, arXiv:2609.22303. The
OpenAI repository github.com/openai/math (Jean's pointer) has no Collatz
result; its Lean results are checked with the comparator tool (challenge
file + comparison of kernel terms + axioms + kernel replay), merged into
Lean as `lake comparator` in 4.35.0; this repo pins 4.33.1. NOT DONE: a
comparator-style check of the two Lean files here (would replace the
text scan of src/lean_kernel.rs, which seven referees broke).

B. NEW MILESTONE: docs/SURVIVOR-DECAY-UNIFORM.md, verifier
src/bin/verify-survivor-decay-uniform.rs, record
results/survivor-decay-uniform/. Found by reading the report, which said
that the exponent 1/3 of the effective note is the lane's own loss, not
Yu's. (So the earlier advice in this file, "do not look for a better
rate in the random walk", was wrong.)
(1) CUT AT THE MINIMUM (Lemma 1). Every word c is, in exactly one way,
u v with u "descending" (every nonempty suffix has 3^ones < 2^length)
and v a survivor word; c is a completion from a state exactly when the
state after u is a state. Hence, exactly,
N(s,k) = sum over A, B of [(s+A+B, k+B) is a state] * GR(A,B) *
#G_(n-A-B, a-B), GR(A,B) = number of descending words with A zeros and
B ones (the Lean GR A B).
(2) ZERO LAW WITH AN ABSOLUTE CONSTANT (Lemma 2). At a state with
a >= 1 and H >= eta + 2: N(s+1,k+1) < (2 beta/(beta-1)^2) N(s+1,k)
< (456/49) N(s+1,k), in EVERY class. Proof: cut both sides; pair
through the right part; left parts are descending words (A, B) against
(A-1, B+1); the two backward ballot bounds give the ratio, because the
descent of the second left part is H - 1 - mu >= theta' > 1. The old
constant was rho_0(q) ~ q log q.
(3) CONSEQUENCE (Theorems 3, 4, Corollaries 5, 6): the proofs of the
effective note with lambda_* = 1 - (1 - 2^(-1/2)) c_*^2/(2 beta),
c_* = 49/505, and R_t = floor(J_t/310) - 1: E_t <= 40 (R_t+1)
(beta-1)^(R_t+1) <= exp(-log t/(1250 (log log t + 25.5))) for
log t >= 1e7; first nontrivial length log t about 2.8e5 (was 3e10).
Still no power saving, nothing about one orbit, same for 3x - 1. The
rate is now the number of Yu scales times a constant; a better rate
needs a better bound for the runs of h*3^(-n).
(4) LEAN: both lemmas are kernel proved in lean/SurvivorBallotBounds.lean
(new section "The cut of a word at its minimum" ... "The zero law with
an absolute constant", about 610 lines): DescAt, SurvAt, desc_take_iff,
surv_drop_iff, exists_cut, cut_unique, comp_of_cut, cut_of_comp,
countP_split, cutTerm, cutSum, NC_eq_cutSum (for 2^s < 3^k; at (0,0)
cutSum is 0 and the statement does not apply), desc_count,
twelve_nineteen, GR_shift, zero_law_uniform. The file now has 55 roots
(was 43); the ballot verifier pins the new digest, the 12 new
statements, and has the kernel evaluate cutSum at 383 arguments. Its run
now takes between half a minute and two minutes. Lean techniques that worked: state the cut
in multiplied integer form (no subtraction of exponents of 3); existence
by exists_last_min on the weights 3^ones * 2^(length - l); counting by
countP_le_gsum / gsum_countP_le (cover / disjoint parts) and
countP_split (first i letters x other letters, by induction on i).
(5) REVIEW: one independent model referee read the written note (before
the Lean proof existed), recomputed everything, found no mathematical
error; its ten wording findings are fixed. A second referee compared the
Lean statements and definitions with the two notes, with its own
transcription of the definitions on all words of length at most 12: no
error in the statements, none vacuous; four sentences false as worded
(two in the header comment of the Lean file: DescAt/SurvAt are defined
for indices beyond |c| too, and exists_cut, cut_unique and desc_take_iff
all need i <= |c|; one in the uniform note about desc_count; one about
what Lemma 1 rests on) and looser points. ALL APPLIED after the three
commits above, so these corrections (Lean header comment and digest,
both notes, ballot verifier texts, two records) are UNCOMMITTED. Lesson,
again: say exactly what a Lean statement says, with its hypotheses;
"Lemma 2 is proved in Lean" was too much, because Lean proves the
inequality only, not N(s+1,k) > 0 and not the real bound.
(6) AFTER ANY EDIT of docs/SURVIVOR-DECAY-UNIFORM.md,
docs/SURVIVOR-BALLOT-BOUNDS.md, docs/SURVIVOR-DECAY-EFFECTIVE.md, the
Lean file or a verifier source: re-run the verifier that pins it.

C. PYTHON FILES (Jean, 2026-12-01: "remove the .py files ... as long as
we have a .rs paired file"). 16 of the 22 paired files were removed from
the working tree after a fresh comparison of outputs, with the records
results/python-removal/2026-12-01-batch-1.json (12 files) and
-batch-2.json (4 files); their verification records and the links in
ATTEMPT.md, APERIODIC-ATTEMPT.md and three docs now name the Rust
programs. NOT removed, with reasons in
results/python-removal/not-removed.json: verify_mask_resonance.py
(parity passes, but verify_explicit_log_gap.py, which has no Rust pair,
imports it); verify_record_residue_second_order.py (both programs abort
on stale pins of results/record-residue-response/verification.json;
results/record-residue-second-order/ does not exist although README
links to it); analyze.py, verify_universal.py, verify_frontier.py,
search_counterexample.py (the Rust ports give the same values but not
the same output, by design; a unit test and bench/compare.py use the
Python). These four need Jean's decision. 126 Python files have no Rust
pair. The removals are in the working tree only; Jean runs git.

2026-12-01, LATE: STATE AT A USAGE-LIMIT STOP (read this first).
origin/main = 49db466. UNCOMMITTED on top of it (Jean has not said to
push): the answers to the sixth and seventh referees. Seventh referee
(checker only): the scan did not read text as Lean does
(`instance/- -/rogue`, `0instance`, `0set_option` hid words), and
`variable (inst : LE Nat := ..)` leaked a rogue instance. Fixed: comments
become spaces, a word can begin after a number, `variable` may not have
`:=` or `[`, instances are named and Lean prints their types, and
`#synth` with pp.all must return the core instance for twelve classes
(CORE_INSTANCES). tests/lean-hostile has 19 files. Notes reworded: the
scan is "the program's reading, not Lean's". 30 lib tests pass, the three
verifiers exit 0, all seven records match. NOT reviewed: these last
changes. Sections below still say "six referees / twelve files" in
places; the notes in docs/ are current.
ONLINE RESEARCH (Jean's request, same day): four researchers were started
with notes in research_notes/Collatz conjecture routes survey/. Finished:
other_routes_and_recent_work.md. Possibly unfinished: tao_fine_scale_mixing.md,
diophantine_digit_runs.md, stopping_time_counting.md. No report was
written yet (reports/ is empty). The idea to test with those notes: Tao's
proof of n^(-A) decay for Syracuse random variables has the same
geometry as this lane (black triangles = digit runs that persist under
multiplication by 3, a renewal process, white points give a gain) and
seems to use only elementary input (orders of 2 mod 3^k), not Baker or
Yu; if its triangle-separation argument transfers to runs of h*3^(-n),
the rate exp(-(log t)^(1/3)) of the effective note might improve to a
power of t. Unchecked. One researcher reports a Lean kernel soundness
bug fixed in 4.32.2 (July 2026); the repo pins 4.33.1; verify the report.

2026-12-01 CLAUDE LANE, SIXTH ITEM (same session, same goal):
LEAN KERNEL PROOF OF THE TWO-SIDED BALLOT BOUNDS.
STATUS: THE CONJECTURE REMAINS UNRESOLVED.

Jean installed Lean on this Mac on 2026-12-01 (Homebrew elan-init,
elan 4.5.0; toolchain leanprover/lean4:v4.33.1, the one in
lean-toolchain). There is NO default toolchain: `lean` works only with
the repo as working directory. To compile a scratch file, run
`cd <repo> && lean /absolute/path/File.lean` (never `-o` into the repo).
All 186 Lean files of the repo are core Lean, no Mathlib, no lakefile.

Files: lean/SurvivorBallotBounds.lean (about 3220 lines, 43 roots,
compiles in about 8 s), lean/SurvivorLocalLaw.lean (about 250 lines,
7 roots), src/lean_kernel.rs (shared checker, unit tests),
tests/lean-hostile/ (the referees' twelve hostile Lean files + README),
results/survivor-ballot-bounds/axioms.txt and
results/survivor-decay-every-length/axioms.txt (Lean's output).
Run: cargo run --release --locked --bin verify-survivor-ballot-bounds
(about 20 s), ... --bin verify-survivor-decay-every-length (5 s),
cargo test --release --locked --lib lean_kernel, or
`lean lean/SurvivorBallotBounds.lean`, `lean lean/SurvivorLocalLaw.lean`.
Commits: afbff6c has the 20-root ballot file; 49db466 (pushed
2026-12-01) has the 43-root file with completions, the zero law and the
survivor count, the stricter checker and tests/lean-hostile (11 files).
After 49db466: the instances of the ballot file got names, the checker
asks Lean for the type of every instance, a twelfth hostile file, and
the wording fixes of the sixth referee.

THE CHECKER, AND WHAT NOT TO CLAIM ABOUT IT. SIX referees each built
hostile Lean files (forged output behind a silenced warning; comment
markers hidden in strings; a rogue `LE Nat` instance; an unexpander; an
open outer namespace with `_root_` decoys; and four ways past the text
rule on instances: `[Decidable True] : LE Nat`, a `let` in the type,
`Decidable (True) |> fun _ => LE Nat`, and
`Prod.fst $ Prod.mk (LE Nat) $ Nat → Decidable (True)`). The first ones
passed ALL the checks of the time; after the digest pin the later ones
passed only the checks of the TEXT (say it that way; "passed the checks
of the time" for all of them was called false). DO NOT describe the
check as a defence against hostile Lean files, as "not trusting what the
file prints", or state what a text rule ACHIEVES; describe each rule
literally. A local instance inside a definition body still passes
everything; only reading finds it.
It is a check of ONE file: src/lean_kernel.rs accepts only the Lean file
whose SHA-256 is the constant LEAN_SHA256 in the calling verifier, then
(i) checks the Lean version against lean-toolchain, (ii) text checks
(`static_problem`): outside comments no `"`, no «», no `#`, no `@[`, not
the letters `native`, none of 45 words (sorry, axiom, set_option,
import, open, local, notation, macro, syntax, elab, class, inductive,
abbrev, _root_, ...); the header of every `instance` (up to the first
`:=`, or to an earlier line-initial `|` not followed by `>`) has no
bracket, brace, `|`, `$` or `;`, none of 17 words (let, have, fun,
match, show, by, ...), `Decidable` once, and outside parentheses the
shape: name, groups, `:`, groups each followed by `→`, `Decidable`, one
last group; the word Decidable only occurs applied to an argument; one
namespace block; footer only `#print axioms` lines, (iii) compiles a
temp copy + its own `#check`, `set_option pp.all true in #check`,
`#print axioms` per root, then `set_option pp.all true in #check` per
instance, (iv) compares each statement with LEAN_ROOTS and the SHA-256
of each pp.all statement, (v) allows only propext / Classical.choice /
Quot.sound, (vi) requires the type Lean prints for every instance to
end, after its last top-level arrow, in `Decidable ...` (`result_head`),
(vii) kernel-evaluated spot values (`by decide +kernel`) against native
counts (ballot: 165 values of G, choose, GR, 10 of GT and 383 of NC;
decay: 82 of N; one evaluation per class and pair, so 54 and 46 distinct
pairs; in both, "state" is the decay note's: (0,0) or 3^k > 2^s, k may
exceed s; say exactly what is counted, the referees recount). Unit
tests: the twelve files of tests/lean-hostile are rejected, each for its
listed reason, and the two real Lean files pass. INSTANCES MUST BE NAMED
(`instance decSurv (w : List Bool) : Decidable (Surv w) := ...`).
TO CHANGE A LEAN FILE: edit it, re-read it, then run the verifier with
--lean-constants (for example
./target/release/verify-survivor-ballot-bounds --lean-constants); it
prints LEAN_SHA256 and LEAN_ROOTS for the file as it is; paste them over
the constants in that verifier, rebuild and run. New root theorems must
first be added by name to LEAN_ROOTS (any statement) and to the
`#print axioms` footer of the Lean file. The meaning of the statements
rests on reading the definitions and the instance declarations.

REFEREES of the Lean work (independent model agents, own code):
(1) first version of the ballot file (11 roots): proves the bounds of
Theorem 1 as described; no statement vacuous; Lean m = note's m for all
classes with s <= 60. (2) the local-law file: sound, one_probability is
part 1 of Lemma 7. (3) the 20-root ballot file and N_begin_one: the 11
old statements unchanged word for word; `Walk` described correctly and
true on 93,441 random periodic walks; the backwards-walk theorems are
what the notes say (GR, goodRotR, goodRotR1 = brute force; m exists
exactly when B >= 1 and equals ceil(A - B(beta-1)) for A+B <= 40). All
three found checker weaknesses or overclaims (above), fixed each time.
(4) the completions section: proves Lemma 6 of the decay note in the
integer form described, own count for all 2,204 states with t <= 19;
five false or imprecise sentences in notes and comments (fixed) and the
`let` instance file. (5) the zero-law section: proves Lemma 5 of the
effective note in the integer form described; own exact count at all
1,859,780 qualifying states of classes with t <= 90 (largest rho/rho_0
0.047); all eleven findings of (4) resolved; one more instance bypass
(`|>`) and seven minor wording points, fixed.
(6) the survivor-count section: proves C(s,kmin) <= s #G_s <=
30 C(s,kmin) for every s >= 1 as described; own count for s <= 3000
(largest ratio 21.18 at s = 2994; 21.0205 up to 2000); the eight
findings of (5) resolved; two false sentences ("the corollaries are not
formalised" in the Lean header and README; "passed the checks of the
time"), three minor ones, and the `$` instance file, all fixed.
NOT YET READ by a referee: the last checker change (strict header shape,
instance types taken from Lean) and the wording fixes made in answer
to (6). Every Lean section has been read by a referee.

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
- completions_lower / completions_upper (= Lemma 6 of the decay note in
  integers; NC s k n a = number of words with n letters, a ones, such
  that continuing a path of length s with k ones keeps 2^s' < 3^k' after
  each letter; n = a + z): m choose(n,a) <= n NC if n > 0,
  2^(s+n) < 3^(k+a), m >= 1, 2^(m-1) 3^a < 2^n; and
  (z+q+1) NC <= m choose(n+q,a) if 2^s <= 3^k, 3^(k+a) < 2^(s+n+q),
  2^(n+q) < 2^m 3^a. Via GR z a <= NC <= GR (z+q) a (GR_le_NC, NC_le_GR)
  with flipRev c = reverse c with letters exchanged, a permutation of
  the word classes (perm_flipRev), and countP_prepend (q ones in front).
  Brute force agrees for all 1209 states of classes with t <= 16.
- zero_law (= Lemma 5 of the effective note in integers): if
  2^(S+a+1+z) < 3^(k+a+1) < 2^(S+a+1+z+q), 2*3^(a+1) < 2^(a+1+z) and
  (3(1+q))^q 2^j0 <= 3^j0, then
  NC S (k+1) (a+1+z) a <= (7 j0 + 6 q + 25) * NC S k (a+1+z) (a+1).
  Steps: NC recursion by the first letter (comp_cons, NC_succ_zero,
  NC_succ_succ); leading_ones: NC s k (a+z+1) a = sum_{i<=a}
  NC (s+i+1) (k+i) (a-i+z) (a-i) if 2^(s+1) < 3^k; NC_ones_le;
  choose_up_pow: (Z+1)^q C(N+q,Z+q) <= (N+q)^q C(N,Z); choose_ratio_pow:
  (j+b+z)^j C(b+z,z) <= (j+b)^j C(j+b+z,z); tail_bound: 3^j N_j <=
  3(1+j+q)(3(1+q))^q 2^j N_0 (a 17-variable product chain, tail_chain,
  by calc with ac_rfl); geo_sum (invariant with explicit monomials).
  Lean gets 7 j0 + 6 q + 24 (the tail bound also holds for j = a).
  Brute force: all 69,865 states with a >= 1, H >= eta+2 of classes with
  t <= 40; largest ratio seen 2.79 against the bound 66.
- survivor_count (= Corollary 4 of the ballot note, for all s >= 1 and
  with 30 instead of 97): there is K with 2^s < 3^K, minimal, and
  choose s K <= s * GT s <= 30 * choose s K, where GT s = sum_j G s j =
  number of survivors among allWords s (GT_eq, mem_allWords,
  nodup_allWords). Proof without Corollary 3: classes below K are empty
  (G_eq_zero); for the class K+i: 5 s < 8 j since 3^5 < 2^8
  (five_lt_eight), m <= 3i+3 (m_le, from the least m and 27 > 24),
  5^i C(s,K+i) <= 3^i C(s,K) (choose_decay); class_bound; geo35 sums
  (i+1)(3/5)^i with an explicit monomial invariant. Largest ratio seen
  for s <= 2000: 21.02.
NOT formalised: Corollaries 2-3, m = floor(eta/(beta-1)) + 1 with reals,
arbitrary real steps, existence/uniqueness of m for the backwards walk,
that the ceilings of Lemma 6 and the hypotheses of Lemma 5 translate as
the notes say, N (local-law file) = NC (ballot file) across the two
files, anything else.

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

THE GENERAL CORE, LEMMA 6, THE ZERO LAW AND THE SURVIVOR COUNT ARE DONE
(see above). With part 1 of Lemma 7 this is the whole combinatorial
"local law" layer of the decay argument, plus the headline count. NEXT IDEAS: (a) nothing in Lean is waiting for a
referee except the last checker change; (b) port ratio_adjacent /
one_probability from SurvivorLocalLaw.lean to NC in the ballot file, so
that one file holds everything and N = NC needs no cross-file remark;
(c) the bulk lemma (D8 / effective Lemma 6) needs Robbins and Hoeffding:
not in core Lean; Mathlib is not installed (ask Jean before installing);
(d) the analytic steps (pairing inequality) need complex numbers.
Core Lean tips from this round: `rw [Nat.pow_add]` picks the first
power sum it finds, so pass the instance (`Nat.pow_add 2 x e`);
`Nat.pow_succ` takes explicit arguments; ac_rfl does not merge numerals
(write 3 * 2 and let omega make it 6); omega evaluates literal powers
like 2 ^ 3; to feed nonlinear facts to omega, name each monomial by a
`have` equation first.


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

