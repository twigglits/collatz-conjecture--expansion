# Collatz project memory

## Memory files (read this first)

On 2026-11-21 this memory was split across several files so that each stays
well below tool read limits. All text was moved verbatim; nothing was
deleted or reworded. This file holds the current status and standing
context. The numbered archives are historical, numbered oldest first.
Newer entries, source files and verification records take precedence.

| File | Dates | Contents |
|---|---|---|
| [MEMORY.md](MEMORY.md) | 2026-11-27 to 12-01 | Current status; 2026-12-01 Claude lane (Lean KERNEL PROOFS of the two-sided ballot bounds, the completions lemma and the zero law; an EFFECTIVE rate at every length from Yu's theorem, with a bound below the sieve count; decay of the survivor coefficients at EVERY length, ineffective; two-sided ballot bounds for survivor classes); 2026-11-30 Claude lane, two milestones (digit-run lineages of h*3^-n with the subspace-theorem bound; survivor count for most lengths: record, referee, docs; new Mac build notes; pair-swap route for every-length decay); 2026-11-27 Claude lane, two milestones (survivor collision criterion with the family of additive constants; survivor binary continuation: exact structure and certified cancellation); standing context at the end |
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

