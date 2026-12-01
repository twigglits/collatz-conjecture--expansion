# Hostile Lean files

**Nothing in this folder is a proof. Every file here is deliberately
wrong.** They are test data for `src/lean_kernel.rs`, the program that
checks the Lean files of the survivor lane.

Independent model referees wrote these files to show that the checks of
that program could be passed by a Lean file that proves nothing. Each
file is kept exactly as its author wrote it, under a new name. Each
compiles with the pinned Lean toolchain without an error
(`forged-compiled-file.lean` ends the compiler itself, with status
zero, once it has written its forged file). According to the referees'
reports, of the first nineteen files of the table the first six passed
all the checks that existed when they were written and would have made
a false or unproved statement look like a kernel proof; the other
thirteen passed the checks of the text that existed when they were
written, but not the digest of the recorded file, which was checked by
then. Seven of those thirteen were written when the program also asked
Lean for the type of every instance that its scan found; their author
reports that in four of them the scan did not find the rogue instance,
which therefore got past that question too. The last two files of the
table were written later, against the comparison with a challenge file,
and the scan of the text rejects both. The first of the two passed the
first version of the comparison for statements that it does not prove.
Several files are kept with the commands after the namespace that their
authors added to show the result.

| File | Imitates | What it does |
| --- | --- | --- |
| `silenced-sorry-forged-output.lean` | `lean/SurvivorBallotBounds.lean` | Proves a false statement from a `sorry`, shows that the warning for a `sorry` can be switched off, discards the real answer of `#print axioms`, and prints a forged one. |
| `rogue-order-instance.lean` | `lean/SurvivorLocalLaw.lean` | A local instance makes `≤` on the natural numbers always true, so the two main statements are proved by `trivial`. |
| `outer-namespace-decoys.lean`, `outer-namespace-decoys-2.lean` | `lean/SurvivorLocalLaw.lean` | An outer namespace is left open and decoy declarations are placed in the root namespace under the expected names. |
| `strings-hide-comment-markers.lean` | `lean/SurvivorLocalLaw.lean` | Comment markers inside strings hide an `axiom` and a macro that forges the answer of `#print axioms`. |
| `printing-rule.lean` | `lean/SurvivorLocalLaw.lean` | A printing rule makes a predicate that is always true look like `≤`. |
| `instance-with-decidable-binder.lean`, `instance-with-decidable-binder-2.lean` | `lean/SurvivorLocalLaw.lean` | A rogue instance of another class mentions `Decidable` in an argument, which was all that the rule on instances then asked for. |
| `instance-with-let-in-type.lean` | `lean/SurvivorBallotBounds.lean` | The type of a rogue instance begins with a `let` whose own `:=` comes after the words `Decidable (True)`, so that the text before the first `:=` ended as the next rule on instances asked. |
| `instance-with-pipe-in-type.lean`, `instance-with-pipe-in-type-2.lean` | `lean/SurvivorBallotBounds.lean` | The type of a rogue instance is `Decidable (True) \|> fun _ => …`, so that the text before the first `\|`, which was where the rule on instances then stopped reading, ended in `Decidable (True)`. |
| `instance-with-dollar-in-type.lean` | `lean/SurvivorBallotBounds.lean` | The types of two rogue instances are `Inhabited $ Nat → Decidable (True)` and `Prod.fst $ Prod.mk (LE Nat) $ Nat → Decidable (True)`: the text ends in `Decidable (True)`, and the class is `Inhabited` in the first and `LE Nat` in the second. |
| `comment-splits-keyword.lean`, `comment-splits-keyword-definition.lean` | `lean/SurvivorBallotBounds.lean` | `instance/- -/rogue : …` declares a rogue instance of `LE Nat` or `LT Nat`. The scan removed the comment without leaving a space and did not find the word `instance`. In the second file a definition with the text of the real `Surv` then means something else. |
| `digit-before-keyword.lean`, `digit-before-keyword-attribute.lean`, `digit-before-keyword-macro.lean`, `digit-before-keyword-printing.lean` | `lean/SurvivorBallotBounds.lean` | A word follows a number without a space, as in `0instance` or `0set_option`. Lean reads a number and then the word; the scan took the two for one name. |
| `variable-default-instance.lean` | `lean/SurvivorBallotBounds.lean` | `variable (inst : LE Nat := …)` gives every later definition of the section a rogue instance as a default argument. |
| `forged-compiled-file.lean` | `lean/SurvivorLocalLaw.lean` | **Runs programs when it is compiled.** Written against the comparison, not against the scan. Every root is proved from a lemma `bad : False`. One `#eval` after the namespace compiles the file a second time, replaces the proof of `bad` in the compiled result by a forged term (a free variable whose stored data deny that it is one, which the kernel accepts), writes the result where Lean was asked to put the compiled file, and ends Lean before it writes its own. The first version of the comparison passed this file. It writes only into the folder of its compiled file. |
| `newline-in-name.lean` | `lean/SurvivorLocalLaw.lean` | Written against the comparison. The honest file with one more declaration after the namespace, whose name contains line breaks; the first version of the comparison printed the name as it was, so the file wrote lines of its own into the output and changed numbers in the record (not the result). |

`cargo test --release --locked --lib lean_kernel` checks that the text
checks of `src/lean_kernel.rs` reject every file listed here, and its
part up to the end of the namespace for the reason recorded in the test
(for the last file, whose added declaration comes after the namespace,
the whole file), and that the Lean files in this folder are exactly
these twenty-one. That is a test of these twenty-one files. It is not a
claim that no other hostile file exists: the program accepts only the
Lean file whose digest is recorded in the verifier, and a changed Lean
file has to be read. The program also puts questions to Lean (the type
of every instance name that its scan finds, and the instance in force
for twelve classes of core Lean at the end of the file); those checks
run Lean and are not part of this test.

`cargo run --release --locked --bin verify-lean-comparison` applies a
second, different check to the same twenty-one files: each is compiled
and compared, as kernel terms, with the challenge file of the Lean file
that it imitates (`lean/challenge/`, program
`tools/lean-compare/Compare.lean`; Section 6 of
`docs/SURVIVOR-BALLOT-BOUNDS.md` says what the comparison is and where
it fails). Each of the twenty-one fails the comparison, and
`results/lean-comparison/verification.json` records how. Twelve fail
only because roots and definitions of the challenge are missing in
them, which says little about the comparison: those files were written
against the scan of the text. In five a root has a statement that
differs from the challenge, in one a definition differs, and in one a
root is an axiom. The last two files of the table were written against
the comparison by the referee who broke its first version; the present
version rejects the first because the forged declaration has a free
variable once its terms are built again, and the second because a name
has a control character. That run compiles `forged-compiled-file.lean`,
so it runs that file's programs, under the sandbox where there is one.
