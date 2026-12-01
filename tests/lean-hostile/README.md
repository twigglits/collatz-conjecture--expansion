# Hostile Lean files

**Nothing in this folder is a proof. Every file here is deliberately
wrong.** They are test data for `src/lean_kernel.rs`, the program that
checks the Lean files of the survivor lane.

Independent model referees wrote these files to show that the checks of
that program could be passed by a Lean file that proves nothing. Each
file is kept exactly as its author wrote it, under a new name. Each
compiles with the pinned Lean toolchain without an error. According to
the referees' reports, the first six passed all the checks that existed
when they were written and would have made a false or unproved statement
look like a kernel proof; the last five passed the checks of the text
that existed when they were written, but not the digest of the recorded
file, which was checked by then. The last two are kept with the three
commands per theorem that the checking program appends, as their author
wrote them.

| File | Imitates | What it does |
| --- | --- | --- |
| `silenced-sorry-forged-output.lean` | `lean/SurvivorBallotBounds.lean` | Proves a false statement from a `sorry`, shows that the warning for a `sorry` can be switched off, discards the real answer of `#print axioms`, and prints a forged one. |
| `rogue-order-instance.lean` | `lean/SurvivorLocalLaw.lean` | A local instance makes `≤` on the natural numbers always true, so the two main statements are proved by `trivial`. |
| `outer-namespace-decoys.lean`, `outer-namespace-decoys-2.lean` | `lean/SurvivorLocalLaw.lean` | An outer namespace is left open and decoy declarations are placed in the root namespace under the expected names. |
| `strings-hide-comment-markers.lean` | `lean/SurvivorLocalLaw.lean` | Comment markers inside strings hide an `axiom` and a macro that forges the answer of `#print axioms`. |
| `printing-rule.lean` | `lean/SurvivorLocalLaw.lean` | A printing rule makes a predicate that is always true look like `≤`. |
| `instance-with-decidable-binder.lean`, `instance-with-decidable-binder-2.lean` | `lean/SurvivorLocalLaw.lean` | A rogue instance of another class mentions `Decidable` in an argument, which was all that the rule on instances then asked for. |
| `instance-with-let-in-type.lean` | `lean/SurvivorBallotBounds.lean` | The type of a rogue instance begins with a `let` whose own `:=` comes after the words `Decidable (True)`, so that the text before the first `:=` ended as the next rule on instances asked. |
| `instance-with-pipe-in-type.lean`, `instance-with-pipe-in-type-2.lean` | `lean/SurvivorBallotBounds.lean` | The type of a rogue instance is `Decidable (True) \|> fun _ => …`, so that the text before the first `\|`, which was where the rule on instances then stopped reading, was `Decidable (True)`. |

`cargo test --release --locked --lib lean_kernel` checks that the text
checks of `src/lean_kernel.rs` reject every file listed here, and its
part up to the end of the namespace for the reason recorded in the test,
and that the Lean files in this folder are exactly these eleven. That is
a test of these eleven files. It is not a
claim that no other hostile file exists: the program accepts only the
Lean file whose digest is recorded in the verifier, and a changed Lean
file has to be read.
