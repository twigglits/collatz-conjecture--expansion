# Project continuity

Read [MEMORY.md](MEMORY.md) at the start of a session, then
[ATTEMPT.md](ATTEMPT.md) and the notes relevant to the current user request.
The older archives MEMORY_1.md to MEMORY_11.md were removed from the working
tree on 2026-12-12 with the lanes they describe; they are in git at commit
8a37a48 (`git grep -n keyword 8a37a48 -- 'MEMORY*.md'`). Read them only when
an older topic is needed. Later archives start at MEMORY_12.md.
The memory is a dated research handoff; source files, verification records,
and newer user instructions take precedence.

- Preserve the distinction between kernel proofs, native finite checks,
  independent Python checks, written arguments, and external dependencies.
- The positive-integer Collatz conjecture remains unresolved in this project.
  Do not report a reformulation, finite exclusion, or restricted-family
  result as a complete proof.
- Allow longer Rust and Lean runtimes on the current machine. Prefer
  sequential heavy checks and reuse completed verification when appropriate.
- The user stages and commits work while the assistant works. Preserve the
  index and existing changes; stage or commit only if explicitly asked.
- Keep credentials out of source, memory, output, and commits. See the
  credential-handling note in MEMORY.md before any necessary installation.

## Python → Rust pairing (HARD RULE)

**Any and all Python in this repo gets a paired Rust file. Once the Rust code outputs exactly the correct and expected values, the Python file may be deleted from the repo.** This rule is mandatory for every agent working here, not a preference. It is the same rule as in CLAUDE.md.

1. **Every Python file needs a Rust pair.** This covers existing files and any new Python an agent writes. A task that adds or changes Python is not complete until its Rust pair exists and passes the parity check in step 3. Do not leave Python unpaired at the end of a task.
2. **Pairing convention.** `name_with_underscores.py` is paired with `src/bin/name-with-hyphens.rs`, run as `cargo run --release --locked --bin name-with-hyphens`. Existing pairs: `analyze.py` ↔ `src/bin/analyze.rs`, `verify_universal.py` ↔ `src/bin/verify-universal.rs`, `verify_frontier.py` ↔ `src/bin/verify-frontier.rs`, `search_counterexample.py` ↔ `src/main.rs`, `src/bin/verify-record-residue-second-order.rs` ↔ `src/bin/verify-record-residue-second-order.rs`. Python helpers that other scripts import go into a shared Rust module under `src/` that the binaries use. Use exact integer or rational arithmetic (`num-bigint`) wherever the Python uses `int` or `Fraction`. Adding a crate changes `Cargo.lock`, so tell the user.
3. **Parity means identical output.** Run the Python and the Rust on the same inputs and arguments. Their stdout and every file they write (for example `results/<name>/*.json`) must match exactly, value for value. Exclude only fields that legitimately differ between runs, such as timestamps, temp paths, elapsed times and the hash of the script itself, and list those exclusions. If exact identity is impossible (for example floating-point library differences), stop and ask the user. Do not loosen the comparison, and do not delete the Python.
   - Prefer deterministic designs: integer or rational arithmetic, fixed-point intervals with directed rounding, explicitly specified PRNGs, and `sort_keys=True` JSON with no floats. These make byte-identical output achievable.
4. **Record the evidence** before any deletion: write `results/<name>/rust-parity.json` containing both commands, the compared files, their SHA-256 digests and the excluded fields.
5. **Before deleting a Python file**, all of the following must hold:
   - The Python file is tracked and committed in git, so it remains recoverable. If it is untracked or has uncommitted changes, ask the user to commit first.
   - No remaining Python file imports it.
   - Every verification manifest, doc, README/ATTEMPT reproduction command and script that references or hashes the `.py` has been switched to the Rust binary. The Rust run regenerates any manifest that pinned the Python hash, and dependent records are re-verified.
6. **Deletion means deleting from the working tree.** Agents stage, commit or push only when the user asks; the version-control rules are in CLAUDE.md.

Keep MEMORY.md current after substantive research milestones or explicit
user requests to save project context. When it grows past about 100 KB,
follow its maintenance note: move the oldest blocks verbatim into the next
MEMORY_N.md and update the index.
