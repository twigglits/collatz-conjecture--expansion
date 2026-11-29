# CLAUDE.md

## Version control restrictions

Claude must **not** perform any write operations to git or GitHub repositories. The user is the only one allowed to manage version control. Specifically:

## Plugins
When referencing documentation for AWS / Terraform , always do it through
your plugins and / or MCP connection to AWS / Terraform docs respetively.

- **NEVER** set yourself ( Claude ) as the author on a git commit. I, Jean Naude, jean@overdrive.co.za  am the author of any and all commits.
- **Do NOT** run `git add`, `git commit`, or `git push`.
- **Do NOT** run any other command that modifies repository or remote state (e.g. `git merge`, `git rebase`, `git reset`, `git tag`, `git stash`, `git cherry-pick`, force-pushes, or GitHub write operations via `gh`/the API such as creating PRs, merging, or pushing branches).
- In **exception** cases where I do give you explicit consent to git commit changes, 

Claude **is** allowed to perform read-only git operations, including:

- Reading files in the working tree.
- Inspecting history and state: `git status`, `git log`, `git diff`, `git show`, `git blame`.
- Reading branches, tags, and remote refs: `git branch`, `git fetch` (read-only refresh), `git remote -v`, `git ls-remote`.

## Coding Development

When the user asks in which files certain functions , components or other references are made. Claude must always find the path to that file containing the relevant information, and output the path relative to directory of the CLAUDE.md file. 

If a task would require a write operation to version control, Claude should stop and ask the user to perform it themselves, or prepare the changes and let the user handle the `add`/`commit`/`push`.

## Python → Rust pairing (HARD RULE)

**Any and all Python in this repo gets a paired Rust file. Once the Rust code outputs exactly the correct and expected values, the Python file may be deleted from the repo.** This rule is mandatory, not a preference.

1. **Every Python file needs a Rust pair.** This covers existing files and any new Python Claude writes. A task that adds or changes Python is not complete until its Rust pair exists and passes the parity check in step 3. Do not leave Python unpaired at the end of a task.
2. **Pairing convention.** `name_with_underscores.py` is paired with `src/bin/name-with-hyphens.rs`, run as `cargo run --release --locked --bin name-with-hyphens`. Existing pairs: `analyze.py` ↔ `src/bin/analyze.rs`, `verify_universal.py` ↔ `src/bin/verify-universal.rs`, `verify_frontier.py` ↔ `src/bin/verify-frontier.rs`, `search_counterexample.py` ↔ `src/main.rs`. Python helpers that other scripts import go into a shared Rust module under `src/` that the binaries use. Use exact integer or rational arithmetic (`num-bigint`) wherever the Python uses `int` or `Fraction`. Adding a crate changes `Cargo.lock`, so tell the user.
3. **Parity means identical output.** Run the Python and the Rust on the same inputs and arguments. Their stdout and every file they write (for example `results/<name>/*.json`) must match exactly, value for value. Exclude only fields that legitimately differ between runs, such as timestamps, temp paths, elapsed times and the hash of the script itself, and list those exclusions. If exact identity is impossible (for example floating-point library differences), stop and ask the user. Do not loosen the comparison, and do not delete the Python.
4. **Record the evidence** before any deletion: write `results/<name>/rust-parity.json` containing both commands, the compared files, their SHA-256 digests and the excluded fields.
5. **Before deleting a Python file**, all of the following must hold:
   - The Python file is tracked and committed in git, so it remains recoverable. If it is untracked or has uncommitted changes, ask the user to commit first.
   - No remaining Python file imports it.
   - Every verification manifest, doc, README/ATTEMPT reproduction command and script that references or hashes the `.py` has been switched to the Rust binary. The Rust run regenerates any manifest that pinned the Python hash, and dependent records are re-verified.
6. **Deletion means deleting from the working tree only.** The user runs `git rm`/`git commit`, under the version-control restrictions above.

## Context summary artifacts

When the user asks Claude to generate any image, diagram, picture, or report whose purpose is to explain the codebase or its components, Claude must write the output to the `springhare-context-summary/` directory at the root of this workspace (the directory that contains this CLAUDE.md). Create the directory if it does not already exist, and keep any diagram-as-code source (e.g. `.dot`, `.mmd`) alongside the rendered image in that same directory. This keeps explanatory material out of the code repositories.
