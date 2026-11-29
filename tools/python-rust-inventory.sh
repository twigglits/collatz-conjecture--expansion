#!/usr/bin/env bash
# Run from anywhere in the Git worktree to inventory Python-to-Rust pairs.
set -euo pipefail

root=$(git rev-parse --show-toplevel)
cd -- "$root"

# NUL-delimited paths preserve unusual filenames. Sort and deduplicate in case
# Git reports multiple index entries for an unmerged path.
git ls-files -z --cached --others --exclude-standard -- '*.py' | LC_ALL=C sort -zu | {
    present=0
    missing=0
    printf 'Rust file presence only; parity has not been checked.\n'
    while IFS= read -r -d '' python_path; do
        [[ -f "$python_path" ]] || continue

        if [[ "$python_path" == search_counterexample.py ]]; then
            rust_path=src/main.rs
        else
            stem=${python_path##*/}
            stem=${stem%.py}
            rust_path=src/bin/${stem//_/-}.rs
        fi

        if [[ -f "$rust_path" ]]; then
            status=present
            ((present += 1))
        else
            status=missing
            ((missing += 1))
        fi
        printf '%s\t%q\t-> %q\n' "$status" "$python_path" "$rust_path"
    done
    printf '\nTotal Python files: %d (Rust present: %d, missing: %d)\n' \
        "$((present + missing))" "$present" "$missing"
}
