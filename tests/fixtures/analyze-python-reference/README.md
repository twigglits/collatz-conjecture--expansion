# Reference outputs of the Python analysis

These three files were written on 2026-12-01 (UTC) by the Python program
`analyze.py`, which `src/bin/analyze.rs` replaced, on the committed sweep
data `results/raw.jsonl`. They are the reference for the test
`full_outputs_and_exact_results_match_the_recorded_python_reference` in
`src/bin/analyze.rs`. Before `analyze.py` was removed, that test ran the
Python program itself; these files are what it produced in that way.

| File | What it is | SHA-256 |
| --- | --- | --- |
| `reference.json` | For every sampled start its verdict, and for every cycle its members and data, computed with the functions `classify_big` and `odd_step` of `analyze.py` | `f8591eddbfc2764cee8719b33938b14b6375b6e83ab204bbaecd2386d8fc2916` |
| `summary.md` | The summary that `analyze.py` wrote; equal byte for byte to the committed `results/summary.md` | `1d3eb3a502d64b47d33a042de68d5a0fd987e0a36bc226480048ee8f85b81314` |
| `CollatzCerts.lean` | The certificate file that `analyze.py` wrote. It is test data here and is not compiled; the certificate file of the repository is `CollatzCerts.lean` in the root, which an earlier version of the script wrote | `efef8c8d1f7fa212f301f178ad2f02702fc2f384d29fafbd129461f7951c8798` |

Inputs: `analyze.py` with SHA-256
`711fc32ecb918c5d9b52d3b2eeaa2fc9ce56c5cae711280b9952e290bfece693`
(recover it with `git show 69a77b3:analyze.py`), `results/raw.jsonl` with
SHA-256 `0d0da7742538f51f140a9b39f8006097db2473c5e412dc1674cd0200f8724bf3`, Python 3.15.2.
