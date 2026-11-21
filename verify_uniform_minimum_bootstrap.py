#!/usr/bin/env python3
"""Finite arithmetic supporting a WRITTEN uniform minimum-tail bound.

This does not verify the analytic passage law or replay the external
formalization. Rational model examples are not Collatz trajectories.
"""
import argparse
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/uniform-minimum-bootstrap"
SOURCE = ROOT / "lean/UniformMinimumBootstrap.lean"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate_inputs():
    rows = {}
    for name in ("record-minimum-transfer", "natural-density"):
        path = ROOT / "results" / name / "verification.json"
        record = json.loads(path.read_text())
        if name == "record-minimum-transfer":
            assert record["status"] == "passed"
        for file, digest in record["sha256"].items():
            assert sha(ROOT / file) == digest, (name, file)
        rows[name] = {
            "record_sha256": sha(path),
            "authenticated_files": len(record["sha256"]),
            "scope": ("kernel arithmetic plus exact finite checks; analytic assembly written"
                      if name == "record-minimum-transfer" else
                      "floating-point and Monte Carlo sanity checks; analytic theorem written"),
        }
    review = json.loads((OUT / "external-source-review.json").read_text())
    assert review["commit"] == "976fffb160744c56f1f26912f7bd23d195fe02d2"
    assert review["local_external_kernel_replay"] is False
    assert review["local_analytic_dependency"] is False
    assert len(review["files"]) == 8
    assert all(re.fullmatch(r"[0-9a-f]{64}", f["sha256"]) for f in review["files"])
    # Recorded web identities are provenance, not an external proof check.
    return rows


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source
    roots = re.findall(r"^theorem (\w+)", source, re.M)
    assert len(roots) == 11
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="uniform-minimum-bootstrap-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        p = subprocess.run(
            [lean, "-j", str(threads), "-o", str(folder / "UniformMinimumBootstrap.olean"),
             str(SOURCE)], cwd=ROOT, env=env, capture_output=True, text=True)
        assert p.returncode == 0 and not (p.stdout + p.stderr).strip(), p.stdout + p.stderr
        audit = folder / "Audit.lean"
        audit.write_text("import UniformMinimumBootstrap\n" + "".join(
            f"#print axioms UniformMinimumBootstrap.{name}\n" for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env,
                           capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout + p.stderr
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        p.stdout, re.M)
    axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                         if a.strip()) for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(used) <= ALLOWED for used in axioms.values())
    (OUT / "axioms.txt").write_text(p.stdout)
    return {"version": version, "roots": len(roots), "axioms": axioms,
            "native_evaluation": False, "elapsed_seconds": round(time.monotonic() - start, 3)}


def recurrence_checks():
    rows = []
    checks = 0
    for q in (F(0), F(1, 4), F(1, 2), F(9, 10), F(99, 100)):
        for base, error in ((F(0), F(0)), (F(1, 7), F(2, 9)),
                            (F(3, 11), F(1, 10000))):
            p, total, power = base, F(0), F(1)
            cap = base + error / (1 - q)
            for n in range(513):
                assert (1 - q) * total == 1 - power
                assert total <= 1 / (1 - q)
                assert p == base + error * total and p <= cap
                next_p = p + error * power
                # Equality cases exercise the largest permitted recurrence.
                assert next_p - p == error * q ** n
                total += power
                power *= q
                p = next_p
                checks += 1
            rows.append({"q": str(q), "base": str(base), "error": str(error),
                         "last_index_checked": 512, "all_comparisons_exact": True})
    return {"checks": checks, "rows": rows}


def rate_checks():
    cases = optimality = 0
    explicit = []
    for r in (F(1, 100), F(1, 20), F(1, 3), F(2)):
        for k in (F(1, 2), F(1), F(2), F(3)):
            for c in (F(1, 100), F(1, 40), F(1, 5), F(1), F(3)):
                beta, rho = r / (k + c), r * c / (k + c)
                assert k * beta + rho == r
                assert c * beta == rho and rho > 0
                for shift in range(-8, 9):
                    b = beta + F(shift, 10)
                    assert min(r - k * b, c * b) <= rho
                    optimality += 1
                cases += 1
        assert r * F(1, 40) / (2 + F(1, 40)) == r / 81
        explicit.append({"r": str(r), "conditional_c": "1/40", "rho": str(r / 81)})
    # Integer powers check balanced errors without floating-point roots.
    powers = 0
    for base in (2, 3, 5):
        for p in range(1, 6):
            for q in range(1, 6):
                for r in range(1, 5):
                    for j in range(1, 5):
                        H = base ** ((2*q+p)*j)
                        v = base ** (q*r*j)
                        rho_value = F(1, base ** (p*r*j))
                        assert F(v*v, H**r) == rho_value
                        assert rho_value**q * v**p == 1
                        powers += 1
    return {"rate_balances": cases, "optimality_comparisons": optimality,
            "integer_power_balances": powers, "explicit_coefficient_checks": explicit}


def moment_model_checks():
    # This law has a power tail and p_1 < 1. It is not a Collatz orbit.
    cases = 0
    for M in (2, 7, 31, 128):
        for weight in (F(1, 10), F(1, 2), F(9, 10)):
            for rho in (1, 2, 3):
                K = M**rho
                for H in range(1, 2*M+1):
                    tail = weight if H < M else F(0)
                    assert tail <= F(K, H**rho)
                    cases += 1
                assert 1-weight < 1
    return {"two_atom_tail_comparisons": cases,
            "interpretation": "probability laws only; not actual Collatz counterexamples"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=16)
    parser.add_argument("--lean", default=str(Path.home() /
                        ".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = authenticate_inputs()
    kernel_record = kernel(args.lean, args.threads)
    finite = {"recurrences": recurrence_checks(), "rates": rate_checks(),
              "probability_model": moment_model_checks()}
    (OUT / "finite-checks.json").write_text(json.dumps(finite, indent=2) + "\n")
    files = ["docs/UNIFORM-MINIMUM-BOOTSTRAP.md", "lean/UniformMinimumBootstrap.lean",
             "verify_uniform_minimum_bootstrap.py",
             "results/uniform-minimum-bootstrap/axioms.txt",
             "results/uniform-minimum-bootstrap/finite-checks.json",
             "results/uniform-minimum-bootstrap/external-source-review.json",
             "docs/RECORD-MINIMUM-DESCENT.md", "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md",
             "docs/PREDECESSOR-DENSITY-REVIEW.md",
             "results/record-minimum-transfer/verification.json",
             "results/natural-density/verification.json"]
    record = {
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "status": "passed", "conjecture_status": "unresolved",
        "written_conclusion": "E(X,H) <= K X H^(-r*c/(2+c)) using the WRITTEN local passage stability",
        "kernel": kernel_record, "authenticated_inputs": inputs,
        "finite_summary": {"recurrences": finite["recurrences"]["checks"],
                           **finite["rates"], **finite["probability_model"]},
        "not_verified": ["analytic passage stability", "real-variable bootstrap assembly",
                         "external Nashida/Mazur/Shaik kernel closure",
                         "the numerical value 1/40 for the LOCAL stability rate",
                         "Collatz convergence or divergence"],
        "external_rate_status": "r/81 conditional on reviewed external recursion and conversion; not replayed",
        "commands": ["python3 verify_uniform_minimum_bootstrap.py --threads 16"],
        "sha256": {file: sha(ROOT / file) for file in files},
    }
    (OUT / "verification.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"status": record["status"], "kernel_roots": kernel_record["roots"],
                      "finite_summary": record["finite_summary"],
                      "manifest_entries": len(record["sha256"]),
                      "conjecture_status": "unresolved"}, indent=2))


if __name__ == "__main__":
    main()
