"""Check the arithmetic supporting the unrestricted quadratic energy bound.

The infinite energy estimate and Lp interpolation are written mathematics.
The latter retains Tao's external mixing theorem. The external manuscript's
Lean development is identified, not independently rebuilt by this script.
No assertion here proves the Collatz conjecture.
"""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

from verify_syracuse_collision import forward_laws, overlap_functions

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/syracuse-energy"
SOURCE = ROOT / "lean/SyracuseEnergy.lean"
ROOTS = [
    "power_three_odd", "numerator_odd", "odd_power_cancellation",
    "fixed_total_injective", "append_outer", "quotient_injective",
    "ranked_square_bound", "moment_q_step", "moment_m_step", "moment_s_step",
    "energy_polynomial", "quadratic_coefficient_bound",
]
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source, token
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="syracuse-energy-") as tmp:
        build = subprocess.run(
            [lean, "-j", str(threads), "-o", str(Path(tmp) / "SyracuseEnergy.olean"), str(SOURCE)],
            cwd=ROOT, text=True, capture_output=True)
        assert build.returncode == 0 and not (build.stdout + build.stderr).strip(), build
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import SyracuseEnergy\n" + "".join(
            f"#print axioms SyracuseEnergy.{name}\n" for name in ROOTS))
        result = subprocess.run([lean, str(audit)], cwd=tmp, text=True,
                                env={"LEAN_PATH": tmp, "PATH": "/usr/bin:/bin"},
                                capture_output=True)
        assert result.returncode == 0 and not result.stderr, result
        found = re.findall(
            r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            result.stdout, re.M)
        axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                             if a.strip()) for name, raw in found}
        assert set(axioms) == set(ROOTS)
        assert all(set(used) <= ALLOWED for used in axioms.values())
    (OUT / "axioms.txt").write_text(result.stdout)
    return {"version": version, "roots": len(ROOTS), "axioms": axioms,
            "native_evaluation": False, "elapsed_seconds": round(time.monotonic() - start, 3)}


def compositions(total, n):
    if n == 1:
        if total >= 1:
            yield (total,)
        return
    for a in range(1, total - n + 2):
        for rest in compositions(total - a, n - 1):
            yield (a,) + rest


def numerator(word):
    """Direct closed sum in OUTERMOST-FIRST order, independent of Lean recursion."""
    return sum(3 ** j * 2 ** sum(word[j + 1:]) for j in range(len(word)))


def word_checks(max_depth=6, max_total=18):
    counts = {"words": 0, "fixed_total_groups": 0, "nonempty_fibres": 0,
              "quotient_rank_bounds": 0, "truncated_energy_bounds": 0}
    rows = []
    for n in range(1, max_depth + 1):
        mod = 3 ** n
        masses = [F(0)] * mod
        weighted_moment = F(0)
        for total in range(n, max_total + 1):
            fibres = defaultdict(list)
            seen = set()
            inv = pow(2 ** total, -1, mod)
            for w in compositions(total, n):
                b = numerator(w)
                assert b % 2 == 1 and b not in seen
                seen.add(b)
                # Also evaluate the rational affine composition directly.
                value = F(0)
                for a in reversed(w):
                    value = (3 * value + 1) / 2 ** a
                assert value == F(b, 2 ** total)
                assert numerator((7,) + w) == 2 ** total + 3 * b
                fibres[b * inv % mod].append(b)
                counts["words"] += 1
            counts["fixed_total_groups"] += 1
            for r, bs in fibres.items():
                m = len(bs)
                quotients = sorted(b // mod for b in bs)
                assert len(set(quotients)) == m
                assert all(j <= q for j, q in enumerate(quotients))
                assert m * m <= m + 2 * sum(quotients)
                assert mod * m * m <= mod * m + 2 * sum(bs)
                masses[r] += F(m, 2 ** total)
                weighted_moment += total * (total + 1) * F(mod * m + 2 * sum(bs), 4 ** total)
                counts["nonempty_fibres"] += 1
                counts["quotient_rank_bounds"] += 1
            energy = mod * sum(m * m for m in masses)
            telescoping_mass = F(1, n) - F(1, total + 1)
            assert energy <= telescoping_mass * weighted_moment
            assert weighted_moment <= F(n * (152 * n * n + 240 * n + 88), 81)
            counts["truncated_energy_bounds"] += 1
        rows.append({"depth": n, "max_total": max_total,
                     "retained_mass": str(sum(masses)), "truncated_energy": str(energy),
                     "truncated_moment": str(weighted_moment)})
    return {"counts": counts, "rows": rows}


def muljet(a, b):
    """Taylor coefficients through degree two; exact rational arithmetic."""
    return tuple(sum(a[j] * b[k-j] for j in range(k + 1)) for k in range(3))


def powjet(a, n):
    out = (F(1), F(0), F(0))
    for _ in range(n):
        out = muljet(out, a)
    return out


def moment_checks():
    # G_t(z)=3z/(4-z), G_o(z)=z/(2-z). These are Taylor jets at z=1.
    tilted, original = (F(1), F(4, 3), F(4, 9)), (F(1), F(2), F(2))
    rows = []
    for n in range(33):
        a = powjet(tilted, n)
        # Exact generating function of E_t[z^A y], using a change of law
        # on each suffix, instead of the moment recurrences in the proof.
        terms = [muljet(powjet(tilted, n-j), powjet(original, j)) for j in range(n)]
        h = tuple(sum((t[k] for t in terms), F(0)) / 3 for k in range(3))
        assert a[1] == F(4 * n, 3)
        assert 2 * a[2] + a[1] == F(16 * n*n + 4*n, 9)
        assert h[0] == F(n, 3)
        assert h[1] == F(5*n*n - n, 9)
        assert 2*h[2] + h[1] == F(76*n**3 + 3*n*n - 19*n, 81)
        mixed = 2*a[2] + 2*a[1] + 4*h[2] + 4*h[1]
        assert mixed == F(n * (152*n*n + 240*n + 88), 81)
        if n:
            assert mixed / n <= F(160, 27) * n*n
        rows.append({"depth": n, "A_Aplus1_1plus2y": str(mixed)})
    return {"generating_function_depths": len(rows), "rows": rows}


def full_law_checks():
    laws = forward_laws(5)
    pair = overlap_functions(laws)
    rows, comparisons = [], 0
    for n, law in enumerate(laws):
        energy = 3 ** n * sum(x*x for x in law)
        if n:
            bound = F(152*n*n + 240*n + 88, 81)
            assert energy <= bound <= F(160, 27)*n*n
        else:
            bound = F(1)
        slopes = [(0, q) for q in range(7)] + [(p, 0) for p in range(1, 7)]
        for p, q in slopes:
            for c in range(-12, 13, 2):
                value = pair(n, (p, q, c))
                assert 0 <= value <= energy
                comparisons += 1
        alias = pair(n, (0, 1, 2 ** (3 ** n)))
        assert alias <= energy
        if n:
            previous = 3 ** (n-1) * sum(x*x for x in laws[n-1])
            assert alias == (5*energy - 3*previous) / 4
        rows.append({"depth": n, "energy": str(energy), "quadratic_bound": str(bound),
                     "energy_decimal_illustration": float(energy)})
    return {"exact_levels": 5, "affine_pair_comparisons": comparisons, "rows": rows}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean")
    ap.add_argument("--threads", type=int, default=16)
    args = ap.parse_args()
    pin = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home() / ".elan/toolchains" / pin / "bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    parent_path = ROOT / "results/syracuse-diagonal/verification.json"
    parent = json.loads(parent_path.read_text())
    assert parent["status"] == "passed"
    for path, expected in parent["sha256"].items():
        assert sha(ROOT / path) == expected, path
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Kernel finite arithmetic and exact Python checks. The all-depth energy bound and "
                       "Lp interpolation are written; Lp uses Tao 1.14. No external Lean replay is claimed.",
              "parent_hashes_authenticated": len(parent["sha256"]),
              "kernel": kernel(lean, args.threads),
              "words": word_checks(), "moments": moment_checks(), "full_laws": full_law_checks()}
    paths = ["lean/SyracuseEnergy.lean", "verify_syracuse_energy.py", "verify_syracuse_collision.py",
             "docs/PROFINITE-ERGODICITY.md", "results/syracuse-diagonal/verification.json",
             "results/syracuse-energy/external-source.json", "results/syracuse-energy/axioms.txt"]
    report["sha256"] = {path: sha(ROOT / path) for path in paths}
    report["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "new_kernel_roots": len(ROOTS),
                      "word_checks": report["words"]["counts"],
                      "moment_depths": report["moments"]["generating_function_depths"],
                      "pair_comparisons": report["full_laws"]["affine_pair_comparisons"]}, indent=2))


if __name__ == "__main__":
    main()
