"""Exact checks of the common-exponent resolvent and a weighted resonance family.

Kernel scope: arithmetic only. The uniform bound for an infinite run
and the infinite-series estimate are written proofs. No full collision
bound, interval convergence certificate, or Collatz proof is asserted.
"""
import argparse
from datetime import datetime, timezone
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

from verify_syracuse_collision import advance

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/syracuse-diagonal"
ROOTS = [
    "diagonal_advance", "geom16_identity", "odd_weight_identity",
    "even_weight_identity", "parity_mass_bound", "two_even_mod_three",
    "two_odd_mod_three", "critical_parity", "critical_budget",
    "exact_power_three", "alternating_identity", "alternating_mod_three",
    "odd_power_factor", "exact_odd_power", "three_power_linear",
]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="syracuse-diagonal-") as tmp:
        env = {"LEAN_PATH": tmp, "PATH": "/usr/bin:/bin"}
        for name in ("SyracuseCollision", "SyracuseDiagonal"):
            source = ROOT / "lean" / (name + ".lean")
            for banned in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
                assert banned not in source.read_text()
            command = [lean, "-j", str(threads), "-o", str(Path(tmp) / (name + ".olean")), str(source)]
            p = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
            assert p.returncode == 0 and not (p.stdout + p.stderr).strip(), p
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import SyracuseDiagonal\n" + "".join(
            f"#print axioms SyracuseDiagonal.{r}\n" for r in ROOTS))
        p = subprocess.run([lean, str(audit)], cwd=tmp, env=env, text=True, capture_output=True)
        assert p.returncode == 0 and not p.stderr, p
        found = re.findall(
            r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", p.stdout, re.M)
        axioms = {name.split(".")[-1]: sorted(a.strip() for a in used.replace("\n", " ").split(",")
                                             if a.strip()) for name, used in found}
        assert set(axioms) == set(ROOTS)
        assert all(set(used) <= ALLOWED for used in axioms.values())
    (OUT / "axioms.txt").write_text(p.stdout)
    return {"version": version, "sequential_builds": 2, "new_roots": len(ROOTS),
            "axioms": axioms, "native_evaluation": False,
            "elapsed_seconds": round(time.monotonic() - start, 3)}


def v3(x):
    assert x != 0
    x, k = abs(x), 0
    while x % 3 == 0:
        x //= 3
        k += 1
    return k


def tilted_forward(levels):
    """Forward law of F_m for gaps with P(a)=3/4^a; all arithmetic exact."""
    laws = [[F(1)]]
    for m in range(1, levels + 1):
        q, period = 3 ** m, 2 * 3 ** (m - 1)
        weights = [F(3 * 4 ** (period - a), 4 ** period - 1) for a in range(1, period + 1)]
        assert sum(weights[::2]) == F(4, 5) and sum(weights[1::2]) == F(1, 5)
        law, half = [F(0)] * q, pow(2, -1, q)
        for x, mass in enumerate(laws[-1]):
            if not mass:
                continue
            y = 3 * x + 1
            for weight in weights:
                y = y * half % q
                law[y] += mass * weight
        assert sum(law) == 1
        assert all((mass > 0) == (x % 3 != 0) for x, mass in enumerate(law))
        assert max(law) <= F(4, 5) ** m
        for x, mass in enumerate(laws[-1]):
            assert sum(law[x::q // 3]) == mass
        laws.append(law)
    assert laws[1] == [F(0), F(1, 5), F(4, 5)]
    return laws


@lru_cache(None)
def diagonal_survival(j, delta, c):
    """Independent backward recursion D^j J_0, including exact infinite gap sums."""
    modulus = 3 ** (j + 1)
    delta, c = delta % modulus, c % modulus
    if (delta + c) % 3:
        return F(0)
    if j == 0:
        return F(1)
    d, sub = (delta + c) // 3, modulus // 3
    period, den = 2 * 3 ** (j - 1), 4 ** (2 * 3 ** (j - 1)) - 1
    return sum((F(3 * 4 ** (period - a), den)
                * diagonal_survival(j - 1, delta % sub, pow(2, a, sub) * d % sub)
                for a in range(1, period + 1)), F(0))


def formula_survival(j, delta, c, laws):
    if delta == 0:
        assert c != 0
        return F(int(j < v3(c)))
    r, v = v3(delta), v3(delta + c)
    if v <= r:
        return F(int(j < v))
    if j < r:
        return F(1)
    m = j - r
    mod = 3 ** m
    target = (-(delta + c) // 3 ** (r + 1)) * pow(delta // 3 ** r, -1, mod) % mod
    return laws[m][target]


def budget(delta, c):
    if delta == 0:
        return v3(c)
    r, v = v3(delta), v3(delta + c)
    if v <= r:
        return v
    return r + 5 if v == r + 1 else r + 1


def green_prefix(n, s):
    p, q, c = s
    return sum((diagonal_survival(j, 2 ** q - 2 ** p, c) for j in range(n)), F(0))


def checks(laws):
    max_j = len(laws) - 1
    pairs = [(0, 0)] + [(0, k) for k in range(1, 9)] + [(k, 0) for k in range(1, 9)]
    counts = {"survival_formula": 0, "finite_green_bound": 0, "bellman_bound": 0}
    for p, q in pairs:
        delta = 2 ** q - 2 ** p
        for c in range(-32, 33, 2):
            if delta == 0 and c == 0:
                continue
            running = F(0)
            for j in range(max_j + 1):
                value = diagonal_survival(j, delta, c)
                assert value == formula_survival(j, delta, c, laws), (p, q, c, j)
                counts["survival_formula"] += 1
                running += value
                assert running <= budget(delta, c)
                counts["finite_green_bound"] += 1
            if (delta + c) % 3:
                assert budget(delta, c) == 0
                continue
            if delta == 0:
                expectation = F(v3(c) - 1)
            else:
                r = v3(delta)
                period = 2 * 3 ** (r + 1)
                d = (delta + c) // 3
                expectation = sum((F(3 * 4 ** (period - a), 4 ** period - 1)
                                   * budget(delta, 2 ** a * d) for a in range(1, period + 1)), F(0))
            assert 1 + expectation <= budget(delta, c)
            counts["bellman_bound"] += 1

    # Initial rotations have a finite deterministic diagonal lifetime.
    rotation_checks = 0
    for e in range(1, 129):
        delta = 4 ** e - 1
        for j in range(max_j + 1):
            assert diagonal_survival(j, delta, 0) == int(j < v3(delta))
            rotation_checks += 1

    # The identity is deliberately excluded from the finite-Green theorem.
    for j in range(max_j + 1):
        assert diagonal_survival(j, 0, 0) == 1

    alias_rows = []
    for n in range(1, 9):
        b = 3 ** n
        alias = advance((0, 2, 0), b + 1, b)
        assert alias == (0, 1, 2 ** b)
        assert v3(2 ** b + 1) == n + 1 and budget(1, 2 ** b) == 1
        for t in range(1, 9):
            child = advance(alias, t + 1, t)
            assert child[:2] == (0, 0) and budget(0, child[2]) == n
        alias_rows.append({"n": n, "diagonal_cost_at_alias": 1,
                           "diagonal_cost_after_next_unequal_pair": n})

    # Exact valuations and finite double counting behind the Lambert series.
    for b in range(1, 512, 2):
        assert v3(2 ** b + 1) == 1 + v3(b)
    cutoff = 511
    direct = sum((F(v3(b), 4 ** b) for b in range(1, cutoff + 1, 2)), F(0))
    double = F(0)
    k = 1
    while 3 ** k <= cutoff:
        double += sum((F(1, 4 ** b) for b in range(3 ** k, cutoff + 1, 2 * 3 ** k)), F(0))
        k += 1
    assert direct == double
    lower = F(3, 4) * sum((F(4 ** (3 ** k), 4 ** (2 * 3 ** k) - 1) for k in (1, 2)), F(0))
    x = F(1, 4 ** (3 ** 3))
    tail = F(3, 4) * x / (1 - x * x) ** 2
    upper = lower + tail
    assert lower < F(3, 4) * direct < upper < F(3, 250)

    # A finite lower bound refutes using G itself as the full supersolution.
    obstruction = sum((F(3, 2 ** (a + b)) * green_prefix(3, advance((0, 2, 0), a, b))
                       for a in range(1, 5) for b in range(1, 5)), F(0))
    assert obstruction == F(67173, 58240) > 1
    return {"levels": max_j, "states": 560, "checks": counts,
            "rotation_survival_checks": rotation_checks, "identity_controls": max_j + 1,
            "reachable_aliases": alias_rows, "odd_power_valuation_checks": 256,
            "lambert_series": {"lower": str(lower), "upper": str(upper), "tail_bound": str(tail),
                               "lower_decimal_illustration": float(lower), "upper_bound_3_over_250": True,
                               "finite_double_count_cutoff": cutoff},
            "full_operator_obstruction": str(obstruction),
            "tilted_max_masses": [str(max(law)) for law in laws]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean")
    ap.add_argument("--threads", type=int, default=16)
    args = ap.parse_args()
    pin = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home() / ".elan/toolchains" / pin / "bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    parent_path = ROOT / "results/syracuse-collision/verification.json"
    parent = json.loads(parent_path.read_text())
    assert parent["status"] == "passed"
    for path, expected in parent["sha256"].items():
        assert sha(ROOT / path) == expected, path
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Kernel arithmetic and exact finite checks only. Infinite diagonal bounds and the "
                       "weighted family bound are written proofs; the full weighted collision estimate is open.",
              "parent_hashes_authenticated": len(parent["sha256"]), "kernel": kernel(lean, args.threads)}
    report["exact"] = checks(tilted_forward(5))
    paths = ["lean/SyracuseDiagonal.lean", "verify_syracuse_diagonal.py", "lean/SyracuseCollision.lean",
             "verify_syracuse_collision.py", "docs/PROFINITE-ERGODICITY.md",
             "results/syracuse-collision/verification.json", "results/syracuse-diagonal/axioms.txt"]
    report["sha256"] = {path: sha(ROOT / path) for path in paths}
    report["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "new_kernel_roots": len(ROOTS),
                      "exact_checks": report["exact"]["checks"],
                      "weighted_family_upper": "3/250",
                      "full_operator_obstruction": report["exact"]["full_operator_obstruction"]}, indent=2))


if __name__ == "__main__":
    main()
