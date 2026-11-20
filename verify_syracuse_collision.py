"""Kernel arithmetic and independent finite checks of the affine-pair recurrence.

No finite computation below establishes a uniform collision bound, an
asymptotic mixing estimate, or the Collatz conjecture. The recurrence and
the unbounded-family consequence are written arguments in the linked note.
"""
import argparse
from collections import defaultdict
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

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/syracuse-collision"
SOURCE = ROOT / "lean/SyracuseCollision.lean"
ROOTS = [
    "power_two_even", "exponent_margin", "advance_normalized", "advance_even",
    "power_split", "advance_coefficients", "normalized_cancellation",
    "advance_identity_predecessor", "advance_separated", "reach_separated",
    "rotation_separated", "rotation_never_identity", "alias_separated",
    "alias_congruence", "cube_lift", "power_three_minus_one", "rotation_alias_step",
    "rotation_reaches_alias", "reachable_alias_congruence",
]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in SOURCE.read_text(), token
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="syracuse-collision-") as tmp:
        build = subprocess.run(
            [lean, "-j", str(threads), "-o", str(Path(tmp) / "SyracuseCollision.olean"),
             str(SOURCE)], cwd=ROOT, text=True, capture_output=True)
        assert build.returncode == 0 and not (build.stdout + build.stderr).strip(), build
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import SyracuseCollision\n" + "".join(
            f"#print axioms SyracuseCollision.{name}\n" for name in ROOTS))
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


def forward_laws(levels):
    """Independent forward push, unlike the earlier inverse-branch verifier.

    At level n, the geometric exponents can be summed exactly modulo
    their period P=ord_(3^n)(2), with weights 2^(P-a)/(2^P-1).
    """
    laws = [[F(1)]]
    for n in range(1, levels + 1):
        q, period = 3 ** n, 2 * 3 ** (n - 1)
        weights = [F(2 ** (period - a), 2 ** period - 1) for a in range(1, period + 1)]
        law = [F(0)] * q
        for x, mass in enumerate(laws[-1]):
            if not mass:
                continue
            y = (3 * x + 1) % q
            for weight in weights:
                y = y * pow(2, -1, q) % q
                law[y] += mass * weight
        assert sum(law) == 1
        assert all((mass > 0) == (x % 3 != 0) for x, mass in enumerate(law))
        for x in range(q // 3):
            assert sum(law[x::q // 3]) == laws[-1][x]
        laws.append(law)
    assert laws[1] == [F(0), F(1, 3), F(2, 3)]
    assert laws[2] == [F(x, 63) for x in (0, 8, 16, 0, 11, 4, 0, 2, 22)]
    return laws


def separated(s):
    p, q, c = s
    return min(p, q) == 0 and c % 2 == 0 and s != (0, 0, 0)


def compatible(s):
    p, q, c = s
    return (2 ** q + c - 2 ** p) % 3 == 0


def advance(s, a, b):
    p, q, c = s
    numerator = 2 ** q + c - 2 ** p
    assert numerator % 3 == 0 and a >= 1 and b >= 1
    h = min(p + a, q + b)
    assert a + b > h
    return p + a - h, q + b - h, 2 ** (a + b - h) * (numerator // 3)


def overlap_functions(laws):
    @lru_cache(None)
    def affine(n, alpha, beta):
        q = 3 ** n
        return q * sum(mass * laws[n][(alpha * x + beta) % q]
                       for x, mass in enumerate(laws[n]) if mass)

    def pair(n, s):
        p, q, c = s
        mod = 3 ** (n + 1)
        inv = pow(pow(2, p, mod), -1, mod)
        alpha, tau = pow(2, q, mod) * inv % mod, c * inv % mod
        if (alpha + tau - 1) % 3:
            return F(0)
        return affine(n, alpha % (mod // 3), ((alpha + tau - 1) // 3) % (mod // 3))

    return pair


def finite_checks(laws):
    pair = overlap_functions(laws)
    energy = [3 ** n * sum(m * m for m in law) for n, law in enumerate(laws)]
    recurrence_rows, alias_rows, reachable_rows = [], [], []
    coefficient_checks = 0
    for n in range(1, min(4, len(laws) - 1) + 1):
        period = 2 * 3 ** (n - 1)
        states = [(0, 0, 0), (0, 2, 0), (0, 1, -1)]
        if n <= 3:
            states += [(0, 2 * e, 0) for e in (2, 3, 4)]
            states += [(0, 1, 3 ** (n + 1) - 1), (1, 0, 2), (0, 0, 6), (0, 1, 0)]
        for s in states:
            if not compatible(s):
                assert pair(n, s) == 0
                continue
            total = F(0)
            for a in range(1, period + 1):
                for b in range(1, period + 1):
                    child = advance(s, a, b)
                    total += 2 ** (2 * period - a - b) * pair(n - 1, child)
                    if separated(s):
                        assert separated(child)
                    # Independent substitution into both real rational branches.
                    p, q, c = s
                    h = min(p + a, q + b)
                    u, v = 7, -5
                    parent_residual = (2 ** p * (1 + F(3 * v, 2 ** b))
                                       - 2 ** q * (1 + F(3 * u, 2 ** a)) - c)
                    cp, cq, cc = child
                    child_residual = 2 ** cp * v - 2 ** cq * u - cc
                    assert parent_residual == F(3 * 2 ** h, 2 ** (a + b)) * child_residual
                    coefficient_checks += 1
            rhs = 3 * total / (2 ** period - 1) ** 2
            assert rhs == pair(n, s), (n, s)
            recurrence_rows.append({"level": n, "state": s, "overlap": str(rhs)})
    for n in range(1, len(laws)):
        alias, resonant = (0, 1, 3 ** (n + 1) - 1), (0, 1, -1)
        assert separated(alias)
        value = pair(n, alias)
        assert value == pair(n, resonant)
        assert value == (5 * energy[n] - 3 * energy[n - 1]) / 4
        assert value >= energy[n - 1] / 2
        alias_rows.append({"level": n, "state": alias, "overlap": str(value),
                           "lower_bound": str(energy[n - 1] / 2)})
        b = 3 ** n
        child = advance((0, 2, 0), b + 1, b)
        assert child == (0, 1, 2 ** b) and separated(child)
        assert (child[2] + 1) % (3 ** (n + 1)) == 0
        assert pair(n, child) == value
        entry_weight = F(3, 2 ** (2 * b + 1))
        if n + 1 < len(laws):
            assert entry_weight * value <= pair(n + 1, (0, 2, 0))
        reachable_rows.append({"level": n, "branch_a": b + 1, "branch_b": b,
                               "offset_bit_length": child[2].bit_length(),
                               "overlap": str(value), "entry_weight": str(entry_weight)})
    for n in range(129):
        mod = 3 ** (n + 1)
        assert pow(2, 3 ** n, mod) == mod - 1

    # No asymptotic claim: an exhaustive truncated tree supplies only lower bounds.
    tree_rows, tree_edges = [], 0
    for e in (1, 2, 3):
        frontier = {(0, 2 * e, 0): F(1)}
        for depth in range(1, 6):
            nxt = defaultdict(F)
            for s, mass in frontier.items():
                assert separated(s) and compatible(s)
                for a in range(1, 5):
                    for b in range(1, 5):
                        child = advance(s, a, b)
                        assert separated(child)
                        tree_edges += 1
                        if compatible(child):
                            nxt[child] += mass * F(3, 2 ** (a + b))
            frontier = dict(nxt)
            lower = sum(frontier.values(), F(0))
            assert lower <= pair(depth, (0, 2 * e, 0))
            tree_rows.append({"rotation": e, "depth": depth, "states": len(frontier),
                              "truncated_lower_bound": str(lower)})

    # The rotation x -> 4x+1 is a single cycle at each finite level.
    shell_rows = []
    for n in range(1, min(4, len(laws) - 1) + 1):
        q, position, orbit = 3 ** n, 0, []
        for _ in range(q):
            orbit.append(position)
            position = (4 * position + 1) % q
        assert position == 0 and len(set(orbit)) == q
        rho = [q * laws[n][x] for x in orbit]
        correlations = [sum(rho[i] * rho[(i + d) % q] for i in range(q)) / q
                        for d in range(q)]
        for k in range(n):
            shell = [d for d in range(q) if d % (3 ** k) == 0 and d % (3 ** (k + 1))]
            mean = sum((correlations[d] for d in shell), F(0)) / len(shell)
            assert mean == (3 * energy[k] - energy[k + 1]) / 2
            shell_rows.append({"level": n, "valuation": k, "mean": str(mean)})
    return {"law_levels": len(laws) - 1, "exact_recurrences": recurrence_rows,
            "branch_substitution_checks": coefficient_checks, "alias_checks": alias_rows,
            "reachable_aliases": reachable_rows, "power_lift_modular_checks": 129,
            "truncated_tree_edges": tree_edges, "truncated_trees": tree_rows,
            "rotation_shell_means": shell_rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean")
    parser.add_argument("--threads", type=int, default=16)
    args = parser.parse_args()
    pin = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home() / ".elan/toolchains" / pin / "bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    parent = json.loads((ROOT / "results/profinite-ergodicity/verification.json").read_text())
    assert parent["status"] == "passed"
    assert digest(ROOT / "verify_profinite_ergodicity.py") == parent["script_sha256"]
    assert digest(ROOT / parent["lean"]["source"]) == parent["lean"]["source_sha256"]
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Kernel: normalized pair arithmetic only. Python: exact finite rational identities. "
                       "The written pair recurrence and unbounded-family consequence are not kernel proofs. "
                       "No uniform collision bound is established.",
              "parent_verified_at_utc": parent["verified_at_utc"], "kernel": kernel(lean, args.threads)}
    report["finite"] = finite_checks(forward_laws(5))
    paths = ["lean/SyracuseCollision.lean", "verify_syracuse_collision.py",
             "docs/PROFINITE-ERGODICITY.md", "lean/ProfiniteErgodicity.lean",
             "verify_profinite_ergodicity.py", "results/profinite-ergodicity/verification.json",
             "results/syracuse-collision/axioms.txt"]
    report["sha256"] = {path: digest(ROOT / path) for path in paths}
    report["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "kernel_roots": len(ROOTS),
                      "exact_recurrences": len(report["finite"]["exact_recurrences"]),
                      "branch_substitution_checks": report["finite"]["branch_substitution_checks"],
                      "truncated_tree_edges": report["finite"]["truncated_tree_edges"],
                      "record": str(OUT / "verification.json")}, indent=2))


if __name__ == "__main__":
    main()
