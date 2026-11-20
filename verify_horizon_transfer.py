"""Exact arithmetic checks for the sharp canonical-residue continuation window.

The asymptotic statements are written deductions from Tao's external L1
mixing estimate. The marginal window concerns weighted least representatives;
a further counting argument transfers rare-event bounds to uniform integer
starts. Neither supplies continuation independent of the whole past.
No Collatz convergence theorem is asserted.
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

from verify_syracuse_collision import forward_laws

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/horizon-transfer"
SOURCE = ROOT / "lean/HorizonTransfer.lean"
ROOTS = [
    "odd_lift_properties", "odd_lift_unique", "odd_progression",
    "progression_decomposition", "coprime_powers", "progression_residue_cancel",
    "quotient_remainder_count", "total_variation_numerator", "remainder_quadratic_bound",
    "ones_numerator_identity", "ones_numerator_congruence", "spike_lower_bound",
    "binary_class_partition", "translated_class_cutoff",
]
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in SOURCE.read_text(), token
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="horizon-transfer-") as tmp:
        build = subprocess.run(
            [lean, "-j", str(threads), "-o", str(Path(tmp) / "HorizonTransfer.olean"), str(SOURCE)],
            cwd=ROOT, text=True, capture_output=True)
        assert build.returncode == 0 and not (build.stdout + build.stderr).strip(), build
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import HorizonTransfer\n" + "".join(
            f"#print axioms HorizonTransfer.{name}\n" for name in ROOTS))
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


def odd_lift(q, r):
    return r if r % 2 else r + q


def uniform_tv(prob, modulus):
    # The unlisted uniform atoms are included by the overlap formula.
    assert sum(prob.values()) == 1
    return 1 - sum(min(p, F(1, modulus)) for p in prob.values())


def product_tv(prob, coarse, modulus):
    assert sum(prob.values()) == 1 and sum(coarse) == 1
    return 1 - sum(min(p, coarse[a] / modulus) for (a, _), p in prob.items())


def count_checks():
    rows = 0
    for u in (1, 3, 9, 27):
        for v in (1, 3, 9, 27):
            q = u * v
            for y in range(1, 2*u, 2):
                ys = [y + 2*u*k for k in range(v)]
                assert ys == [x for x in range(1, 2*q, 2) if x % u == y % u]
                assert sorted(x % q for x in ys) == list(range(y % u, q, u))
                for bits in range(11):
                    modulus = 2 ** bits
                    counts = defaultdict(int)
                    for x in ys:
                        counts[((x-1)//2) % modulus] += 1
                    d, r = divmod(v, modulus)
                    assert all(c in (d, d+1) for c in counts.values())
                    assert sum(c == d+1 for c in counts.values()) == r
                    if d:
                        assert len(counts) == modulus
                    tv = uniform_tv({j: F(c, v) for j, c in counts.items()}, modulus)
                    exact = F(r*(modulus-r), modulus*v)
                    assert tv == exact <= F(modulus, 4*v)
                    assert max(abs(F(c, v)-F(1, modulus)) for c in counts.values()) <= F(1, v)
                    rows += 1
    return {"progression_rows": rows, "coarse_moduli": [1, 3, 9, 27],
            "fibre_sizes": [1, 3, 9, 27], "binary_widths": [0, 10]}


def transfer_checks(laws):
    counts = {"joint_transfer": 0, "marginal_transfer": 0,
              "exact_smoothing_error": 0, "single_atom_bounds": 0,
              "spike_lower_bounds": 0}
    examples = []
    for n in range(1, len(laws)):
        q, law = 3 ** n, laws[n]
        assert law[q-1] >= F(1, 2 ** n)
        widths = sorted(set(range(2*n+2)) | {32, 64})
        for m in range(1, n+1):
            u, size, coarse = 3**m, 3**(n-m), laws[m]
            smooth = [coarse[r % u] / size for r in range(q)]
            epsilon = sum(abs(p-s) for p, s in zip(law, smooth)) / 2
            for bits in widths:
                modulus = 2 ** bits
                marginal, joint, sjoint = defaultdict(F), defaultdict(F), defaultdict(F)
                for r, (p, s) in enumerate(zip(law, smooth)):
                    if not (p or s):
                        continue
                    y = odd_lift(q, r)
                    b = ((y-1)//2) % modulus
                    marginal[b] += p
                    joint[(r % u, b)] += p
                    sjoint[(r % u, b)] += s
                rem = size % modulus
                rounding = F(rem*(modulus-rem), modulus*size)
                assert product_tv(sjoint, coarse, modulus) == rounding
                tvj = product_tv(joint, coarse, modulus)
                tv = uniform_tv(marginal, modulus)
                assert tvj <= epsilon + rounding and tv <= tvj
                assert tv <= epsilon + F(modulus, 4*size)
                counts["exact_smoothing_error"] += 1
                counts["joint_transfer"] += 1
                counts["marginal_transfer"] += 1
                for p in marginal.values():
                    assert abs(p-F(1, modulus)) <= epsilon + F(1, size)
                    counts["single_atom_bounds"] += 1
                # A whole coarse cylinder has at most size distinct binary images.
                y0 = odd_lift(u, u-1)
                image = {((y0+2*u*k-1)//2) % modulus for k in range(size)}
                assert len(image) == min(size, modulus)
                event_mass = sum(marginal.get(b, F(0)) for b in image)
                assert event_mass >= coarse[u-1]
                assert tv >= coarse[u-1] - F(size, modulus)
                assert tv >= F(1, 2**m) - F(size, modulus)
                counts["spike_lower_bounds"] += 1
                if n == len(laws)-1 and m in (1, n//2, n) and bits in (4, 8, 10):
                    examples.append({"n": n, "m": m, "L": bits,
                                     "actual_tv": str(tv), "joint_tv": str(tvj),
                                     "mixing_error": str(epsilon), "rounding_error": str(rounding),
                                     "upper_bound": str(epsilon+rounding),
                                     "actual_tv_decimal_illustration": float(tv)})
    return {"exact_levels": len(laws)-1, "counts": counts, "examples": examples}


def threshold_certificates():
    rows = []
    for k in range(1, 65):
        m = 1
        while 3**m < k * 2**(m+1):
            m += 1
        lower = F(1, 2**m) - F(k, 3**m)
        assert lower >= F(1, 2**(m+1)) > 0
        rows.append({"K": k, "m": m, "uniform_lower_tv": str(F(1, 2**(m+1)))})
    return rows


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def integer_transfer_checks(laws):
    cases, rows = 0, []
    grouped = defaultdict(int)
    for s in range(2, 15):
        length = max(1, s//2)
        bad = 0
        for start in range(1, 2**s, 2):
            orbit = [start]
            for _ in range(s+length):
                orbit.append(shortcut(orbit[-1]))
            times = [i for i in range(s) if orbit[i] % 2]
            n, t = len(times)-1, times[-1]
            modulus, classes = 2**(t+1), 2**(s-t-1)
            base, k = start % modulus, start // modulus
            assert 0 < base < modulus and k < classes
            assert classes * modulus == 2**s
            assert classes * 2**t == 2**(s-1)
            canonical = base
            for _ in range(t):
                canonical = shortcut(canonical)
            assert canonical % 2 and canonical < 2 * 3**n
            assert orbit[t] == canonical + 2 * 3**n * k
            ones = sum(x % 2 for x in orbit[s:s+length])
            is_bad = 2*abs(2*ones-length) > length
            bad += is_bad
            if s <= 8 and n < len(laws):
                grouped[(s, n, t, k)] += is_bad
            cases += 1
        rows.append({"s": s, "L": length, "odd_starts": 2**(s-1),
                     "deviation_above_one_quarter": bad})
    positive = 0
    for (s, n, t, k), bad_count in grouped.items():
        length, prob = max(1, s//2), F(0)
        q = 3**n
        for r, mass in enumerate(laws[n]):
            if not mass:
                continue
            x = odd_lift(q, r) + 2*q*k
            for _ in range(s-t):
                x = shortcut(x)
            ones = 0
            for _ in range(length):
                ones += x % 2
                x = shortcut(x)
            if 2*abs(2*ones-length) > length:
                prob += mass
        # Drop the restrictions A=t and "last odd before s" in the complete word law.
        assert F(bad_count, 2**t) <= prob
        positive += bad_count > 0
    return {"actual_integer_class_checks": cases, "rare_event_counting_checks": len(grouped),
            "nonzero_rare_event_counts": positive, "rows": rows,
            "scope": "Finite integer identities and event-count comparisons, not an asymptotic certificate."}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean")
    ap.add_argument("--threads", type=int, default=16)
    args = ap.parse_args()
    pin = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home() / ".elan/toolchains" / pin / "bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    parent = json.loads((ROOT / "results/syracuse-energy/verification.json").read_text())
    assert parent["status"] == "passed"
    for path, expected in parent["sha256"].items():
        assert sha(ROOT / path) == expected, path
    laws = forward_laws(6)
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Kernel finite arithmetic and exact finite Python checks. The asymptotic "
                       "continuation window and rare-event bound for uniform integers are written "
                       "and use Tao 1.14; no Tao 1.17 input is needed.",
              "parent_hashes_authenticated": len(parent["sha256"]),
              "kernel": kernel(lean, args.threads), "counts": count_checks(),
              "transfer": transfer_checks(laws),
              "threshold_certificates": threshold_certificates(),
              "integers": integer_transfer_checks(laws)}
    paths = ["lean/HorizonTransfer.lean", "verify_horizon_transfer.py",
             "lean/ProfiniteErgodicity.lean", "verify_syracuse_collision.py",
             "docs/PROFINITE-ERGODICITY.md", "results/syracuse-energy/verification.json",
             "results/horizon-transfer/axioms.txt"]
    report["sha256"] = {path: sha(ROOT / path) for path in paths}
    report["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "new_kernel_roots": len(ROOTS),
                      "progression_rows": report["counts"]["progression_rows"],
                      "transfer_checks": report["transfer"]["counts"],
                      "explicit_threshold_certificates": len(report["threshold_certificates"]),
                      "integer_class_checks": report["integers"]["actual_integer_class_checks"],
                      "integer_rare_event_checks": report["integers"]["rare_event_counting_checks"]}, indent=2))


if __name__ == "__main__":
    main()
