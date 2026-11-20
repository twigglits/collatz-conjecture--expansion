#!/usr/bin/env python3
"""Replay the finite coefficient-stopping certificate and its arithmetic.

The universal bounded-horizon statement is a Lean theorem with two native
finite certificates. Python independently checks the same finite interval,
using first actual descent as its stopping condition. The asymptotic
conditioning result in the note remains written mathematics.
"""
import argparse
from bisect import bisect_left
from collections import Counter
from datetime import datetime, timezone
from decimal import Decimal, localcontext
import hashlib
import json
from math import comb
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/coefficient-stopping"
SOURCE = ROOT / "lean/CoefficientStopping.lean"
HORIZON = 19456
CUTOFF = 13814799
FUEL = 1024
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
NATIVE = {"cutoff_19456", "small_13814799"}
DERIVED = {"CST_through_19456", "survivors_through_19456"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def integer_sha(n):
    return hashlib.sha256(n.to_bytes((n.bit_length()+7)//8, "big")).hexdigest()


def authenticate():
    path = ROOT / "results/conditional-fourier/verification.json"
    p = json.loads(path.read_text())
    assert p["status"] == "passed"
    for name, digest in p["sha256"].items():
        assert sha(ROOT/name) == digest, name
    return p


def lean_check(lean, threads, cache):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    text = SOURCE.read_text()
    for token in ("sorry", "admit", "axiom ", "unsafe "):
        assert token not in text
    roots = re.findall(r"^theorem (\w+)", text, re.M)
    assert len(roots) == len(set(roots))
    tmp = tempfile.TemporaryDirectory(prefix="coefficient-stopping-") if cache is None else None
    folder = Path(tmp.name if tmp else cache)
    folder.mkdir(parents=True, exist_ok=True)
    receipt = folder/"coefficient-build-receipt.json"
    env = dict(os.environ, LEAN_PATH=str(folder))
    inputs = {"CollatzAffine.lean": sha(ROOT/"CollatzAffine.lean"),
              "lean/CoefficientStopping.lean": sha(SOURCE)}
    started = time.monotonic()
    reused = False
    if receipt.exists():
        previous = json.loads(receipt.read_text())
        assert previous["version"] == version and previous["inputs"] == inputs
        for name, digest in previous["objects"].items():
            assert sha(folder/name) == digest, name
        reused = True
    else:
        logs = {}
        for name, source in (("CollatzAffine", ROOT/"CollatzAffine.lean"),
                             ("CoefficientStopping", SOURCE)):
            p = subprocess.run([lean, "-j", str(threads), "-o", str(folder/(name+".olean")),
                                str(source)], cwd=ROOT, env=env, text=True, capture_output=True)
            assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
            assert "warning:" not in p.stdout and "error:" not in p.stdout, p.stdout
            logs[name] = p.stdout
        receipt.write_text(json.dumps({"version": version, "inputs": inputs,
            "objects": {name+".olean": sha(folder/(name+".olean"))
                        for name in ("CollatzAffine", "CoefficientStopping")},
            "successful_sequential_builds": list(logs)}, indent=2)+"\n")
    audit = folder/"CoefficientAudit.lean"
    audit.write_text("import CoefficientStopping\n"+"".join(
        f"#print axioms CoefficientStopping.{name}\n" for name in roots))
    p = subprocess.run([lean, str(audit)], cwd=folder, env=env, text=True, capture_output=True)
    assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                       p.stdout, re.M)
    axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                         if a.strip()) for name, raw in found}
    assert set(axioms) == set(roots)
    for name, used in axioms.items():
        extras = set(used)-ALLOWED
        if name in NATIVE | DERIVED:
            assert extras and all("native_decide" in a or "Lean.ofReduceBool" in a for a in extras), (name, used)
        else:
            assert not extras, (name, used)
    (OUT/"axioms.txt").write_text(p.stdout)
    result = {"version": version, "roots": len(roots),
              "kernel_only_roots": len(roots)-len(NATIVE | DERIVED),
              "native_certificate_roots": sorted(NATIVE), "derived_native_roots": sorted(DERIVED),
              "axioms": axioms, "authenticated_build_reuse": reused,
              "build_receipt": json.loads(receipt.read_text()),
              "elapsed_seconds": round(time.monotonic()-started, 3)}
    if tmp:
        tmp.cleanup()
    return result


def cutoff_replay():
    """Independent binary searches in a table of powers, not the Lean sweep."""
    p3 = [1]
    while p3[-1] < 1 << HORIZON:
        p3.append(p3[-1]*3)
    best = 0
    records = []
    for t in range(1, HORIZON+1):
        p = 1 << t
        j = bisect_left(p3, p)-1
        q = p3[j]
        assert q < p <= 3*q
        bound = j*q//(3*(p-q))
        assert j*q < 3*(CUTOFF+1)*(p-q)
        if bound > best:
            best = bound
            records.append({"time": t, "odd_count": j, "cutoff": bound})
    assert best == CUTOFF
    # Check monotonic reduction to the largest eligible exponent separately.
    pairs = 0
    for t in range(1, 257):
        p = 1 << t
        j = bisect_left(p3, p)-1
        upper = j*p3[j]//(3*(p-p3[j]))
        for a in range(j+1):
            assert a*p3[a]//(3*(p-p3[a])) <= upper
            pairs += 1
    return {"time_rows": HORIZON, "monotonicity_pairs": pairs,
            "maximum_cutoff": best, "record_rows": records,
            "scope": "Exact finite power comparisons, not an all-horizon CST claim."}


def actual_descent_replay():
    """Stop on actual descent; detect any earlier coefficient drop explicitly."""
    start_time = time.monotonic()
    p3 = [3**j for j in range(FUEL+1)]
    p2 = [1 << t for t in range(FUEL+1)]
    histogram = Counter()
    steps = 0
    max_time = (0, 0)
    for n in range(2, CUTOFF+1):
        x, j, t = n, 0, 0
        while x >= n:
            assert t < FUEL, ("fuel exhausted", n, t)
            if x & 1:
                x = (3*x+1)//2
                j += 1
            else:
                x //= 2
            t += 1
            # Failure here would be a genuine counterexample to the finite
            # equivalence, even if the trajectory later descended.
            if x >= n:
                assert p3[j] >= p2[t], ("early coefficient drop", n, t, j, x)
        assert p3[j] < p2[t], ("descent with noncontracting slope", n, t, j)
        histogram[t, j] += 1
        steps += t
        if t > max_time[0]:
            max_time = (t, n)
        if n % 2000000 == 0:
            print(f"Python first-descent replay: checked through {n:,}", flush=True)
    assert sum(histogram.values()) == CUTOFF-1
    return {"starts": CUTOFF-1, "inclusive_range": [2, CUTOFF],
            "shortcut_steps": steps, "max_first_descent": max_time[0],
            "first_start_attaining_max": max_time[1], "fuel_limit": FUEL,
            "coefficient_actual_disagreements": 0,
            "histogram": [{"time": t, "odd_count": j, "count": count}
                          for (t, j), count in sorted(histogram.items())],
            "elapsed_seconds": round(time.monotonic()-start_time, 3)}


def word_and_law_checks(parent):
    # Check the prefix numerator bound directly on every canonical word
    # through length 16, independently of its Lean induction.
    cases, crossing, failures = 0, 0, []
    for n in range(1, 1 << 16):
        x, j, B, p, q = n, 0, 0, 1, 1
        for t in range(1, 17):
            if x & 1:
                x = (3*x+1)//2
                B = 3*B+p
                q *= 3
                j += 1
            else:
                x //= 2
            p *= 2
            assert p*x == q*n+B
            assert 3*B <= j*q
            cases += 1
            if q < p:
                crossing += 1
                if x >= n:
                    assert 3*(p-q)*n <= j*q
                    failures.append((n, t))
                break
    assert failures == [(1, 2)]
    # The word DP is independent of the actual-integer census retained in
    # the previous record. New finite equivalence now justifies their match.
    dp = {0: 1}
    p3 = [3**j for j in range(257)]
    rows = []
    expected = {r["s"]: r["actual_survivors"] for r in parent["binary_survivors"]["rows"]}
    for t in range(1, 257):
        nxt = Counter()
        for j, v in dp.items():
            for a in (j, j+1):
                if p3[a] >= 1 << t:
                    nxt[a] += v
        dp = nxt
        total = sum(dp.values())
        j0 = bisect_left(p3, 1 << t)
        # Rotation at a minimum partial sum supplies the lower count;
        # endpoint odd count supplies the upper count.
        assert comb(t, j0) <= t*total
        assert total <= sum(comb(t, j) for j in range(j0, t+1))
        if t in expected:
            assert total == expected[t]
        if t in expected or t in (32, 64, 128, 256):
            rows.append({"time": t, "coefficient_surviving_words": total})
    return {"direct_prefix_cases": cases, "first_crossings": crossing,
            "excluded_start_one_failure": failures,
            "dp_depth": 256, "earlier_census_comparisons": len(expected), "rows": rows}


def density_bound():
    p = 1 << HORIZON
    j, q = 0, 1
    while q < p:
        q *= 3
        j += 1
    c = comb(HORIZON, j)
    tail = c
    for a in range(j, HORIZON):
        c = c*(HORIZON-a)//(a+1)
        tail += c
    D, scaled = 0, tail
    while 10*scaled < p:
        D, scaled = D+1, 10*scaled
    assert D == 295 and 10**D*tail < p <= 10**(D+1)*tail
    with localcontext() as ctx:
        ctx.prec = 30
        illustration = str(Decimal(tail)/Decimal(p))
    return {"horizon": HORIZON, "minimum_endpoint_odd_count": j,
            "binomial_tail_numerator_sha256": integer_sha(tail),
            "denominator_power_of_two": HORIZON,
            "strict_upper_power_of_ten": -D, "decimal_illustration": illustration,
            "scope": "Written periodic-density deduction from the finite Lean theorem; "
                     "exact Python binomial sum. Positive density bound is not zero."}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default=str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"))
    p.add_argument("--threads", type=int, default=16)
    p.add_argument("--cache", type=Path, help="Authenticate and reuse successful build objects.")
    args = p.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    parent = authenticate()
    kernel = lean_check(args.lean, args.threads, args.cache)
    print("Lean theorem and native-certificate audit passed", flush=True)
    cutoffs = cutoff_replay()
    actual = actual_descent_replay()
    words = word_and_law_checks(parent)
    density = density_bound()
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Every positive start above one: actual and coefficient survival agree "
                       "through 19,456 shortcut steps. Generic Lean soundness plus two native "
                       "finite certificates; independently replayed in Python. No eventual-drop theorem.",
              "kernel_and_native": kernel, "cutoff_replay": cutoffs,
              "independent_python": actual, "word_checks": words, "density_bound": density,
              "parent_hashes_authenticated": len(parent["sha256"]),
              "asymptotic_scope": "The all-horizon conditioning comparison and the polynomial "
                                  "cutoff implication of the local logarithm theorem are written, "
                                  "not checked by the finite certificate.",
              "verified_at_utc": datetime.now(timezone.utc).isoformat()}
    paths = ["CollatzAffine.lean", "lean/CoefficientStopping.lean", "verify_coefficient_stopping.py",
             "docs/COEFFICIENT-STOPPING.md", "docs/EXPLICIT-LOG-GAP.md",
             "results/coefficient-stopping/axioms.txt", "results/conditional-fourier/verification.json"]
    report["sha256"] = {name: sha(ROOT/name) for name in paths}
    (OUT/"verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": "passed", "horizon": HORIZON,
                      "python_starts": actual["starts"], "python_steps": actual["shortcut_steps"],
                      "max_first_descent": actual["max_first_descent"],
                      "density_upper": "10^-295", "collatz": "unresolved"}, indent=2))


if __name__ == "__main__":
    main()
