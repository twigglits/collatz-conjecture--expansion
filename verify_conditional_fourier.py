"""Verify finite arithmetic and exact certificates for the Fourier obstruction.

Probability, geometric series, and complex analysis remain written proofs.
No decision uses floating-point Fourier sums or assumes Collatz convergence.
The separate binary survivor census is finite evidence, not an asymptotic law.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as F
from itertools import combinations_with_replacement, groupby
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from verify_integer_horizon_transition import authenticate, parity_code, sha, shortcut, uniform_distance


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/conditional-fourier"
SOURCE = ROOT / "lean/ConditionalFourier.lean"
ROOTS = ["tail_factor_cross", "falling_ratio", "total_ge_length", "numerator_baseline",
         "phase_congruence", "endpoint_not_below", "small_excess_denominator",
         "baseline_tail", "probability_margin"]
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in SOURCE.read_text(), token
    started = time.monotonic()
    builds = []
    with tempfile.TemporaryDirectory(prefix="conditional-fourier-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in ("SyracuseEnergy", "ConditionalFourier"):
            p = subprocess.run([lean, "-j", str(threads), "-o",
                                str(Path(tmp)/(name+".olean")), str(ROOT/"lean"/(name+".lean"))],
                               env=env, cwd=ROOT, text=True, capture_output=True)
            assert p.returncode == 0 and not (p.stdout+p.stderr).strip(), p
            builds.append(name)
        audit = Path(tmp)/"Audit.lean"
        audit.write_text("import ConditionalFourier\n"+"".join(
            f"#print axioms ConditionalFourier.{name}\n" for name in ROOTS))
        p = subprocess.run([lean, str(audit)], env=env, cwd=tmp, text=True, capture_output=True)
        assert p.returncode == 0 and not p.stderr, p
        found = re.findall(
            r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            p.stdout, re.M)
        axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                             if a.strip()) for name, raw in found}
        assert set(axioms) == set(ROOTS)
        assert all(set(used) <= {"propext", "Quot.sound", "Classical.choice"}
                   for used in axioms.values())
    (OUT/"axioms.txt").write_text(p.stdout)
    return {"version": version, "sequential_builds": builds, "new_roots": len(ROOTS),
            "axioms": axioms, "native_evaluation": False,
            "elapsed_seconds": round(time.monotonic()-started, 3)}


def falling(a, r):
    return math.prod(a-j for j in range(r)) if r <= a else 0


def tail_checks():
    ratios = 0
    for n in range(2, 65):
        for k in range(33):
            D = n+k-1
            for r in range(k+2):
                fk, fd = falling(k, r), falling(D, r)
                assert fk*D**r <= fd*k**r
                probability = F(math.comb(n+k-r-1, k-r), math.comb(n+k-1, k)) if r <= k else F(0)
                assert probability == F(fk, fd)
                assert probability <= F(k, D)**r
                ratios += 1
    return {"falling_ratio_and_tail_count_checks": ratios}


def coeff(n, k):
    """Coefficient of z^k in (1-z)^(-n), including n=0."""
    return math.comb(n+k-1, k) if n else int(k == 0)


def prefix_moment_sum(n, k, j):
    # Independent coefficient extraction for (1-2z)^(-j)(1-z)^(-(n-j)).
    return 2**j*sum(coeff(j, r)*2**r*coeff(n-j, k-r) for r in range(k+1))


def positions_to_gaps(n, positions):
    extras = Counter(positions)
    return tuple(1+extras[i] for i in range(1, n+1))


def fast_numerator(n, positions, p2, p3):
    """Sum geometric segments between excess positions; no gap-by-gap loop."""
    previous, extra, B, good = 0, 0, 0, True
    for pos, group in groupby(positions):
        B += p2[previous+extra]*p3[n-pos]*(p3[pos-previous]-p2[pos-previous])
        extra += sum(1 for _ in group)
        previous = pos
        good = good and p2[pos+extra] <= p3[pos]
    B += p2[previous+extra]*(p3[n-previous]-p2[n-previous])
    return B, good


def small_compositions():
    counts = Counter()
    for n in range(2, 11):
        for k in range(7):
            t, W = n+k, math.comb(n+k-1, k)
            p2, p3 = [2**j for j in range(t+2)], [3**j for j in range(n+1)]
            moments = [0]*(n+1)
            pair_counts = Counter()
            sumB, good_count = 0, 0
            for positions in combinations_with_replacement(range(1, n+1), k):
                w = positions_to_gaps(n, positions)
                total, B, good = 0, 0, True
                moments[0] += 1
                for j, a in enumerate(w, 1):
                    B = 3*B+2**total
                    total += a
                    good = good and 2**total <= 3**j
                    moments[j] += 2**total
                fast_B, fast_good = fast_numerator(n, positions, p2, p3)
                assert (B, good) == (fast_B, fast_good)
                assert B+2**n >= 3**n and total == t
                pair_counts[w[0]-1, w[1]-1] += 1
                sumB += B
                good_count += good
                counts["enumerated_weak_compositions"] += 1
            assert sum(pair_counts.values()) == W
            assert moments == [prefix_moment_sum(n, k, j) for j in range(n+1)]
            assert F(sumB, 3**n) == sum(F(moments[j], 3**(j+1)) for j in range(n))
            counts["generating_function_moment_groups"] += 1
            for h1 in range(k+1):
                for h2 in range(k-h1+1):
                    actual = sum(c for (r1, r2), c in pair_counts.items() if r1 >= h1 and r2 >= h2)
                    expected = coeff(n, k-h1-h2)
                    assert actual == expected
                    assert F(actual, W) <= F(k, n+k-1)**(h1+h2)
                    counts["enumerated_joint_tail_identities"] += 1
            if k < n-1:
                rho = F(2*(n-1), 3*(n-k-1))
                for j in range(n+1):
                    assert F(moments[j], W*3**j) <= rho**j
                    counts["prefix_exponential_moment_bounds"] += 1
            if 3*k < n-1:
                d = n-3*k-1
                assert F(sumB, W*3**n) <= 1+F(2*k, d)
                assert F(W-good_count, W) <= F(18*k, d)+9*F(2, 3)**(n+1)
                counts["mean_and_path_failure_bounds"] += 1
    return dict(counts)


def family_certificates():
    rows, counts = [], Counter()
    p_lower, e_upper = F(54034, 64000), F(1274, 64000)
    assert 5*7*e_upper < p_lower
    for n, k in ((16, 0), (129, 1), (257, 2), (513, 2)):
        t, q, W = n+k, 3**n, math.comb(n+k-1, k)
        p2, p3 = [2**j for j in range(t+2)], [3**j for j in range(n+1)]
        modulus, inv = 2**(t+1), pow(q, -1, 2**(t+1))
        frequency, d = 2**t % q, n-3*k-1
        assert math.gcd(frequency, q) == 1 and 128*k <= n-1
        sumB = sumabs = sum_good_abs = good_count = word_count = 0
        for i, positions in enumerate(combinations_with_replacement(range(1, n+1), k)):
            B, good = fast_numerator(n, positions, p2, p3)
            base = (2**t-B)*inv % modulus
            y, rem = divmod(q*base+B, 2**t)
            assert rem == 0 and base & 1 and y & 1 and 0 < y < 2*q
            assert (frequency*(y % q)) % q == B % q
            word_count += 1
            sumB += B
            sumabs += abs(B-q)
            good_count += good
            sum_good_abs += good*abs(B-q)
            counts["exact_word_phase_and_affine_checks"] += 1
            if i < 32 or i % max(1, W//128) == 0:
                w = positions_to_gaps(n, positions)
                direct_B, A, direct_good = 0, 0, True
                for j, a in enumerate(w, 1):
                    direct_B = 3*direct_B+2**A
                    A += a
                    direct_good = direct_good and 2**A <= 3**j
                assert (direct_B, direct_good) == (B, good)
                for shift in (0, 1, 7):
                    start = base+modulus*shift
                    x = start
                    for a in w:
                        z = 3*x+1
                        actual_a = (z & -z).bit_length()-1
                        assert actual_a == a
                        for _ in range(a):
                            z //= 2
                            if good:
                                assert z >= start
                            counts["direct_shortcut_steps"] += 1
                        x = z
                    assert x == y+2*q*shift
                    counts["translated_actual_word_replays"] += 1
        assert word_count == W
        assert F(sumB, q) == sum(F(prefix_moment_sum(n, k, j), 3**(j+1)) for j in range(n))
        mean_abs = F(sumabs, W*q)
        bad_probability = F(W-good_count, W)
        assert F(sumB, W*q) <= 1+F(2*k, d)
        assert mean_abs <= F(2*k, d)+2*F(2, 3)**n < e_upper
        assert bad_probability <= F(18*k, d)+9*F(2, 3)**(n+1)
        assert F(good_count, W) > p_lower
        direct_lower = 1-7*F(sum_good_abs, good_count*q)
        indirect_lower = 1-7*mean_abs/F(good_count, W)
        assert direct_lower >= indirect_lower > F(22558, 27017) > F(4, 5)
        rows.append({"n": n, "excess_k": k, "total_t": t, "words": W,
                     "coefficient_surviving_words": good_count,
                     "surviving_fraction_exact": str(F(good_count, W)),
                     "mean_abs_real_offset_exact": str(mean_abs),
                     "conditional_mean_abs_exact": str(F(sum_good_abs, good_count*q)),
                     "fourier_modulus_lower_exact": str(direct_lower),
                     "fourier_modulus_lower_decimal_illustration": float(direct_lower)})
    for k in range(1, 129):
        assert math.comb(129*k, k) >= 129**k
        counts["exponential_family_count_comparisons"] += 1
    return {"counts": dict(counts), "rows": rows,
            "scope": "Exact rational phase-error certificates; no numerical complex decision."}


def binary_survivor_census(heights):
    rows, counts = [], Counter()
    dp = Counter({0: 1})
    dp_totals = {}
    for s in range(1, max(heights)+1):
        next_dp = Counter()
        for j, c in dp.items():
            for bit in (0, 1):
                if 3**(j+bit) >= 2**s:
                    next_dp[j+bit] += c
        dp = next_dp
        dp_totals[s] = sum(dp.values())
    started = time.monotonic()
    for s in heights:
        endpoints = Counter()
        coefficient_count = 0
        for start in range(3, 2**s, 2):
            x, p3, p2, coefficient_good = start, 1, 1, True
            for _ in range(s):
                if x & 1:
                    p3 *= 3
                p2 *= 2
                x = shortcut(x)
                coefficient_good = coefficient_good and p3 >= p2
                if x < start:
                    assert not coefficient_good
                    break
            else:
                endpoints[x] += 1
                coefficient_count += coefficient_good
            counts["odd_start_horizon_cases"] += 1
        survivors = sum(endpoints.values())
        assert coefficient_count == dp_totals[s] <= survivors
        counts["coefficient_count_dp_comparisons"] += 1
        codes = {y: parity_code(y, 12) for y in endpoints}
        distances = []
        for L in (1, 4, 8, 12):
            words = Counter()
            for y, c in endpoints.items():
                words[codes[y] % 2**L] += c
            tv = uniform_distance(words, survivors, 2**L)
            distances.append({"L": L, "tv_exact": str(tv),
                              "tv_decimal_illustration": float(tv)})
            counts["binary_continuation_laws"] += 1
        rows.append({"s": s, "source_range": [3, 2**s-1], "odd_sources_only": True,
                     "actual_survivors": survivors, "coefficient_survivors": coefficient_count,
                     "actual_survivors_without_coefficient_survival": survivors-coefficient_count,
                     "binary_continuation": distances})
        print(f"height {s}: {survivors} actual survivors; binary block laws checked", flush=True)
    return {"counts": dict(counts), "rows": rows,
            "elapsed_seconds": round(time.monotonic()-started, 3),
            "scope": "Finite actual survivor populations; no all-time CST or binary-mixing claim."}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean")
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-height", type=int, default=24)
    args = ap.parse_args()
    assert 12 <= args.max_height <= 26
    previous = json.loads((ROOT/"results/integer-horizon-transition/verification.json").read_text())
    assert previous["status"] == "passed"
    for path, expected in previous["sha256"].items():
        assert sha(ROOT/path) == expected, path
    parents = authenticate()
    pin = (ROOT/"lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home()/".elan/toolchains"/pin/"bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    builds = kernel(lean, args.threads)
    tails = tail_checks()
    small = small_compositions()
    families = family_certificates()
    heights = sorted({12, *range(16, args.max_height+1, 4), args.max_height})
    binary = binary_survivor_census(heights)
    report = {
        "status": "passed", "collatz_status": "unresolved",
        "scope": "Kernel arithmetic, exact finite composition/phase certificates, and a finite "
                 "actual-survivor census. The infinite theorem is written; no conditional binary "
                 "limit, universal descent, or complete Collatz proof is asserted.",
        "parent_hash_entries_authenticated": len(previous["sha256"])+parents["parent_hash_entries"],
        "kernel": builds, "tails": tails, "small_compositions": small,
        "large_families": families, "binary_survivors": binary,
        "external_context": {"url": "https://arxiv.org/html/1909.03562v7#S7",
                             "author": "Terence Tao", "version_date": "2026-07-16",
                             "inspected": "Proposition 7.1, paired factors, triangle geometry, "
                                          "and holding-time slope in Section 7.",
                             "role": "Context for the extension being ruled out, not a proof input.",
                             "research_tools": "Tavily found sources; normal web tool preserved equations."},
        "verified_at_utc": datetime.now(timezone.utc).isoformat()}
    paths = ["lean/ConditionalFourier.lean", "lean/SyracuseEnergy.lean",
             "verify_conditional_fourier.py", "verify_integer_horizon_transition.py",
             "docs/CONDITIONAL-FOURIER-OBSTRUCTION.md", "results/conditional-fourier/axioms.txt",
             "results/integer-horizon-transition/verification.json",
             "results/syracuse-energy/verification.json"]
    report["sha256"] = {path: sha(ROOT/path) for path in paths}
    (OUT/"verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": "passed", "new_kernel_roots": len(ROOTS),
                      "tails": tails, "small": small, "large": families["counts"],
                      "binary": binary["counts"]}, indent=2))


if __name__ == "__main__":
    main()
