#!/usr/bin/env python3
"""Exact finite checks for fixed-total energy and central Syracuse densities.

The joint-mixing input, interpolation and limits are written arguments.
These computations are not a proof of those analytic statements or Collatz.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import comb, isqrt
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/central-bridge-density"
SOURCE = ROOT / "lean/CentralBridgeDensity.lean"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    counts = {}
    for name in ("central-moment-barrier", "integer-horizon-transition", "syracuse-energy"):
        p = ROOT / "results" / name / "verification.json"
        rec = json.loads(p.read_text())
        assert rec["status"] == "passed"
        for file, digest in rec["sha256"].items():
            assert sha(ROOT / file) == digest, (name, file)
        counts[name] = {"files": len(rec["sha256"]), "record_sha256": sha(p)}
    return counts


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source
    roots = re.findall(r"^theorem (\w+)", source, re.M)
    assert len(roots) == 17
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="central-bridge-density-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        p = subprocess.run([lean, "-j", str(threads), "-o", str(folder / "CentralBridgeDensity.olean"),
                            str(SOURCE)], cwd=ROOT, env=env, capture_output=True, text=True)
        assert p.returncode == 0 and not (p.stdout + p.stderr).strip(), p.stdout + p.stderr
        audit = folder / "Audit.lean"
        audit.write_text("import CentralBridgeDensity\n" + "".join(
            f"#print axioms CentralBridgeDensity.{name}\n" for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env, capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout + p.stderr
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        p.stdout, re.M)
    axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                         if a.strip()) for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(a) <= ALLOWED for a in axioms.values())
    (OUT / "axioms.txt").write_text(p.stdout)
    return {"version": version, "roots": len(roots), "axioms": axioms,
            "native_evaluation": False, "elapsed_seconds": round(time.monotonic() - start, 3)}


def central(n):
    return F(comb(2*n-1, n-1), 4**n)


def fixed_total_coefficients(max_total=18):
    # Enumerate the integer numerator directly, appending the innermost gap.
    # These word sums are independent of the two binomial CDFs in (A6).
    buckets = defaultdict(list)
    def walk(n, t, numerator):
        if n:
            buckets[n, t].append(numerator)
        for a in range(1, max_total-t+1):
            walk(n+1, t+a, 2**a*numerator+3**n)
    walk(0, 0, 0)
    rows = []
    words = fibres = 0
    max_h = F(0)
    for n in range(1, max_total+1):
        q = 3**n
        difference = F(0)
        for t in range(n, max_total+1):
            nums = buckets[n, t]
            count = comb(t-1, n-1)
            assert len(nums) == count == len(set(nums))
            residue_counts = Counter(x % q for x in nums)
            residue_sums = Counter()
            for x in nums:
                residue_sums[x % q] += x
            for r, c in residue_counts.items():
                assert q*c*c <= q*c+2*residue_sums[r]
                fibres += 1
            g = F(q*count, 4**t)
            v = F(count, 2**t)
            previous = difference
            difference += g-v
            by_words = F(q*count+2*sum(nums), 4**t)
            by_cdfs = difference+2*g-v
            assert by_words == by_cdfs == g+2*difference-previous
            assert difference <= 1 and g <= 1 and v >= 0
            energy = F(q*sum(c*c for c in residue_counts.values()), 4**t)
            assert 0 <= energy <= by_words <= 3
            max_h = max(max_h, by_words)
            rows.append({"n": n, "t": t, "words": count,
                         "coefficient_from_integer_numerators": str(by_words),
                         "unnormalized_collision_energy": str(energy)})
            words += count
    assert words == 2**max_total-1
    return {"max_total": max_total, "enumerated_words": words,
            "coefficient_identities": len(rows), "fibre_rank_checks": fibres,
            "largest_coefficient_in_finite_range": str(max_h), "rows": rows}


def probability_ratios():
    ratios = modes = prefixes = 0
    worst_prefix = F(0)
    for r in range(1, 129):
        p = F(1, 2**r)
        mode = F(comb(2*r-2, r-1), 2**(2*r-1))
        assert mode <= 2*central(r)
        for t in range(r, 4*r+1):
            assert p == F(comb(t-1, r-1), 2**t)
            assert p <= mode
            nxt = p*F(t, 2*(t+1-r))
            assert 2*(t+1-r)*nxt == t*p
            p = nxt
            ratios += 1
            modes += 1
    for n in range(1, 2049):
        assert 2*(n+1)*central(n+1) == (2*n+1)*central(n)
        assert 4*n*central(n) >= 1
    for n in list(range(2, 65)) + [128, 256, 512, 1024]:
        ms = range(1, n//2+1) if n <= 64 else sorted({1, 2, 8, 16, n//4, n//2})
        den = comb(2*n-1, n-1)
        for m in ms:
            for s in range(m, n+m+1):
                num = 2**s * comb(2*n-s-1, n-m-1)
                assert num <= 4*den
                worst_prefix = max(worst_prefix, F(num, den))
                prefixes += 1
    return {"negative_binomial_ratio_checks": ratios, "point_mass_mode_checks": modes,
            "central_recurrence_and_lower_bounds": 2048,
            "prefix_likelihood_checks": prefixes, "largest_prefix_likelihood": str(worst_prefix)}


def prefix_couplings():
    rows = []
    for n in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        for m in (1, 2, 4, 8, 16):
            if 2*m+1 > n:
                continue
            den = comb(2*n-1, n-1)
            independent_mass = conditional_mass = variation = F(0)
            for s in range(m, n+m+1):
                prefix_count = comb(s-1, m-1)
                old = F(prefix_count, 2**s)
                new = F(prefix_count*comb(2*n-s-1, n-m-1), den)
                independent_mass += old
                conditional_mass += new
                variation += abs(new-old)
            assert conditional_mass == 1 and independent_mass <= 1
            variation = (variation + 1-independent_mass)/2
            cap = F(8*m*m, 2*n-1) + 5*F(81, 128)**m
            assert variation <= cap
            rows.append({"n": n, "m": m, "prefix_total_variation": str(variation),
                         "coupling_upper_bound": str(cap), "nontrivial_upper_bound": cap < 1})
    return {"exact_comparisons": len(rows), "nontrivial_bounds": sum(r["nontrivial_upper_bound"] for r in rows),
            "rows": rows}


def fixed_total_law(n):
    q = 3**n
    inv = [pow(2, -s, q) for s in range(2*n+1)]
    three = [3**i for i in range(n)]
    counts = Counter()
    def walk(i, s, value):
        if i == n-1:
            counts[(value+three[i]*inv[2*n]) % q] += 1
            return
        for a in range(1, 2*n-s-(n-i-1)+1):
            walk(i+1, s+a, (value+three[i]*inv[s+a]) % q)
    walk(0, 0, 0)
    assert sum(counts.values()) == comb(2*n-1, n-1)
    return counts


def short_prefix_projection(n, m):
    q = 3**m
    inv = [pow(2, -s, q) for s in range(n+m+1)]
    three = [3**i for i in range(m)]
    counts = Counter()
    def walk(i, s, value):
        if i == m:
            counts[value] += comb(2*n-s-1, n-m-1)
            return
        for a in range(1, n+m-s-(m-i-1)+1):
            walk(i+1, s+a, (value+three[i]*inv[s+a]) % q)
    walk(0, 0, 0)
    return counts


def root_interval(n, scale):
    a = isqrt(n*scale*scale)
    return a, a if a*a == n*scale*scale else a+1


def moment_3_over_2(counts, q, den):
    scale = 1 << 40
    lo = hi = 0
    for c in counts.values():
        a, b = root_interval(c, scale)
        lo += c*a
        hi += c*b
    qlo, qhi = root_interval(q, scale)
    dlo, dhi = root_interval(den, scale)
    return F(qlo*lo, scale*den*dhi), F(qhi*hi, scale*den*dlo)


def central_laws(max_n):
    rows = []
    words = projection_checks = 0
    for n in range(1, max_n+1):
        q, den = 3**n, comb(2*n-1, n-1)
        counts = fixed_total_law(n)
        assert all(r % 3 for r in counts)
        second = F(q*sum(c*c for c in counts.values()), den*den)
        assert central(n)**2 * second <= 3
        assert second <= 48*n*n
        lo, hi = moment_3_over_2(counts, q, den)
        assert lo <= hi and hi-lo < F(1, 10**8)
        if n >= 2:
            m = n//2
            projection = Counter()
            for r, c in counts.items():
                projection[r % (3**m)] += c
            assert projection == short_prefix_projection(n, m)
            projection_checks += 1
        even = F(sum(c for r, c in counts.items() if r % 3 == 1), den)
        rows.append({"n": n, "word_count": den, "nonzero_residues": len(counts),
                     "mark_mass": str(central(n)), "conditional_second_moment": str(second),
                     "conditional_3_over_2_moment_lower": str(lo),
                     "conditional_3_over_2_moment_upper": str(hi),
                     "first_ternary_class_one_mass": str(even)})
        words += den
    return {"max_depth": max_n, "enumerated_words": words,
            "independent_prefix_projection_checks": projection_checks, "rows": rows}


def first_digit_bias():
    rows = []
    cases = 0
    for n in list(range(2, 513)) + [1024, 2048, 4096, 8192]:
        den = comb(2*n-1, n-1)
        count = comb(2*n-2, n-2)
        even = total = 0
        for k in range(1, n+2):
            total += count
            if k % 2 == 0:
                even += count
            if k < n+1:
                numerator, denominator = count*(n-k+1), 2*n-k-1
                assert numerator % denominator == 0
                count = numerator//denominator
        assert total == den
        p = F(even, den)
        scaled = n*(p-F(1, 3))
        remainder = n*n*(p-F(1, 3)-F(4, 27*n))
        if n >= 16:
            assert 0 < remainder < F(1, 16)
        if n & (n-1) == 0:
            rows.append({"n": n, "n_times_bias_decimal_illustration": float(scaled),
                         "n_squared_remainder_decimal_illustration": float(remainder),
                         "exact_positive_remainder_below_one_sixteenth": n >= 16})
        cases += 1
    return {"exact_first_digit_laws": cases, "max_depth": 8192,
            "note": "finite inequalities do not prove the asymptotic expansion", "illustrations": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=16)
    parser.add_argument("--max-depth", type=int, default=12)
    parser.add_argument("--lean", default=str(Path.home() /
                        ".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"))
    args = parser.parse_args()
    assert 2 <= args.max_depth <= 16
    OUT.mkdir(parents=True, exist_ok=True)
    parents = authenticate()
    build = kernel(args.lean, args.threads)
    finite = {"fixed_total_coefficients": fixed_total_coefficients(),
              "probabilities": probability_ratios(), "couplings": prefix_couplings(),
              "central_laws": central_laws(args.max_depth), "first_digit_bias": first_digit_bias()}
    (OUT / "finite-checks.json").write_text(json.dumps(finite, indent=2) + "\n")
    files = ["docs/CENTRAL-BRIDGE-DENSITY.md", "lean/CentralBridgeDensity.lean",
             "verify_central_bridge_density.py", "results/central-bridge-density/axioms.txt",
             "results/central-bridge-density/finite-checks.json",
             "docs/CENTRAL-MOMENT-BARRIER.md", "docs/INTEGER-HORIZON-TRANSITION.md",
             "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/PROFINITE-ERGODICITY.md"]
    files += [f"results/{name}/verification.json" for name in parents]
    summary = {**finite["probabilities"],
               "all_total_words": finite["fixed_total_coefficients"]["enumerated_words"],
               "coefficient_identities": finite["fixed_total_coefficients"]["coefficient_identities"],
               "fibre_rank_checks": finite["fixed_total_coefficients"]["fibre_rank_checks"],
               "prefix_coupling_comparisons": finite["couplings"]["exact_comparisons"],
               "nontrivial_prefix_coupling_bounds": finite["couplings"]["nontrivial_bounds"],
               "central_words": finite["central_laws"]["enumerated_words"],
               "max_central_depth": args.max_depth,
               "prefix_projection_checks": finite["central_laws"]["independent_prefix_projection_checks"],
               "first_digit_laws": finite["first_digit_bias"]["exact_first_digit_laws"],
               "max_first_digit_depth": 8192}
    rec = {"verified_at_utc": datetime.now(timezone.utc).isoformat(), "status": "passed",
           "conjecture_status": "unresolved", "kernel": build,
           "authenticated_inputs": parents, "finite_summary": summary,
           "written_claim": "Conditional central densities converge in every Lp, 1<=p<2; transfer below exponent 1/2 has constant normalized cost",
           "unconditional_written_claim": "Every fixed-total unnormalized collision energy is at most 3, by an exact coefficient identity",
           "analytic_dependencies": ["WRITTEN joint fixed-total fine-scale mixing (J)",
                                     "WRITTEN unconditioned subcritical Lp convergence using Tao's external mixing"],
           "analytic_dependencies_scope": "Central-density convergence only; the fixed-total energy bound has no mixing premise",
           "not_kernel_formalized": ["formal power series identification and coefficient extraction",
                                     "fixed-total fibre probability assembly",
                                     "binomial table identification", "probability coupling",
                                     "Lp interpolation and limits", "first-digit Taylor expansion",
                                     "integer-mark probability assembly"],
           "not_proved": ["mixing under ascent conditioning", "critical weak L2 transfer",
                          "linear minimum-tail bound", "Collatz convergence or divergence"],
           "commands": [f"python3 verify_central_bridge_density.py --threads {args.threads} --max-depth {args.max_depth}"],
           "sha256": {file: sha(ROOT / file) for file in files}}
    (OUT / "verification.json").write_text(json.dumps(rec, indent=2) + "\n")
    print(json.dumps({"status": rec["status"], "kernel_roots": build["roots"],
                      "finite_summary": summary, "manifest_entries": len(files),
                      "conjecture_status": "unresolved"}, indent=2))


if __name__ == "__main__":
    main()
