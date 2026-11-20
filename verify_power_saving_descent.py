#!/usr/bin/env python3
"""Check the finite counting behind the power-saving descent theorem.

Kernel: the finite arithmetic roots of lean/PowerSavingDescent.lean.
Exact: valuation words and their numerators, fixed-total fibres and
collision counts, marks and images of actual odd integers, the transfer
inequality against every target set, and stage bounds for finite-horizon
minima.  Float: an illustration of the unrolled recursion and of the
resulting exponents.  The binomial tail bound, the unrolling and the
asymptotic statements of docs/POWER-SAVING-DESCENT.md are written
mathematics.  No assertion here proves the Collatz conjecture.
"""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import ceil, comb, exp, floor, isqrt, log, log2
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/power-saving-descent"
SOURCE = ROOT / "lean/PowerSavingDescent.lean"
ROOTS = [
    "collision_congruence", "mark_image_bound", "scale_bound", "two_mul_le",
    "cross_bound", "cauchy_schwarz_list", "transfer_square", "transfer_bound",
]
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
B = log2(3)
ALPHA = B / 2


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source, token
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="power-saving-descent-") as tmp:
        build = subprocess.run(
            [lean, "-j", str(threads), "-o", str(Path(tmp) / "PowerSavingDescent.olean"),
             str(SOURCE)], cwd=ROOT, text=True, capture_output=True)
        assert build.returncode == 0 and not (build.stdout + build.stderr).strip(), build
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import PowerSavingDescent\n" + "".join(
            f"#print axioms PowerSavingDescent.{name}\n" for name in ROOTS))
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


def parents():
    """Authenticate the two earlier records whose kernel roots the note cites."""
    energy = json.loads((ROOT / "results/syracuse-energy/verification.json").read_text())
    assert energy["status"] == "passed"
    assert energy["sha256"]["lean/SyracuseEnergy.lean"] == sha(ROOT / "lean/SyracuseEnergy.lean")
    cited_energy = ["fixed_total_injective", "ranked_square_bound", "append_outer"]
    for name in cited_energy:
        assert set(energy["kernel"]["axioms"][name]) <= ALLOWED
    profinite = json.loads((ROOT / "results/profinite-ergodicity/verification.json").read_text())
    assert profinite["status"] == "passed"
    assert profinite["lean"]["source_sha256"] == sha(ROOT / "lean/ProfiniteErgodicity.lean")
    cited_profinite = ["iter_class", "iter_bound", "iter_horizon"]
    for name in cited_profinite:
        assert set(profinite["lean"]["axioms_by_root"][name]) <= ALLOWED
    return {"syracuse_energy_roots": cited_energy, "profinite_roots": cited_profinite}


def T(x):
    return x >> 1 if x & 1 == 0 else (3 * x + 1) >> 1


def compositions(total, n):
    if n == 1:
        if total >= 1:
            yield (total,)
        return
    for a in range(1, total - n + 2):
        for rest in compositions(total - a, n - 1):
            yield (a,) + rest


def numerator(word):
    """G(w) = sum_m 3^(n-m) 2^(a_1+...+a_(m-1)); the first valuation is word[0]."""
    n, partial, value = len(word), 0, 0
    for m in range(1, n + 1):
        value += 3 ** (n - m) * 2 ** partial
        partial += word[m - 1]
    return value


def word_checks(max_total):
    """Fixed-total injectivity, the rank bound and the collision bound."""
    collisions, numerator_sums = {}, {}
    words = fibres = recursion = 0
    worst = F(0)
    for total in range(1, max_total + 1):
        for n in range(1, total + 1):
            by_residue = defaultdict(list)
            count = total_g = 0
            for word in compositions(total, n):
                g = numerator(word)
                # append recursion: G(w a) = 3 G(w) + 2^|w|, independent of the last letter
                assert g == (3 * numerator(word[:-1]) + 2 ** (total - word[-1]) if n > 1 else 1)
                recursion += 1
                assert g % 2 == 1
                by_residue[g % 3 ** n].append(g)
                count += 1
                total_g += g
            assert count == comb(total - 1, n - 1)
            pairs = ranked = 0
            for values in by_residue.values():
                values.sort()
                assert all(x < y for x, y in zip(values, values[1:]))       # injective
                assert all(v // 3 ** n >= j for j, v in enumerate(values))   # ranks
                m = len(values)
                bound = sum(1 + 2 * (v // 3 ** n) for v in values)
                assert m * m <= bound
                pairs += m * m
                ranked += bound
            assert pairs <= ranked <= count + F(2 * total_g, 3 ** n)
            assert 3 ** (n + 1) * pairs <= (2 * n + 3) * 4 ** total
            worst = max(worst, F(3 ** (n + 1) * pairs, (2 * n + 3) * 4 ** total))
            collisions[(n, total)] = pairs
            numerator_sums[(n, total)] = total_g
            words += count
            fibres += len(by_residue)
    diagonal = []
    for n in range(1, max_total + 1):
        partial = sum(F(3 ** n * collisions[(n, t)], 4 ** t) for t in range(n, max_total + 1))
        assert partial <= 1 + F(2 * n, 3)
        diagonal.append({"n": n, "partial_diagonal_energy": str(partial),
                         "bound": str(1 + F(2 * n, 3))})
    return collisions, numerator_sums, {
        "max_total": max_total, "words": words, "fixed_total_groups": len(collisions),
        "nonempty_fibres": fibres, "append_recursions": recursion,
        "largest_collision_to_bound_ratio": str(worst),
        "diagonal_energy_partial_sums": diagonal[:12]}


def numerator_series(n, max_total):
    """Coefficients of sum_w G(w) u^|w| from the closed generating function."""
    def geometric_power(k, weight):
        # coefficients of (weight*u / (1 - weight*u))^k
        if k == 0:
            return [1] + [0] * max_total
        return [0 if j < k else weight ** j * comb(j - 1, k - 1) for j in range(max_total + 1)]
    out = [0] * (max_total + 1)
    for m in range(1, n + 1):
        left, right = geometric_power(m - 1, 2), geometric_power(n - m + 1, 1)
        for i, a in enumerate(left):
            if a:
                for j in range(max_total + 1 - i):
                    if right[j]:
                        out[i + j] += 3 ** (n - m) * a * right[j]
    return out


def moment_checks(numerator_sums, max_total, max_n, series_total):
    compared = 0
    for n in range(1, max_total + 1):
        series = numerator_series(n, max_total)
        for t in range(n, max_total + 1):
            assert series[t] == numerator_sums[(n, t)]
            compared += 1
    rows = []
    for n in range(1, max_n + 1):
        series = numerator_series(n, series_total)
        partial = sum(F(c, 4 ** t) for t, c in enumerate(series))
        gap = F(n, 3) - partial
        assert 0 < gap < F(1, 10 ** 30), (n, float(gap))
        rows.append({"n": n, "series_total": series_total, "limit": str(F(n, 3)),
                     "gap_below_limit_float": float(gap)})
    return {"enumerated_coefficients_compared": compared, "tilted_first_moment_rows": rows}


def trajectory(x, steps):
    out = [x]
    for _ in range(steps):
        out.append(T(out[-1]))
    return out


def mark_checks(collisions, max_height):
    """Marks and images of all odd integers below 2^s, against every target set."""
    starts = marks = set_checks = 0
    worst = F(0)
    rows = []
    for s in range(1, max_height + 1):
        by_mark = defaultdict(lambda: defaultdict(int))
        for x in range(1, 1 << s, 2):
            orbit = trajectory(x, s)
            odd_times = [i for i in range(s) if orbit[i] & 1]
            t, n = odd_times[-1], len(odd_times) - 1
            word = tuple(odd_times[i + 1] - odd_times[i] for i in range(n))
            z, d = orbit[t], s - t
            assert z & 1 and sum(word) == t
            assert 2 ** t * z == 3 ** n * x + (numerator(word) if n else 0)
            assert (3 * z + 1) % 2 ** d == 0 and (3 * z + 1) // 2 ** d == orbit[s]
            assert orbit[s] < 3 ** (n + 1) and z < 3 ** n * 2 ** d
            by_mark[(n, t)][z] += 1
            starts += 1
        # exactly one start has no odd position after time zero; it is its own image
        assert sum(by_mark[(0, 0)].values()) == 1
        for (n, t), mult in by_mark.items():
            if n == 0:
                continue
            assert sum(mult.values()) == comb(t - 1, n - 1)
            image_pairs = sum(c * c for c in mult.values())
            assert image_pairs <= collisions[(n, t)]
            assert 3 ** (n + 1) * image_pairs <= (2 * n + 3) * 4 ** t
            worst = max(worst, F(3 ** (n + 1) * image_pairs, (2 * n + 3) * 4 ** t))
            # The K most popular images are the worst target set of size K.
            hits = 0
            for size, c in enumerate(sorted(mult.values(), reverse=True), 1):
                hits += c
                assert 3 ** (n + 1) * hits * hits <= (2 * n + 3) * 4 ** t * size
                set_checks += 1
            marks += 1
        rows.append({"s": s, "marks": len(by_mark)})
    return {"max_height": max_height, "odd_starts": starts, "marks_with_n_positive": marks,
            "extremal_target_set_checks": set_checks,
            "largest_image_collision_to_bound_ratio": str(worst), "rows": rows}


def scale_exponent(n):
    """Least e with 3^n <= 2^e, that is ceil(n log_2 3), by integer comparison."""
    e = 0
    while 2 ** e < 3 ** n:
        e += 1
    return e


def sqrt_lower(q, digits=30):
    """A rational lower bound for the square root of a nonnegative rational."""
    scale = 10 ** digits
    return F(isqrt((q.numerator * scale * scale) // q.denominator), scale)


def stage_checks(max_height, horizons, zeta):
    """Exact stage inequalities for finite-horizon minima M_K(x) = min_{j<=K} T^j x."""
    limit = 1 << (1 + scale_exponent(max_height - 1))
    needed = sorted(set(horizons) | {K + s for K in horizons for s in range(2, max_height + 1)})
    table = {K: {} for K in needed}
    for z in range(1, limit, 2):
        y, low, index = z, z, 0
        for step in range(needed[-1] + 1):
            if step == needed[index]:
                table[step][z] = low
                index += 1
            y = T(y)
            low = min(low, y)
    per_mark = full = dynamic = proper = 0
    for s in range(2, max_height + 1):
        marks = defaultdict(list)
        for x in range(1, 1 << s, 2):
            orbit = trajectory(x, s)
            odd_times = [i for i in range(s) if orbit[i] & 1]
            marks[(len(odd_times) - 1, odd_times[-1])].append((x, orbit[odd_times[-1]]))
        h, D = floor((F(1, 2) + zeta) * s), ceil(zeta * s)
        for K in horizons:
            for members in marks.values():
                for x, z in members:
                    assert table[K + s][x] <= table[K][z]          # M_{K+s}(x) <= M_K(T^t x)
                    dynamic += 1
            for y in sorted({0, 1, 2 ** (s // 2), 2 ** (s - 2), 2 ** s, 3 ** (s // 2)}):
                # below[j] counts the odd z < 2j with M_K(z) > y
                below = [0]
                for z in range(1, limit, 2):
                    below.append(below[-1] + (table[K][z] > y))
                survivors_all = 0
                bad_good = 0
                rhs_all, rhs_good = F(1, 2 ** (s - 1)), F(0)
                for (n, t), members in marks.items():
                    d = s - t
                    survivors_all += sum(table[K + s][x] > y for x, _ in members)
                    if n == 0:
                        bad_good += len(members)
                        continue
                    hits = sum(table[K][z] > y for _, z in members)
                    target = below[3 ** n * 2 ** d // 2]
                    assert 3 ** (n + 1) * hits * hits <= (2 * n + 3) * 4 ** t * target
                    sigma = d + scale_exponent(n)
                    scale_count = below[2 ** (sigma - 1)]
                    assert target <= scale_count
                    # (hits / 2^(s-1))^2 <= (1 + 2n/3) * 4 * 2^-d * p_K(sigma; y)
                    assert 3 * 2 ** d * 2 ** (sigma - 1) * hits * hits \
                        <= (3 + 2 * n) * 4 * 4 ** (s - 1) * scale_count
                    per_mark += 1
                    proper += 0 < hits and scale_count < 2 ** (sigma - 1)
                    term = sqrt_lower(F((3 + 2 * n) * 4 * scale_count, 3 * 2 ** d * 2 ** (sigma - 1)))
                    rhs_all += term
                    if n <= h and d <= D:
                        rhs_good += term
                    else:
                        bad_good += len(members)
                # every mark with n >= 1 kept, then the good marks of the note
                assert F(survivors_all, 2 ** (s - 1)) <= rhs_all
                assert F(survivors_all, 2 ** (s - 1)) <= F(bad_good, 2 ** (s - 1)) + rhs_good
                full += 2
    return {"max_height": max_height, "horizons": list(horizons), "zeta": str(zeta),
            "orbit_minimum_comparisons": dynamic, "per_mark_stage_bounds": per_mark,
            "per_mark_bounds_with_proper_target": proper, "summed_stage_inequalities": full}


def recursion_illustration():
    """Float illustration only: the unrolled bound and sample exponents."""
    rows = []
    for zeta in (0.002, 0.01, 0.03):
        a = ALPHA + zeta * (1 + B)
        c = 2 / (1 - a)
        for s in (10 ** 4, 10 ** 6, 10 ** 8):
            for theta in (0.9, 0.5, 0.1):
                m = int(theta * s)
                if m <= c:
                    continue
                sizes = [s]
                while sizes[-1] > m:
                    sizes.append(floor(a * sizes[-1]) + 2)
                actual = len(sizes) - 1
                J = ceil(log(s / (m - c)) / log(1 / a))
                assert 1 <= actual <= J
                assert sum(sizes[:-1]) <= s / (1 - a) + c * J
                log2_beta = log2(exp(-2 * zeta * zeta * m) + 2 ** (-zeta * m)) if zeta * m < 900 \
                    else max(-2 * zeta * zeta * m / log(2), -zeta * m) + 1
                # V_j = beta + 3 S_j^(3/2) sqrt(V_{j+1}), in base-two logarithms
                value = None
                for size in reversed(sizes[:-1]):
                    if value is None:
                        value = log2_beta
                    else:
                        inner = log2(3) + 1.5 * log2(size) + value / 2
                        hi, lo = max(log2_beta, inner), min(log2_beta, inner)
                        value = hi + log2(1 + 2 ** (lo - hi))
                closed = log2(9) + 3 * log2(s) + log2(J) + log2_beta * 2 ** (1 - J)
                assert value <= closed + 1e-9
                rows.append({"zeta": zeta, "s": s, "theta": theta, "stages": actual, "J": J,
                             "log2_recursion": round(value, 3), "log2_closed_bound": round(closed, 3)})
    exponents = []
    for theta in (0.9, 0.75, 0.5, 0.25, 0.1):
        best = (0.0, None, None)
        for i in range(1, 500):
            zeta = i / 10000
            a = ALPHA + zeta * (1 + B)
            J = 1 + floor(log(1 / theta) / log(1 / a))
            rate = min(2 * zeta * zeta / log(2), zeta)
            kappa = theta * rate * 2 ** (1 - J)
            if kappa > best[0]:
                best = (kappa, zeta, J)
        exponents.append({"theta": theta, "kappa_float": best[0], "zeta": best[1], "stages": best[2]})
    lam = log(2) / log(1 / ALPHA)
    return {"scope": "floating-point illustration, not a certificate",
            "lambda_0": lam, "gamma_0": lam / (1 + lam),
            "unrolled_rows": rows, "sample_exponents": exponents}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean")
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-total", type=int, default=18)
    ap.add_argument("--max-height", type=int, default=16)
    ap.add_argument("--stage-height", type=int, default=11)
    args = ap.parse_args()
    assert args.max_height <= args.max_total + 1 and args.stage_height <= args.max_height
    pin = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home() / ".elan/toolchains" / pin / "bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    cited = parents()
    collisions, numerator_sums, words = word_checks(args.max_total)
    report = {
        "status": "passed", "collatz_status": "unresolved",
        "scope": "Kernel finite arithmetic and exact finite Python checks of the counting "
                 "lemmas. The binomial tail bound, the unrolled recursion and every asymptotic "
                 "statement are written mathematics with no independent review recorded here. "
                 "No mixing theorem is used.",
        "cited_kernel_roots": cited,
        "kernel": kernel(lean, args.threads),
        "words": words,
        "moments": moment_checks(numerator_sums, args.max_total, 12, 220),
        "marks": mark_checks(collisions, args.max_height),
        "stages": stage_checks(args.stage_height, (0, 3, 9), F(1, 20)),
        "recursion": recursion_illustration(),
    }
    paths = ["lean/PowerSavingDescent.lean", "verify_power_saving_descent.py",
             "docs/POWER-SAVING-DESCENT.md", "lean/SyracuseEnergy.lean",
             "lean/ProfiniteErgodicity.lean", "results/syracuse-energy/verification.json",
             "results/profinite-ergodicity/verification.json",
             "results/power-saving-descent/axioms.txt"]
    report["sha256"] = {path: sha(ROOT / path) for path in paths}
    report["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({
        "status": report["status"], "kernel_roots": len(ROOTS),
        "words": words["words"], "fixed_total_groups": words["fixed_total_groups"],
        "odd_starts": report["marks"]["odd_starts"],
        "extremal_target_set_checks": report["marks"]["extremal_target_set_checks"],
        "per_mark_stage_bounds": report["stages"]["per_mark_stage_bounds"],
        "summed_stage_inequalities": report["stages"]["summed_stage_inequalities"]}, indent=2))


if __name__ == "__main__":
    main()
