"""Exact finite checks for the integer horizon transition.

The asymptotic upper bounds use the project's WRITTEN joint mixing
extension, not merely Tao 1.14. No asymptotic probability theorem is
kernel checked here. Existing kernel arithmetic is reused after hash
authentication; all new verification decisions use exact integers/Fractions.
The positive-integer Collatz conjecture remains unresolved.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import time


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/integer-horizon-transition"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def shortcut(x):
    return (3*x+1)//2 if x & 1 else x//2


def parity_code(x, length):
    code = 0
    for i in range(length):
        code |= (x & 1) << i
        x = shortcut(x)
    return code


def uniform_distance(counts, total, modulus):
    assert sum(counts.values()) == total and total > 0
    # Unoccupied uniform atoms are included by the overlap formula.
    overlap = sum(min(c*modulus, total) for c in counts.values())
    return F(total*modulus-overlap, total*modulus)


def authenticate():
    reports = {}
    entries = 0
    for name in ("syracuse-collision", "syracuse-diagonal", "syracuse-energy",
                 "horizon-transfer", "clocked-progression-mixing"):
        report = json.loads((ROOT / "results" / name / "verification.json").read_text())
        assert report["status"] == "passed", name
        for path, expected in report["sha256"].items():
            assert sha(ROOT / path) == expected, path
            entries += 1
        reports[name] = {"verified_at_utc": report["verified_at_utc"],
                         "authenticated_hash_entries": len(report["sha256"])}
    base = json.loads((ROOT / "results/profinite-ergodicity/verification.json").read_text())
    assert base["status"] == "passed"
    assert sha(ROOT / "verify_profinite_ergodicity.py") == base["script_sha256"]
    assert sha(ROOT / base["lean"]["source"]) == base["lean"]["source_sha256"]
    for name in ("iter_class", "iter_horizon", "iter_bound"):
        assert name in base["lean"]["axioms_by_root"]
        assert set(base["lean"]["axioms_by_root"][name]) <= {
            "propext", "Quot.sound", "Classical.choice"}
    return {"parent_records": reports, "parent_hash_entries": entries+2,
            "kernel_reused": {
                "new_kernel_build": False,
                "source": base["lean"]["source"],
                "verified_at_utc": base["verified_at_utc"],
                "selected_roots": ["iter_class", "iter_horizon", "iter_bound"],
                "version": base["lean"]["lean_version"],
                "other_arithmetic": "Authenticated HorizonTransfer.lean record: odd lifts, "
                                    "binary/ternary progression, rounding error, class counts."}}


def fixed_total_laws(max_total):
    """Enumerated closed numerators versus an independent forward recurrence."""
    laws, words = {}, {}
    recurrence = {(0, 0): Counter({0: 1})}
    word_count = 0
    for n in range(1, max_total+1):
        q = 3**n
        for t in range(n, max_total+1):
            rows, counts = [], Counter()
            for cuts in combinations(range(1, t), n-1):
                endpoints = (0, *cuts, t)
                w = tuple(endpoints[i+1]-endpoints[i] for i in range(n))
                # Closed chronological affine numerator, rather than the DP below.
                numerator = sum(3**(n-i-1)*2**endpoints[i] for i in range(n))
                residue = numerator * pow(2**t, -1, q) % q
                base_modulus = 2**(t+1)
                base = (2**t-numerator)*pow(q, -1, base_modulus) % base_modulus
                assert 0 < base < base_modulus and base & 1
                y, actual_word = base, []
                for _ in range(n):
                    y = 3*y+1
                    a = (y & -y).bit_length()-1
                    y >>= a
                    actual_word.append(a)
                assert tuple(actual_word) == w
                assert y*2**t == q*base+numerator
                assert y & 1 and y < 2*q and y % q == residue
                rows.append((base, y))
                counts[residue] += 1
                word_count += 1
            assert len(rows) == math.comb(t-1, n-1)
            assert len({base for base, _ in rows}) == len(rows)
            dynamic = Counter()
            for a in range(1, t-n+2):
                for r, c in recurrence.get((n-1, t-a), {}).items():
                    dynamic[(3*r+1)*pow(2**a, -1, q) % q] += c
            assert dynamic == counts, (n, t)
            laws[n, t] = counts
            words[n, t] = rows
            recurrence[n, t] = dynamic
    return laws, words, {"positive_words": word_count, "fixed_total_groups": len(laws),
                          "max_total": max_total,
                          "independent_law_constructions": 2}


def mixing_error(counts, n, t, m):
    """Half the exact L1 error, including all zero-mass fine residues."""
    u, size = 3**m, 3**(n-m)
    coarse, occupied = Counter(), Counter()
    for r, c in counts.items():
        coarse[r % u] += c
        occupied[r % u] += 1
    numerator = sum(abs(size*c-coarse[r % u]) for r, c in counts.items())
    numerator += sum((size-occupied[a])*c for a, c in coarse.items())
    if n <= 5:
        direct = sum(abs(size*counts.get(r, 0)-coarse[r % u]) for r in range(3**n))
        assert direct == numerator
    return F(numerator, 2*2**t*size)


def marked_checks(max_s=10):
    laws, words, report = fixed_total_laws(max_s-1)
    errors = {(n, t, m): mixing_error(law, n, t, m)
              for (n, t), law in laws.items() for m in range(1, n+1)}
    counts = Counter()
    for (n, t, m), error in errors.items():
        word_count = math.comb(t-1, n-1)
        p = F(word_count, 2**t)
        support_lower = 1-F(word_count, 3**(n-m))
        assert error/p >= support_lower
        counts["conditional_smoothing_support_bounds"] += 1
    examples = []
    for s in range(2, max_s+1):
        widths = sorted({0, 1, s//2, s-1, s+2})
        max_length = max(widths)
        actual = defaultdict(lambda: defaultdict(Counter))
        marginal = {L: Counter() for L in widths}
        for start in range(1, 2**s, 2):
            x, times = start, []
            for i in range(s):
                if x & 1:
                    times.append(i)
                x = shortcut(x)
            n, t = len(times)-1, times[-1]
            k = start // 2**(t+1)
            code = parity_code(x, max_length)
            for L in widths:
                label = code % 2**L
                actual[n, t, k][L][label] += 1
                marginal[L][label] += 1
            counts["actual_odd_starts"] += 1
        joint_distances = {L: F(0) for L in widths}
        optimized_bounds = {L: F(0) for L in widths}
        for t in range(1, s):
            d, K = s-t, 2**(s-t-1)
            for n in range(1, t+1):
                word_rows, law = words[n, t], laws[n, t]
                W = math.comb(t-1, n-1)
                p, qmark = F(W, 2**t), F(W, 2**(s-1))
                assert p/K == qmark
                aggregate = {L: Counter() for L in widths}
                for k in range(K):
                    predicted = {L: Counter() for L in widths}
                    for base, y in word_rows:
                        start = base+2**(t+1)*k
                        assert 0 < start < 2**s and start & 1
                        z = y+2*3**n*k
                        # Select exactly the trailing zeros required by the mark.
                        code = parity_code(z, d-1+max_length+1) // 2
                        if code % K == 0:
                            continuation = code // K
                            for L in widths:
                                predicted[L][continuation % 2**L] += 1
                        counts["word_translate_checks"] += 1
                    for L in widths:
                        assert predicted[L] == actual[n, t, k][L], (s, n, t, k, L)
                        aggregate[L].update(predicted[L])
                        counts["marked_law_identities"] += 1
                for L in widths:
                    assert sum(aggregate[L].values()) == W
                    delta = qmark*uniform_distance(aggregate[L], W, 2**L)
                    joint_distances[L] += delta
                    bounds = [qmark]
                    for m in range(1, n+1):
                        size, binary = 3**(n-m), 2**(d-1+L)
                        rem = size % binary
                        rounding = F(rem*(binary-rem), binary*size)
                        bound = errors[n, t, m]+p*rounding
                        assert delta <= bound, (s, n, t, m, L, delta, bound)
                        assert rounding <= F(binary, 4*size)
                        bounds.append(bound)
                        counts["finite_marked_transfer_bounds"] += 1
                    optimized_bounds[L] += min(bounds)
                    counts["exact_mark_masses"] += 1
        for L in widths:
            empty = Counter()
            for (n, t, _k), row in actual.items():
                if n == 0:
                    assert t == 0
                    empty.update(row[L])
            assert sum(empty.values()) == 1
            empty_delta = F(1, 2**(s-1))*(1-F(1, 2**L))
            joint_distances[L] += empty_delta
            optimized_bounds[L] += empty_delta
            observed = uniform_distance(marginal[L], 2**(s-1), 2**L)
            assert observed <= joint_distances[L] <= optimized_bounds[L] <= 1
            counts["complete_joint_bounds"] += 1
            if s in (6, max_s) and L in (s//2, s-1, s+2):
                examples.append({"s": s, "L": L,
                                 "marginal_tv": str(observed),
                                 "marked_tv": str(joint_distances[L]),
                                 "optimized_finite_upper_bound": str(optimized_bounds[L])})
    report.update({"counts": dict(counts), "exact_mixing_errors": len(errors),
                   "examples": examples})
    return report


def support_and_profile_checks(heights):
    rows, counts = [], Counter()
    started = time.monotonic()
    for s in heights:
        N = 2**s-1
        endpoint, joint_endpoint, odds = Counter(), Counter(), Counter()
        powers_three = [3**j for j in range(s+1)]
        for start in range(1, 2**s):
            x, j = start, 0
            for _ in range(s):
                j += x & 1
                x = shortcut(x)
            assert 0 < x < powers_three[j]
            endpoint[x] += 1
            joint_endpoint[j, x] += 1
            odds[j] += 1
            counts["positive_integer_horizon_checks"] += 1
        assert sum(endpoint.values()) == N
        assert odds == Counter({j: math.comb(s, j) for j in range(1, s+1)})
        counts["exact_binomial_prefix_histograms"] += 1
        center = ((3**s).bit_length()-1)//2
        widths = sorted({0, s//2, s, *(max(0, center+h) for h in (-6, -3, 0, 3, 6))})
        codes = {x: parity_code(x, max(widths)) for x in endpoint}
        for L in widths:
            M = 2**L
            future, marked, total_odd = Counter(), Counter(), Counter()
            for x, multiplicity in endpoint.items():
                future[codes[x] % M] += multiplicity
            for (j, x), multiplicity in joint_endpoint.items():
                code = codes[x] % M
                marked[j, code] += multiplicity
                total_odd[j+code.bit_count()] += multiplicity
            observed = uniform_distance(future, N, M)
            # Exact support-event bound: positive states 1,...,3^h-1.
            cumulative, lower = 0, F(0)
            for h in range(s+1):
                cumulative += math.comb(s, h)
                positive_probability = F(cumulative-1, N)
                bound = positive_probability-F(3**h-1, M)
                paper_bound = F(cumulative, 2**s)-F(1, 2**s)-F(3**h, M)
                assert observed >= bound >= paper_bound
                lower = max(lower, bound)
                counts["support_event_lower_bounds"] += 1
            total_modulus = 2**(s+L)
            overlap = sum(min(c*total_modulus, N*math.comb(s+L, j))
                          for j, c in total_odd.items())
            count_tv = F(N*total_modulus-overlap, N*total_modulus)
            joint_overlap = sum(min(c*total_modulus, N*math.comb(s, j))
                                for (j, _code), c in marked.items())
            joint_tv = F(N*total_modulus-joint_overlap, N*total_modulus)
            assert observed <= joint_tv and count_tv <= joint_tv
            # Direct integer replay checks the endpoint compression independently.
            for start in range(1, min(129, 2**s)):
                x, j = start, 0
                for _ in range(s+L):
                    j += x & 1
                    x = shortcut(x)
                assert total_odd[j] > 0
                z, earlier_odds = start, 0
                for _ in range(s):
                    earlier_odds += z & 1
                    z = shortcut(z)
                assert parity_code(z, L) == codes[z] % M
                assert j == earlier_odds+(codes[z] % M).bit_count()
                counts["direct_continuation_replays"] += 1
            beta = math.log2(3)
            normalized = (L-beta*s/2)/(beta*math.sqrt(s)/2)
            gaussian = .5*(1+math.erf(normalized/math.sqrt(2)))
            rows.append({"s": s, "L": L, "starts": N,
                         "distinct_horizon_states": len(endpoint),
                         "marginal_tv_exact": str(observed),
                         "support_lower_bound_exact": str(lower),
                         "joint_count_block_tv_exact": str(joint_tv),
                         "total_odd_count_tv_exact": str(count_tv),
                         "illustration_only": {"marginal_tv": float(observed),
                                               "gaussian_profile": gaussian,
                                               "normalized_width": normalized}})
        print(f"checked all {N} positive starts at binary height {s}", flush=True)
    return {"heights": heights, "counts": dict(counts), "rows": rows,
            "elapsed_seconds": round(time.monotonic()-started, 3),
            "scope": "Finite exact identities and bounds; Gaussian comparisons do not verify a limit."}


def ascent_support_certificates():
    """Counts, not enumerations, of rare fixed-total valuation words."""
    assert 3**5 < 2**8
    assert (5**5*3**3)**4 > 2**65
    rows = []
    for t in (128, 256, 512, 1024, 2048):
        n = 1
        while 3**n < 2**t:
            n += 1
        m = t//128
        words, fibre = math.comb(t-1, n-1), 3**(n-m)
        assert 3**(n-1) < 2**t <= 3**n and 8*n > 5*t
        assert 1 <= m <= n and 128*m <= t
        assert math.comb(t, n)*5**n*3**(t-n) <= 8**t
        assert words**32 < 2**(31*t)
        assert words**64*2**t <= fibre**64
        exact_lower = 1-F(words, fibre)
        simpler_lower = 1-F(1, 2**(t//64))
        assert exact_lower >= simpler_lower > 0
        rows.append({"total_t": t, "odd_count_n": n, "coarse_level_m": m,
                     "word_count": str(words), "fine_fibre_size": str(fibre),
                     "conditional_tv_lower_exact": str(exact_lower),
                     "conditional_tv_lower_power_certificate": str(simpler_lower)})
    return {"exact_constant_comparisons": 2, "rows": rows,
            "scope": "Support-count obstruction to conditional ternary smoothing, "
                     "not a bound on conditional binary continuation."}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-height", type=int, default=20)
    args = ap.parse_args()
    assert 8 <= args.max_height <= 24
    parent = authenticate()
    finite = marked_checks()
    heights = sorted({8, *range(12, args.max_height+1, 4), args.max_height})
    profile = support_and_profile_checks(heights)
    report = {
        "status": "passed", "collatz_status": "unresolved",
        "scope": "Exact finite marked transfer and support bounds; reused authenticated kernel "
                 "arithmetic. All asymptotic upper bounds retain the project's written joint "
                 "mixing extension. No new kernel probability proof or external theorem replay.",
        "dependencies": parent, "fixed_total_and_marked": finite,
        "integer_support_and_profile": profile,
        "ascent_support": ascent_support_certificates(),
        "written_analytic_premise": {
            "source": "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md, Proposition 2.3",
            "normalization": "Half L1 oscillation of P(F_n=r,A_n=t), without division by P(A_n=t).",
            "kernel_verified": False, "independently_reviewed_this_turn": False,
            "external_basis": "Tao's paired Fourier and collision estimates; "
                              "the marked extension is local written mathematics."},
        "verified_at_utc": datetime.now(timezone.utc).isoformat()}
    paths = ["verify_integer_horizon_transition.py", "docs/INTEGER-HORIZON-TRANSITION.md",
             "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/CLOCKED-PROGRESSION-MIXING.md",
             "lean/ProfiniteErgodicity.lean", "lean/HorizonTransfer.lean",
             "results/profinite-ergodicity/verification.json",
             "results/horizon-transfer/verification.json",
             "results/clocked-progression-mixing/verification.json"]
    report["sha256"] = {path: sha(ROOT / path) for path in paths}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"],
                      "marked": finite["counts"], "integers": profile["counts"]}, indent=2))


if __name__ == "__main__":
    main()
