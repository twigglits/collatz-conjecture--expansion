#!/usr/bin/env python3
"""Finite checks supporting the written record-minimum descent argument.

The real probability assembly and asymptotic conclusion remain written.
No finite enumeration proves Collatz or the full analytic theorem.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/record-minimum-transfer"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
SOURCE = ROOT / "lean/RecordMinimumTransfer.lean"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    counts = {}
    for name in ("power-saving-descent", "central-moment-barrier"):
        r = json.loads((ROOT / "results" / name / "verification.json").read_text())
        assert r["status"] == "passed"
        for path, digest in r["sha256"].items():
            assert sha(ROOT / path) == digest, path
        counts[name] = len(r["sha256"])
    return counts


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source
    roots = re.findall(r"^theorem (\w+)", source, re.M)
    assert len(roots) == 21
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="record-minimum-transfer-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in ("SyracuseEnergy", "RecordMinimumTransfer"):
            p = subprocess.run(
                [lean, "-j", str(threads), "-o", str(folder/(module+".olean")),
                 str(ROOT/"lean"/(module+".lean"))],
                cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not (p.stdout+p.stderr).strip(), p.stdout+p.stderr
        audit = folder/"Audit.lean"
        audit.write_text("import RecordMinimumTransfer\n"+"".join(
            f"#print axioms RecordMinimumTransfer.{name}\n" for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env,
                           capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        p.stdout, re.M)
    axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                         if a.strip()) for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(used) <= ALLOWED for used in axioms.values())
    (OUT/"axioms.txt").write_text(p.stdout)
    return {"version": version, "roots": len(roots), "axioms": axioms,
            "native_evaluation": False, "elapsed_seconds": round(time.monotonic()-start, 3)}


def T(x):
    return (3*x+1)//2 if x & 1 else x//2


def compositions(total, n):
    if n == 1:
        yield (total,)
    else:
        for a in range(1, total-n+2):
            for rest in compositions(total-a, n-1):
                yield (a,)+rest


def numerator(word):
    value = partial = 0
    for a in word:
        value = 3*value+(1 << partial)
        partial += a
    return value


def suffix_contracting(word):
    total = 0
    power3 = 1
    for a in reversed(word):
        total += a
        power3 *= 3
        if power3 > 1 << total:
            return False
    return True


def word_checks(max_total):
    all_words = selected = fibres = target_sets = 0
    rows = []
    worst = F(0)
    for t in range(1, max_total+1):
        depth_selected = 0
        for n in range(1, t+1):
            P, Q = 1 << t, 3**n
            by_residue = defaultdict(list)
            for word in compositions(t, n):
                all_words += 1
                if not suffix_contracting(word):
                    continue
                G = numerator(word)
                assert 3*G <= n*P
                # Check the sum in reversed order independently.
                partial = 0
                real_offset = F(0)
                for j, a in enumerate(reversed(word)):
                    partial += a
                    term = F(3**j, 1 << partial)
                    assert term <= F(1, 3)
                    real_offset += term
                assert real_offset == F(G, P)
                by_residue[G % Q].append(G)
                selected += 1
                depth_selected += 1
            for values in by_residue.values():
                values.sort()
                assert len(set(values)) == len(values)
                assert all(j*Q <= v for j, v in enumerate(values))
                assert 3*Q*len(values) <= 3*Q+n*P
                worst = max(worst, F(3*Q*len(values), 3*Q+n*P))
                fibres += 1
            hits = 0
            for k, size in enumerate(sorted(map(len, by_residue.values()), reverse=True), 1):
                hits += size
                assert 3*Q*hits <= (3*Q+n*P)*k
                target_sets += 1
        rows.append({"total": t, "suffix_contracting_words": depth_selected})
    return {"max_total": max_total, "all_positive_words": all_words,
            "suffix_contracting_words": selected, "nonempty_fibres": fibres,
            "extremal_target_sets": target_sets, "worst_cap_ratio": str(worst),
            "rows": rows}


def odd_prefix(x, s):
    orbit = [x]
    for _ in range(s):
        orbit.append(T(orbit[-1]))
    odd = [(t, z) for t, z in enumerate(orbit[:s]) if z & 1]
    assert odd and odd[0] == (0, x)
    word = []
    records = []
    best = x
    for n in range(1, len(odd)):
        t, z = odd[n]
        word.append(t-odd[n-1][0])
        if z < best:
            G = numerator(word)
            P, Q = 1 << t, 3**n
            assert P*z == Q*x+G
            assert all(z < earlier for _, earlier in odd[:n])
            assert suffix_contracting(word)
            assert 3*G <= n*P and Q < P
            B = Q*(1 << (s-t))
            Y = B+n
            sigma = (Y-1).bit_length()
            assert B <= 2*z and z < Y <= 1 << sigma
            assert 1 << sigma < 2*Y
            assert B < 1 << s
            # Exact coefficient in the annular transfer bound.
            factor = F(1 << (sigma+1), 1 << s)*(1+F(n*P, 3*Q))
            assert factor <= 4*s*s
            records.append((n, t, z, G, sigma))
            best = z
    n_last, t_last = len(odd)-1, odd[-1][0]
    d_last = s-t_last
    last_z = odd[-1][1]
    assert last_z < 3**n_last*(1 << d_last)
    good = n_last <= 11*s//20 and d_last <= (s+19)//20
    if good and s > 64:
        assert records
        assert records[-1][4] <= 15*s//16+4
    return records, good, orbit


def annular_records(max_height):
    starts = steps = record_count = fibres = target_sets = 0
    selected_count = 0
    rows = []
    for s in range(2, max_height+1):
        by_mark = defaultdict(lambda: defaultdict(list))
        at_depth = 0
        for x in range((1 << (s-1))+1, 1 << s, 2):
            records, good, _ = odd_prefix(x, s)
            starts += 1
            steps += s
            record_count += len(records)
            at_depth += len(records)
            for n, t, z, G, _ in records:
                by_mark[n, t][z].append(G)
            if records:
                selected_count += 1
                if good:
                    assert records[-1][4] <= 15*s//16+4
        for (n, t), images in by_mark.items():
            P, Q = 1 << t, 3**n
            for z, corrections in images.items():
                corrections.sort()
                assert len(set(corrections)) == len(corrections)
                assert len({G % Q for G in corrections}) == 1
                assert all(k*Q <= G for k, G in enumerate(corrections))
                assert 3*Q*len(corrections) <= 3*Q+n*P
                fibres += 1
            hits = 0
            for k, size in enumerate(sorted(map(len, images.values()), reverse=True), 1):
                hits += size
                assert 3*Q*hits <= (3*Q+n*P)*k
                target_sets += 1
        rows.append({"source_height": s, "record_entries": at_depth,
                     "record_marks": len(by_mark)})
    return {"max_height": max_height, "odd_annular_sources": starts,
            "shortcut_steps": steps, "strict_odd_records": record_count,
            "sources_with_a_record": selected_count, "image_fibres": fibres,
            "extremal_target_sets": target_sets, "rows": rows}


def larger_sources():
    rng = random.Random(20261121)
    sources = steps = good_count = records_count = 0
    rows = []
    for s in (65, 80, 128, 256, 512, 1024):
        lo, hi = 1 << (s-1), 1 << s
        values = {lo+1, lo+3, lo+5, hi-1, hi-3, hi-5}
        values.update(lo | rng.getrandbits(s-1) | 1 for _ in range(256))
        good_at_s = 0
        for x in sorted(values):
            records, good, _ = odd_prefix(x, s)
            sources += 1
            steps += s
            records_count += len(records)
            if good:
                good_count += 1
                good_at_s += 1
                assert records and records[-1][4] < s
                assert records[-1][4] <= 15*s//16+4
        rows.append({"source_bits": s, "sources": len(values), "good_sources": good_at_s})
    return {"scope": "Selected large ordinary integer sources, not interval verification",
            "sources": sources, "shortcut_steps": steps, "good_sources": good_count,
            "strict_odd_records": records_count, "rows": rows}


def stage_checks(max_height=13):
    horizons = (0, 3, 9, 27)
    needed = sorted(set(horizons) | {K+s for K in horizons for s in range(2, max_height+1)})
    # Strict records have B<X and n<=s, hence sigma<=s+1 here.
    limit = 1 << (max_height+1)
    minima = {}
    for x in range(1, limit, 2):
        z = low = x
        row = []
        for i in range(needed[-1]+1):
            if i in needed:
                row.append(low)
            z = T(z)
            low = min(low, z)
        minima[x] = dict(zip(needed, row))
    per_mark = full = dynamic = proper = 0
    for s in range(2, max_height+1):
        den = 1 << (s-2)
        data = []
        for x in range((1 << (s-1))+1, 1 << s, 2):
            records, good, _ = odd_prefix(x, s)
            # At small heights, no-record sources are kept in the error.
            # The written s>64 argument removes this extra condition.
            selected = records[-1] if records and good else None
            data.append((x, selected))
        for K in horizons:
            for y in sorted({0, 1, 2, 1 << (s//2), 1 << (s-2), 1 << (s-1)}):
                targets = {}
                for sigma in range(1, s+2):
                    targets[sigma] = sum(minima[z][K] > y
                                         for z in range(1, 1 << sigma, 2))
                bad = sum(record is None for _, record in data)
                hits = Counter()
                marks = {}
                for x, record in data:
                    if record is None:
                        continue
                    n, t, z, _, sigma = record
                    assert minima[x][K+s] <= minima[z][K]
                    dynamic += 1
                    hits[n, t] += minima[z][K] > y
                    marks[n, t] = sigma
                rhs = F(bad, den)
                for (n, t), sigma in marks.items():
                    Q, P = 3**n, 1 << t
                    target_count = targets[sigma]
                    assert 3*Q*hits[n, t] <= (3*Q+n*P)*target_count
                    rhs += F((3*Q+n*P)*target_count, 3*Q*den)
                    per_mark += 1
                    proper += 0 < hits[n, t] and target_count < 1 << (sigma-1)
                survivors = sum(minima[x][K+s] > y for x, _ in data)
                assert F(survivors, den) <= rhs
                max_density = max(F(targets[sigma], 1 << (sigma-1))
                                  for sigma in range(1, min(s+1, 15*s//16+4)+1))
                assert rhs <= F(bad, den)+4*s**4*max_density
                full += 1
    return {"max_height": max_height, "horizons": list(horizons),
            "per_mark_transfer_bounds": per_mark, "proper_nonempty_targets": proper,
            "record_clock_comparisons": dynamic, "summed_stage_bounds": full,
            "scope": "Exact finite stage inequalities; no-record sources enter the "
                     "finite error at these heights below the asymptotic theorem's range."}


def tails(max_height=2048):
    comparisons = 0
    row = [1]
    for s in range(2, max_height+1):
        row = [1]+[row[k-1]+row[k] for k in range(1, len(row))]+[1]
        h = 11*s//20
        mass = sum(row[h+1:])
        assert 11**s*mass**20 <= 10**s*2**(20*(s-1))
        comparisons += 1
    assert 11*10**20 < 10*9**9*11**11
    assert 3**5 < 2**8 and 93*16 < 15*100
    return {"max_height": max_height, "binomial_tail_comparisons": comparisons,
            "scope": "Exact rational comparison after raising to power20; "
                     "conversion to an exponential uses the written logarithm inequality."}


def first_passages(max_height=15):
    pairs = steps = distinct_values = fixed_classes = time_targets = target_sets = 0
    unrestricted_cases = 0
    selected_horizons = (1, 2, 4, 8, 16, 32, 64, 128, 256)
    rows = []
    for s in range(3, max_height+1):
        X = 1 << s
        depth_pairs = 0
        for mu in range(1, s):
            h = 1 << mu
            classes = Counter()
            by_time = defaultdict(Counter)
            for x in range(X//2, X):
                z, u = x, 0
                odd_values = []
                seen = set()
                top = bottom = 1
                while z >= h:
                    assert u < 2048, (s, mu, x)
                    assert z not in seen
                    seen.add(z)
                    if z & 1:
                        odd_values.append(z)
                        top *= 3*z+1
                        bottom *= 3*z
                    z = T(z)
                    u += 1
                y, k = z, len(odd_values)
                assert h <= 2*y < 2*h
                assert all(h+i <= v for i, v in enumerate(sorted(odd_values)))
                assert 3*h*top <= (3*h+k)*bottom
                assert bottom*(1 << u)*y == top*3**k*x
                assert 3**k*x <= (1 << u)*y
                assert 3*h*(1 << u)*y <= (3*h+k)*3**k*x
                classes[u, k, y] += 1
                by_time[u][y] += 1
                pairs += 1
                depth_pairs += 1
                steps += u
                distinct_values += k
            for (u, k, y), count in classes.items():
                # Common interval [X_k/(1+u/(3h)), X_k] for this count.
                assert (3*h+u)*3**k*(count-1) <= u*(1 << u)*y
                fixed_classes += 1
            for u, counts in by_time.items():
                for y, count in counts.items():
                    assert 2*h*count <= 3*u*X
                    time_targets += 1
            for N in selected_horizons:
                counts = Counter()
                for u, values in by_time.items():
                    if u <= N:
                        counts.update(values)
                hits = 0
                for size, count in enumerate(sorted(counts.values(), reverse=True), 1):
                    hits += count
                    assert h*hits <= 2*N*N*X*size
                    target_sets += 1
                    unrestricted_cases += N > h
        rows.append({"source_height": s, "start_threshold_pairs": depth_pairs})
    return {"max_height": max_height, "start_threshold_pairs": pairs,
            "shortcut_steps": steps, "distinct_odd_inputs": distinct_values,
            "fixed_time_count_target_classes": fixed_classes,
            "fixed_time_target_bounds": time_targets,
            "extremal_target_sets": target_sets,
            "target_sets_with_horizon_above_threshold": unrestricted_cases,
            "horizons": list(selected_horizons), "rows": rows}


def stage_sum_checks():
    rows = []
    for zeta in (F(1, 20), F(1, 10)):
        a_upper = F(8, 5)*(F(1, 2)+zeta)
        minimum_m = 1+3/(1-a_upper)
        for s in (128, 256, 1024, 4096):
            for m in (32, 80, 128, 512):
                if m >= s or m < minimum_m:
                    continue
                scales = [s]
                while scales[-1] > m:
                    v = (F(1, 2)+zeta)*(scales[-1]-1)
                    k = v.numerator//v.denominator
                    nxt = (3**k-1).bit_length()+2
                    assert nxt < scales[-1]
                    scales.append(nxt)
                horizon = sum(size-1 for size in scales[:-1])
                cap = 3*s/(1-a_upper)
                N_s = (cap.numerator+cap.denominator-1)//cap.denominator
                assert horizon <= N_s
                exponents = [size-1 for size in scales[:-1]]
                assert len(exponents) == len(set(exponents)) and min(exponents) >= m
                # The geometric-tail algebra holds for every 0<rho<1.
                # These rational choices are not substituted for e^(-2*zeta^2).
                for rho in (F(9, 10), F(10, 11)):
                    tail = sum(rho**v for v in exponents)
                    assert tail <= rho**m/(1-rho)
                    actual = rho**exponents[0]+2*horizon**2*sum(
                        rho**v for v in exponents[1:])
                    bound = 2*N_s**2*rho**m/(1-rho)
                    assert actual <= bound
                    ratio = actual/bound
                    encoded = (ratio.numerator.to_bytes(
                        (ratio.numerator.bit_length()+7)//8, "big")+b"/"+
                        ratio.denominator.to_bytes(
                        (ratio.denominator.bit_length()+7)//8, "big"))
                    rows.append({"s": s, "m": m, "zeta": str(zeta),
                                 "stages": len(scales)-1, "rho": str(rho),
                                 "actual_horizon": horizon, "horizon_upper": N_s,
                                 "sum_to_bound_sha256": hashlib.sha256(encoded).hexdigest(),
                                 "sum_to_bound_decimal_illustration": float(ratio)})
    return {"exact_chain_sums": len(rows), "rows": rows,
            "scope": "Exact scale arithmetic and generic rational geometric-tail "
                     "algebra. Analytic probabilities and asymptotics remain written."}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"))
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-total", type=int, default=18)
    ap.add_argument("--max-height", type=int, default=18)
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    context = authenticate()
    build = kernel(args.lean, args.threads)
    print("Twenty-one kernel roots passed without native evaluation.", flush=True)
    words = word_checks(args.max_total)
    print("Complete finite word and fibre checks passed.", flush=True)
    records = annular_records(args.max_height)
    selected = larger_sources()
    print("Actual record-minimum trajectories passed.", flush=True)
    stages = stage_checks()
    passages = first_passages()
    print("First passages, including horizons above the threshold, passed.", flush=True)
    tail = tails()
    stage_sums = stage_sum_checks()
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Kernel arithmetic and exact finite checks supporting the "
                       "written record-minimum transfer and descent argument. "
                       "The real probability and asymptotic theorem are not formalized "
                       "and have no independent review.",
              "kernel": build, "authenticated_context_records": context,
              "words": words, "annular_records": records, "larger_sources": selected,
              "stages": stages, "tails": tail, "stage_sums": stage_sums,
              "first_passages": passages,
              "verified_at_utc": datetime.now(timezone.utc).isoformat()}
    paths = ["lean/RecordMinimumTransfer.lean", "verify_record_minimum_transfer.py",
             "docs/RECORD-MINIMUM-DESCENT.md", "results/record-minimum-transfer/axioms.txt",
             "lean/SyracuseEnergy.lean", "lean/ProfiniteErgodicity.lean",
             "lean/PowerSavingDescent.lean", "results/power-saving-descent/verification.json",
             "results/central-moment-barrier/verification.json"]
    report["sha256"] = {path: sha(ROOT/path) for path in paths}
    (OUT/"verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": "passed", "kernel_roots": build["roots"],
                      "selected_words": words["suffix_contracting_words"],
                      "annular_sources": records["odd_annular_sources"],
                      "strict_records": records["strict_odd_records"],
                      "large_sources": selected["sources"],
                      "summed_stages": stages["summed_stage_bounds"],
                      "exact_chain_sums": stage_sums["exact_chain_sums"]}, indent=2))


if __name__ == "__main__":
    main()
