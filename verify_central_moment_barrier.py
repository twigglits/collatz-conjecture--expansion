#!/usr/bin/env python3
"""Exact finite checks for the written central-mark transfer obstruction.

No finite enumeration establishes the real moment theorem or the large
target set's existence. Those arguments are supplied in the companion note.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
from itertools import product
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
OUT = ROOT / "results/central-moment-barrier"
SOURCE = ROOT / "lean/CentralMomentBarrier.lean"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def integer_sha(n):
    return hashlib.sha256(n.to_bytes((n.bit_length()+7)//8, "big")).hexdigest()


def parents():
    counts = {}
    for name in ("power-saving-descent", "coefficient-stopping"):
        p = json.loads((ROOT/"results"/name/"verification.json").read_text())
        assert p["status"] == "passed"
        for path, digest in p["sha256"].items():
            assert sha(ROOT/path) == digest, path
        counts[name] = len(p["sha256"])
    return counts


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source
    roots = re.findall(r"^theorem (\w+)", source, re.M)
    assert len(roots) == 10
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="central-moment-barrier-") as tmp:
        folder = Path(tmp)
        p = subprocess.run([lean, "-j", str(threads), "-o",
                            str(folder/"CentralMomentBarrier.olean"), str(SOURCE)],
                           cwd=ROOT, text=True, capture_output=True)
        assert p.returncode == 0 and not (p.stdout+p.stderr).strip(), p.stdout+p.stderr
        audit = folder/"Audit.lean"
        audit.write_text("import CentralMomentBarrier\n"+"".join(
            f"#print axioms CentralMomentBarrier.{name}\n" for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder,
                           env=dict(os.environ, LEAN_PATH=tmp),
                           text=True, capture_output=True)
        assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        p.stdout, re.M)
    axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                         if a.strip()) for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(used) <= ALLOWED for used in axioms.values())
    assert axioms["explicit_polynomial_failure"] == []
    (OUT/"axioms.txt").write_text(p.stdout)
    return {"version": version, "roots": len(roots), "axioms": axioms,
            "native_evaluation": False, "elapsed_seconds": round(time.monotonic()-start, 3)}


def outer_residue(word, modulus):
    total = 0
    value = 0
    for i, a in enumerate(word):
        total += a
        value += 3**i*pow(2, -total, modulus)
    return value % modulus


def bounded_profiles(B, depth):
    profile = Counter({(0, 0): 1})
    profiles = [profile]
    for m in range(1, depth+1):
        q = 3**m
        inv = {a: pow(2, -a, q) for a in range(1, B+1)}
        nxt = Counter()
        for (u, r), count in profile.items():
            for a in range(1, B+1):
                nxt[u+a, (3*r+1)*inv[a] % q] += count
        profile = nxt
        profiles.append(profile)
    return profiles


def fourth_root_interval(x, scale):
    y = isqrt(isqrt(x*scale**4))
    return y, y if y**4 == x*scale**4 else y+1


def moment_9_over_4(weights, q, denominator):
    """Rigorous rational enclosure of q^(5/4) sum(w^(9/4))/D^(9/4)."""
    scale = 1 << 40
    low = high = 0
    for w in weights:
        a, b = fourth_root_interval(w, scale)
        low += w*w*a
        high += w*w*b
    qlow, qhigh = fourth_root_interval(q**5, scale)
    dlow, dhigh = fourth_root_interval(denominator**9, scale)
    return F(qlow*low, scale*dhigh), F(qhigh*high, scale*dlow)


def bounded_moments(B=3, depth=8):
    profiles = bounded_profiles(B, depth)
    rows = []
    total_words = 0
    prior_third = F(1)
    prior_hi = F(1)
    R3 = 9*sum(F(1, 2**(3*a)) for a in range(1, B+1))
    for m in range(1, depth+1):
        q, denominator = 3**m, 2**(B*m)
        independent = Counter()
        for word in product(range(1, B+1), repeat=m):
            independent[sum(word), outer_residue(word, q)] += 1
        assert independent == profiles[m]
        total_words += B**m
        weights = [0]*q
        for (u, r), count in profiles[m].items():
            weights[r] += count*2**(B*m-u)
        assert F(sum(weights), denominator) == (1-F(1, 2**B))**m
        third = F(q*q*sum(w**3 for w in weights), denominator**3)
        assert third >= R3*prior_third
        lo, hi = moment_9_over_4(weights, q, denominator)
        assert lo >= F(33, 32)*prior_hi
        assert lo >= F(33, 32)**m
        rows.append({"depth": m, "bounded_words": B**m,
                     "nonzero_residues": sum(w > 0 for w in weights),
                     "mass": str(F(sum(weights), denominator)),
                     "third_moment": str(third),
                     "p_9_over_4_lower": str(lo), "p_9_over_4_upper": str(hi),
                     "p_9_over_4_decimal_illustration": float((lo+hi)/2)})
        prior_third, prior_hi = third, hi
    return profiles, {"gap_cap": B, "max_depth": depth,
                      "independently_enumerated_words": total_words, "rows": rows}


def central_tails():
    cases = ratios = 0
    minimum_scaled = None
    for B in range(2, 7):
        for m in range(2, 17):
            for extra in (0, m):
                n = B*B*m*m+extra
                r, D = n-m, B*m
                assert 2*(D+1) <= r and D*D+3*D <= 2*r
                center = F(comb(2*r-1, r-1), 2**(2*r))
                assert center >= F(1, 4*r+2)
                for h in range(D):
                    forward = F(2*r+h, 2*r+2*h+2)
                    backward = F(2*(r-h), 2*r-h-1)
                    lower = 1-F(h+2, r)
                    assert lower >= F(1, 2)
                    assert forward >= lower and backward >= lower
                    ratios += 2
                for u in range(m, B*m+1):
                    v = 2*n-u
                    mass = F(comb(v-1, r-1), 2**v)
                    assert mass > F(1, 9*(4*n+2))
                    scaled = mass*(4*n+2)
                    minimum_scaled = scaled if minimum_scaled is None else min(minimum_scaled, scaled)
                    cases += 1
    return {"exact_central_total_checks": cases, "exact_ratio_checks": ratios,
            "minimum_scaled_tail": str(minimum_scaled),
            "minimum_scaled_tail_decimal_illustration": float(minimum_scaled)}


def linear_scale_tails():
    """Check the rational product behind the exponential-cost estimate."""
    scales = comparisons = 0
    for B in range(2, 7):
        for m in range(1, 17):
            n = (4*B+4)*m
            r, D = n-m, B*m
            assert 2*(D+1) <= r
            center = F(comb(2*r-1, r-1), 2**(2*r))
            lower_product = F(1)
            for h in range(D):
                lower_product *= 1-F(h+2, r)
                forward = F(comb(2*r+h, r-1), 2**(2*r+h+1))
                backward = F(comb(2*r-h-2, r-1), 2**(2*r-h-1))
                assert forward >= center*lower_product
                assert backward >= center*lower_product
                assert center*lower_product >= lower_product/(4*n+2)
                comparisons += 2
            scales += 1
    return {"linear_scale_pairs": scales,
            "two_sided_tail_comparisons": comparisons,
            "scale_rule": "B=2..6, m=1..16, n=(4B+4)m",
            "scope": "Exact rational products. Their logarithmic bound and "
                     "the exponential-in-depth conclusion remain written."}


def compositions(total, n):
    if n == 1:
        yield (total,)
    else:
        for a in range(1, total-n+2):
            for rest in compositions(total-a, n-1):
                yield (a,)+rest


def canonical_replay(outer_word):
    """Construct the chronological word, then replay the actual integer."""
    word = tuple(reversed(outer_word))
    n, t, G, total = len(word), sum(word), 0, 0
    for a in word:
        G = 3*G+(1 << total)
        total += a
    q, M = 3**n, 1 << (t+1)
    x = (((1 << t)-G)*pow(q, -1, M)) % M
    assert 0 < x < M and x & 1
    assert (q*x+G) % (1 << t) == 0
    y = (q*x+G)//(1 << t)
    assert y & 1 and y < 2*q
    assert y % q == outer_residue(outer_word, q)
    z = x
    for a in word:
        assert z & 1
        z = (3*z+1)//2
        for _ in range(a-1):
            assert z % 2 == 0
            z //= 2
        assert z & 1
    assert z == y
    return t, x.bit_length(), y


def central_marginals():
    words = identities = steps = 0
    rows = []
    for n in range(2, 10):
        t, m = 2*n, min(4, n-1)
        q = 3**m
        full = Counter()
        for word in compositions(t, n):
            residue = outer_residue(word, q)
            full[residue] += 1
            count, _, y = canonical_replay(word)
            assert y % q == residue
            words += 1
            steps += count
        factored = Counter()
        r = n-m
        for u in range(m, t-r+1):
            extension_count = comb(t-u-1, r-1)
            for prefix in compositions(u, m):
                factored[outer_residue(prefix, q)] += extension_count
        assert factored == full
        assert sum(full.values()) == comb(2*n-1, n-1)
        identities += len(full)
        rows.append({"n": n, "coarse_depth": m, "central_words": sum(full.values())})
    return {"enumerated_central_words": words, "coarse_residue_identities": identities,
            "actual_shortcut_steps": steps, "rows": rows}


def embedded_prefixes(profiles, B=3):
    rows = []
    inequalities = replays = steps = 0
    for m in range(2, len(profiles)):
        n = B*B*m*m+m
        r, q, denominator = n-m, 3**m, 1 << (2*n)
        weights, embedded = [0]*q, [0]*q
        for (u, residue), count in profiles[m].items():
            weights[residue] += count*2**(B*m-u)
            embedded[residue] += count*comb(2*n-u-1, r-1)
        assert sum(embedded) <= comb(2*n-1, n-1)
        for w, count in zip(weights, embedded):
            assert count*9*(4*n+2)*2**(B*m) >= w*denominator
            inequalities += 1
        # An explicit target set for each small sample: the best initial
        # segment after sorting the rigorous embedded mass lower bounds.
        ordered = sorted(range(q), key=lambda a: (-embedded[a], a))
        cumulative = best_num = best_k = 0
        best_den = 1
        for k, a in enumerate(ordered, 1):
            cumulative += embedded[a]
            numerator = cumulative**5
            if numerator*best_den > best_num*k**3:
                best_num, best_den, best_k = numerator, k**3, k
        lower_K5 = F(q**3*best_num, denominator**5*best_den)
        target = ordered[:best_k]
        # Selected ordinary starts can be hundreds of bits long. Their
        # tail compositions are explicit, rather than inferred from a law.
        prefixes = [tuple([a]*m) for a in range(1, B+1)]
        prefixes += [tuple(1+(i+shift) % B for i in range(m)) for shift in range(B)]
        for prefix in sorted(set(prefixes)):
            tail = [2]*r
            difference = 2*m-sum(prefix)
            for i in range(abs(difference)):
                tail[i] += 1 if difference > 0 else -1
            word = prefix+tuple(tail)
            assert len(word) == n and sum(word) == 2*n
            count, _, y = canonical_replay(word)
            assert y % q == outer_residue(prefix, q)
            replays += 1
            steps += count
        rows.append({"m": m, "n": n, "source_bits": 2*n+1,
                     "embedded_mass": str(F(sum(embedded), denominator)),
                     "central_mark_mass": str(F(comb(2*n-1, n-1), denominator)),
                     "selected_target_classes": best_k, "coarse_classes": q,
                     "target_sha256": hashlib.sha256(json.dumps(target).encode()).hexdigest(),
                     "transfer_K_power_5_lower_numerator_sha256": integer_sha(lower_K5.numerator),
                     "transfer_K_power_5_lower_denominator_sha256": integer_sha(lower_K5.denominator),
                     "transfer_K_lower_decimal_illustration": float(lower_K5)**0.2})
    return {"pointwise_embedding_checks": inequalities, "selected_actual_replays": replays,
            "selected_actual_shortcut_steps": steps, "rows": rows}


def constants():
    assert 119**4 > 2*100**4 and 131**4 < 3*100**4
    w = F(25, 119)
    R = F(393, 100)*(w+w*w+w*w*w)
    assert R == F(6980073, 6740636) and R > F(33, 32)
    assert 10**4 < 3**9
    m, n = 4096, 150999040
    assert n == 9*m*m+m
    left = 32**(4*m)*(27*(4*n+2)*n)**9
    right = 33**(4*m)
    assert left < right
    return {"rational_moment_multiplier_lower": str(R), "chosen_lower": "33/32",
            "explicit_m": m, "explicit_n": n, "source_horizon": 2*n+1,
            "large_integer_left_bits": left.bit_length(), "large_integer_right_bits": right.bit_length(),
            "large_integer_left_sha256": integer_sha(left), "large_integer_right_sha256": integer_sha(right),
            "scope": "Arithmetic margins only. The existence of a target set violating the "
                     "3/5 estimate follows from the written moment argument, not enumeration."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"))
    parser.add_argument("--threads", type=int, default=16)
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    authenticated = parents()
    build = kernel(args.lean, args.threads)
    print("Ten kernel arithmetic roots passed; no native evaluation.", flush=True)
    margins = constants()
    profiles, moments = bounded_moments()
    tails = central_tails()
    linear_tails = linear_scale_tails()
    print("Bounded-gap moments and exact central-total bounds passed.", flush=True)
    central = central_marginals()
    embedded = embedded_prefixes(profiles)
    report = {"status": "passed", "collatz_status": "unresolved",
              "scope": "Finite exact checks for a written arbitrary-target transfer obstruction. "
                       "The real moment proof and the asymptotic theorem are not kernel formalized.",
              "kernel": build, "authenticated_context_records": authenticated,
              "native_inputs_to_new_theorem": False,
              "constants": margins, "bounded_moments": moments, "central_tails": tails,
              "linear_scale_tails": linear_tails,
              "central_marginals": central, "embedded_prefixes": embedded,
              "verified_at_utc": datetime.now(timezone.utc).isoformat()}
    paths = ["lean/CentralMomentBarrier.lean", "verify_central_moment_barrier.py",
             "docs/CENTRAL-MOMENT-BARRIER.md", "results/central-moment-barrier/axioms.txt",
             "lean/SyracuseEnergy.lean", "lean/ProfiniteErgodicity.lean",
             "results/power-saving-descent/verification.json",
             "results/coefficient-stopping/verification.json"]
    report["sha256"] = {name: sha(ROOT/name) for name in paths}
    (OUT/"verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": "passed", "kernel_roots": build["roots"],
                      "bounded_words": moments["independently_enumerated_words"],
                      "central_words": central["enumerated_central_words"],
                      "central_tail_checks": tails["exact_central_total_checks"],
                      "linear_tail_checks": linear_tails["two_sided_tail_comparisons"],
                      "embedding_checks": embedded["pointwise_embedding_checks"],
                      "actual_shortcut_steps": central["actual_shortcut_steps"]+
                                               embedded["selected_actual_shortcut_steps"]}, indent=2))


if __name__ == "__main__":
    main()
