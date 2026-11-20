"""Checks for docs/PROFINITE-ERGODICITY.md.

Scope, in decreasing strength:

1. A fresh kernel build of lean/ProfiniteErgodicity.lean and a dependency
   audit of its theorem roots (finite and algebraic identities only).
2. Exact rational arithmetic: the law of Tao's Syracuse variable modulo
   3^m for small m, its marginal consistency, support, and second moment;
   the law of the branch chain stopped after n odd letters (Lemma 3.1);
   the stationary law of the chain on finite quotients (Proposition 5.3);
   the critical diagonal identity; exact collision sums at fixed time.
3. Exact integer counting identities for invariant labellings on finite
   windows (stopping-time residues for 3x+1, basins for 3x-1), and an
   exhaustive check of the horizon identity for starts below 2^16.
4. Floating-point and statistical sanity checks, including level
   densities of tilted Syracuse laws.  These illustrate the written
   theorems.  They are not proofs and carry no asymptotic claim.

Nothing here proves the measure-theoretic statements of the note, and
nothing here proves the Collatz conjecture.
"""
import argparse
import hashlib
import json
import math
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
LEAN_SOURCE = ROOT / "lean" / "ProfiniteErgodicity.lean"
RESULT_DIR = ROOT / "results" / "profinite-ergodicity"
EXPECTED_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
ROOTS = [
    "even_class", "odd_class", "parity_class", "even_preimage",
    "odd_preimage", "preimage_classification", "iter_class",
    "iter_residue", "iter_bound", "iter_horizon", "iter_least_residue",
    "low_digits_from_quotient", "syracuse_preimage_shift",
    "invariant_iter", "invariant_transport",
    "basin_invariant", "basin_transport", "predecessor_invariant",
    "branch_translation_integer", "branch_translation_modular",
    "words_length", "weightSum_eq",
]


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ---------------------------------------------------------------- Lean

def find_lean(explicit):
    if explicit:
        return explicit
    pin = (ROOT / "lean-toolchain").read_text().strip()
    name = pin.replace("/", "--").replace(":", "---")
    candidate = Path.home() / ".elan" / "toolchains" / name / "bin" / "lean"
    if candidate.exists():
        return str(candidate)
    raise SystemExit("pinned Lean binary not found; pass --lean /path/to/lean")


def lean_checks(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    assert f"version {pin}," in version, version
    assert EXPECTED_COMMIT in version, version
    with tempfile.TemporaryDirectory(prefix="collatz-profinite-") as tmp:
        olean = Path(tmp) / "ProfiniteErgodicity.olean"
        command = [lean, "-j", str(threads), "-o", str(olean), str(LEAN_SOURCE)]
        start = time.time()
        build = subprocess.run(command, cwd=ROOT, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        elapsed = round(time.time() - start, 3)
        assert build.returncode == 0 and build.stdout.strip() == "", build.stdout
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(
            "import ProfiniteErgodicity\n" +
            "".join(f"#print axioms ProfiniteErgodicity.{r}\n" for r in ROOTS))
        out = subprocess.run([lean, str(audit)], cwd=tmp, text=True,
                             env={"LEAN_PATH": tmp, "PATH": "/usr/bin:/bin"},
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert out.returncode == 0, out.stdout
        found = re.findall(
            r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            out.stdout, re.M)
        report = {}
        for name, axioms in found:
            used = sorted(a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip())
            assert set(used) <= ALLOWED_AXIOMS, (name, used)
            report[name.split(".")[-1]] = used
        assert sorted(report) == sorted(ROOTS), sorted(set(ROOTS) ^ set(report))
        source_text = LEAN_SOURCE.read_text()
        for banned in ("sorry", "native_decide", "axiom ", "unsafe ", "admit"):
            assert banned not in source_text, banned
    return {
        "lean_version": version,
        "source": "lean/ProfiniteErgodicity.lean",
        "source_sha256": sha256(LEAN_SOURCE),
        "compile_command": [Path(lean).name, "-j", str(threads), "-o",
                            "<tmp>/ProfiniteErgodicity.olean",
                            "lean/ProfiniteErgodicity.lean"],
        "elapsed_seconds": elapsed,
        "theorem_roots": len(report),
        "axioms_by_root": report,
        "axiom_free_roots": sorted(r for r, a in report.items() if not a),
        "native_evaluation": False,
    }


# ------------------------------------------------- exact Syracuse laws

def syracuse_exact(max_m):
    """Exact laws of Syrac(Z/3^m Z), m = 1..max_m, by Tao's Lemma 1.12."""
    laws = [{0: Fraction(1)}]                     # level 0: a single residue
    for n in range(max_m):
        prev, mod_prev, mod = laws[-1], 3 ** n, 3 ** (n + 1)
        period = 2 * 3 ** n
        norm = 1 - Fraction(1, 2 ** period)
        law = {}
        for x in range(mod):
            if x % 3 == 0:
                continue
            total, power = Fraction(0), 1
            for a in range(1, period + 1):
                power = (2 * power) % (3 * mod)   # 2^a modulo 3^(n+2)
                value = power * x
                if value % 3 == 1:
                    y = ((value - 1) // 3) % mod_prev
                    p = prev.get(y)
                    if p:
                        total += p * Fraction(1, 2 ** a)
            if total:
                law[x] = total / norm
        laws.append(law)
    return laws


def syracuse_exact_checks(max_m):
    laws = syracuse_exact(max_m)
    rows, marginal_checks = [], 0
    for m in range(1, max_m + 1):
        law, mod = laws[m], 3 ** m
        assert sum(law.values()) == 1
        # support: every residue prime to three, and nothing else
        assert sorted(law) == [x for x in range(mod) if x % 3]
        assert all(p > 0 for p in law.values())
        # marginal consistency (Tao (1.22)): exact for every lower level
        for k in range(1, m):
            sub = {}
            for x, p in law.items():
                sub[x % 3 ** k] = sub.get(x % 3 ** k, 0) + p
            assert sub == laws[k]
            marginal_checks += 1
        second = mod * sum(p * p for p in law.values())
        peak = max(law.values()) * mod
        low = min(law.values()) * mod
        rows.append({
            "m": m,
            "squared_L2_norm": float(second),
            "max_density": float(peak),
            "min_density_on_units": float(low),
        })
    # the first level is explicit: residues 1 and 2 have masses 1/3 and 2/3
    assert laws[1] == {1: Fraction(1, 3), 2: Fraction(2, 3)}
    return laws, {"levels": max_m, "marginal_checks": marginal_checks, "rows": rows}


# ------------------------------- second moments (Proposition 2.4)

def second_moment_recursion(laws):
    """Exact check of Proposition 2.4 for every available level.

    With rho_n the level density and theta(x) = 4x + 1,
    |rho_(n+1)|^2 - |rho_n|^2 = 2 sum_{d>=1} 4^-d <rho_n, rho_n o theta^d>.
    The inner products are periodic in d with period 3^n.
    """
    rows = []
    for n in range(len(laws) - 1):
        q = 3 ** n
        rho = [q * laws[n].get(x, Fraction(0)) for x in range(q)]
        index, weight, total, first = list(range(q)), Fraction(1), Fraction(0), None
        for d in range(1, q + 1):
            index = [(4 * x + 1) % q for x in index]
            weight /= 4
            inner = sum(rho[x] * rho[index[x]] for x in range(q)) / q
            if d == 1:
                first = inner
            total += weight * inner
        assert index == list(range(q))             # theta has period 3^n modulo 3^n
        total /= 1 - Fraction(1, 4 ** q)
        increment = (3 * q * sum(p * p for p in laws[n + 1].values())
                     - q * sum(p * p for p in laws[n].values()))
        assert increment == 2 * total
        rows.append({"n": n, "increment_of_squared_L2_norm": float(increment),
                     "overlap_with_rotation": float(first)})
    return {"levels_checked": len(rows), "rows": rows}


# ------------------------------------------- stopped chain (Lemma 3.1)

def stopped_chain_check(laws, max_n):
    """Exact law, modulo 3^n, of the branch chain stopped after n odd letters.

    The word is 0^{b_1} 1 ... 0^{b_n} 1 with P(b=k) = 2^-(k+1).  After n odd
    letters the residue modulo 3^n is the affine offset alone.  It must be
    the image under y -> (3y+1)/2 of the law of Syr_{n-1}.
    """
    checked = 0
    for n in range(1, max_n + 1):
        mod = 3 ** n
        half = pow(2, -1, mod)
        period = 2 * 3 ** (n - 1)               # order of two modulo 3^n
        norm = 1 - Fraction(1, 2 ** period)
        layer = {0: Fraction(1)}
        for _ in range(n):
            following = {}
            for beta, mass in layer.items():
                current = beta
                for b in range(period):
                    image = ((3 * current + 1) * half) % mod
                    following[image] = (following.get(image, 0)
                                        + mass * Fraction(1, 2 ** (b + 1)) / norm)
                    current = (current * half) % mod
            layer = following
        predicted = {}
        for c, mass in laws[n - 1].items():
            image = ((3 * c + 1) * half) % mod
            predicted[image] = predicted.get(image, 0) + mass
        assert layer == predicted, n
        assert sum(layer.values()) == 1
        checked += len(layer)
    return {"levels": max_n, "residue_masses_compared": checked}


# ------------------------------- stationary law (Proposition 5.3)

def stationary_chain_check(laws, max_k, moduli=(1, 5, 7, 11, 35)):
    """Exact checks for the fixed-time branch chain on finite quotients.

    (a) On Z/3^k the vector (1/2) sum_j 2^-j kappa(2^j u), with kappa the
        law of (3c+1)/2 for c distributed as Syr_{k-1}, is stationary, has
        total mass one, and gives the classes 0, 1, 2 modulo three the
        masses 0, 1/3, 2/3.
    (b) On Z/(3^k M) every state reaches a state (-1, z), and the states
        (-1, z) communicate.  So there is one recurrent class.
    """
    rows = []
    for k in range(1, max_k + 1):
        mod = 3 ** k
        half = pow(2, -1, mod)
        period = 2 * 3 ** (k - 1)
        kappa = {}
        for c, mass in laws[k - 1].items():
            image = ((3 * c + 1) * half) % mod
            kappa[image] = kappa.get(image, 0) + mass
        norm = 1 - Fraction(1, 2 ** period)
        pi = {}
        for u in range(mod):
            total, point = Fraction(0), u
            for r in range(period):
                total += kappa.get(point, 0) * Fraction(1, 2 ** r)
                point = (2 * point) % mod
            if total:
                pi[u] = total / (2 * norm)
        assert sum(pi.values()) == 1
        pushed = {}
        for y, mass in pi.items():
            for image in ((y * half) % mod, ((3 * y + 1) * half) % mod):
                pushed[image] = pushed.get(image, 0) + mass / 2
        assert pushed == pi, k
        classes = [sum(v for u, v in pi.items() if u % 3 == r) for r in range(3)]
        assert classes == [0, Fraction(1, 3), Fraction(2, 3)]
        for M in moduli:
            full = mod * M
            h = pow(2, -1, full)
            targets = {y for y in range(full) if (y + 1) % mod == 0}
            back = {}
            for y in range(full):
                for image in ((y * h) % full, ((3 * y + 1) * h) % full):
                    back.setdefault(image, []).append(y)
            seen, stack = set(targets), list(targets)
            while stack:
                for y in back.get(stack.pop(), ()):
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
            assert len(seen) == full, (k, M)
            start = min(targets)
            seen, stack = {start}, [start]
            while stack:
                y = stack.pop()
                for image in ((y * h) % full, ((3 * y + 1) * h) % full):
                    if image not in seen:
                        seen.add(image)
                        stack.append(image)
            assert targets <= seen, (k, M)
        rows.append({"k": k, "support_size": len(pi),
                     "masses_modulo_three": [str(c) for c in classes]})
    return {"levels": max_k, "moduli": list(moduli), "rows": rows}


# ------------------------------------------------ the horizon identity

def horizon_identity_check(max_s, max_l):
    """Exhaustive check for every start a < 2^s, s <= max_s.

    With j odd steps and offset c (so that 2^s T^s(a) = 3^j a + c):
    T^s(a) < 3^j, T^s(a) is the least residue of c 2^-s modulo 3^j, and
    for 1 <= L <= max_l its residue modulo 2^L is -3^j floor(2^L z / 3^j)
    with z the least residue of c 2^-(s+L) modulo 3^j.
    """
    cases = 0
    for s in range(1, max_s + 1):
        for a in range(1 << s):
            x, j, c = a, 0, 0
            for t in range(s):
                if x & 1:
                    c, j, x = 3 * c + (1 << t), j + 1, (3 * x + 1) >> 1
                else:
                    x >>= 1
            q = 3 ** j
            assert (q * a + c) == x << s
            assert x < q
            if q > 1:
                assert x == (c * pow(2, -s, q)) % q
            for width in range(1, max_l + 1):
                z = (c * pow(2, -(s + width), q)) % q if q > 1 else 0
                assert (-q * ((z << width) // q)) % (1 << width) == x % (1 << width)
                cases += 1
    return {"max_s": max_s, "max_L": max_l, "cases": cases}


# ------------------------------- beyond the horizon (Proposition 8.1)

POST_HORIZON_WIDTHS = (1, 2, 4, 6, 8)


def post_horizon_check(laws, bits):
    """Structure and exact laws behind Proposition 8.1.

    Structure, for every odd N < 2^bits and every n with N < 2^(t+1), where
    t is the sum of the first n Syracuse valuations of N (so N is the least
    non-negative integer with these valuations): Y = Syr^n(N) is odd, lies
    below 2 * 3^n and is congruent to F_n modulo 3^n.  Every tuple of total
    at most bits - 1 occurs exactly once.

    Laws: the exact law, modulo 2^(L+1), of the odd lift below 2 * 3^n of
    Syrac(Z/3^n Z).
    """
    cases = 0
    for start in range(1, 1 << bits, 2):
        x, t, n, exps = start, 0, 0, []
        while True:
            y = 3 * x + 1
            a = (y & -y).bit_length() - 1
            x, t, n = y >> a, t + a, n + 1
            exps.append(a)
            if t > bits - 1:
                break
            if start < (1 << (t + 1)):
                q = 3 ** n
                assert x & 1 and x < 2 * q
                tail, value = 0, 0                 # F_n = sum 3^(n-m) 2^-(a_m+..+a_n)
                for m in range(n, 0, -1):
                    tail += exps[m - 1]
                    value += 3 ** (n - m) * pow(2, -tail, q)
                assert (x - value) % q == 0
                cases += 1
    assert cases == (1 << (bits - 1)) - 1          # compositions of 1 .. bits - 1
    rows = []
    for n in range(1, len(laws)):
        law, q = laws[n], 3 ** n
        post = []
        for width in POST_HORIZON_WIDTHS:
            modulus = 1 << (width + 1)
            cls = {}
            for x, mass in law.items():
                lift = x if x & 1 else x + q
                cls[lift % modulus] = cls.get(lift % modulus, 0) + mass
            assert all(r & 1 for r in cls) and sum(cls.values()) == 1
            target = Fraction(1, 1 << width)
            tv = sum(abs(cls.get(r, 0) - target) for r in range(1, modulus, 2)) / 2
            post.append({"L": width, "total_variation": float(tv)})
        rows.append({"n": n, "post_horizon_residues": post})
    return {"bits": bits, "least_start_cases": cases, "rows": rows}


# ----------------------------------------- fixed-time chain, exact sums

def fixed_time_collisions(max_t):
    """Exact squared L2 norm of the time-t density started from Haar.

    A word w with j odd letters sends Z_3 onto the coset beta_w + 3^j Z_3.
    The squared norm is the sum over ordered pairs of words of
    4^-t 3^min(j,j') [beta_w = beta_w' mod 3^min(j,j')].
    """
    rows = []
    for t in range(1, max_t + 1):
        cosets = {}                               # (j, beta mod 3^j) -> count
        for word in range(1 << t):
            num, j = 0, 0                         # value = (3^j y + num) / 2^t
            for i in range(t):
                if (word >> i) & 1:
                    num, j = 3 * num + (1 << i), j + 1
            beta = (num * pow(pow(2, t, 3 ** j), -1, 3 ** j)) % 3 ** j if j else 0
            cosets[(j, beta)] = cosets.get((j, beta), 0) + 1
        diagonal = Fraction(sum(math.comb(t, j) * 3 ** j for j in range(t + 1)), 4 ** t)
        assert diagonal == 1                      # critical identity
        by_level = {}
        for (j, beta), count in cosets.items():
            by_level.setdefault(j, {})[beta] = count
        total = Fraction(0)
        for j, level in by_level.items():
            mod = 3 ** j
            for jp, other in by_level.items():
                if jp < j:
                    continue
                reduced = {}
                for beta, count in other.items():
                    reduced[beta % mod] = reduced.get(beta % mod, 0) + count
                matches = sum(count * reduced.get(beta, 0) for beta, count in level.items())
                total += Fraction((1 if jp == j else 2) * matches * mod, 4 ** t)
        mass = Fraction(sum(cosets.values()), 2 ** t)
        assert mass == 1
        rows.append({"t": t, "squared_L2_norm": float(total),
                     "diagonal_part": float(diagonal)})
    return rows


# ------------------------------------------------ floating Syracuse law

FRACTIONAL_EXPONENTS = (0.25, 0.5, 0.75)
ROTATION_SHIFTS = (1, 2, 3, 9, 27)     # theta^e(x) = 4^e x + (4^e - 1)/3


def fractional_moment_bounds(floats):
    """Proposition 2.5 on the computed levels (floating point).

    |rho_n|_(1+s)^(1+s) <= mu_s^n + sum_j mu_s^(n-j) Delta_j^s with
    mu_s = 3^s / (2^(1+s) - 1) and Delta_j the increments of the squared
    L2 norm.
    """
    norms = [1.0] + [row["squared_L2_norm"] for row in floats]
    delta = [b - a for a, b in zip(norms, norms[1:])]
    rows = []
    for e in FRACTIONAL_EXPONENTS:
        mu = 3 ** e / (2 ** (1 + e) - 1)
        assert mu < 1
        for n, row in enumerate(floats, start=1):
            bound = mu ** n + sum(mu ** (n - j) * delta[j - 1] ** e
                                  for j in range(1, n + 1))
            assert row["fractional_moments"][str(e)] <= bound + 1e-9
        rows.append({"s": e, "mu_s": mu, "last_level": len(floats),
                     "moment_at_last_level": floats[-1]["fractional_moments"][str(e)],
                     "bound_at_last_level": bound})
    return rows


def syracuse_float(max_m):
    """Level densities of Syrac(Z/3^m Z) in floating point.

    Level m comes from level m - 1 by one Syracuse step modulo 3^m (Tao's
    Lemma 1.12); the image law does not depend on the lift chosen for the
    previous level.  The sum over exponents is the fixed point of
    g(y) = (f(2y) + g(2y)) / 2.
    """
    rows, prev, law = [], None, np.array([1.0])
    for m in range(1, max_m + 1):
        mod = 3 ** m
        idx = np.arange(mod, dtype=np.int64)
        double = (2 * idx) % mod
        f = np.zeros(mod)
        f[3 * idx[:mod // 3] + 1] = law
        g = np.zeros(mod)
        for _ in range(64):
            g = 0.5 * (f[double] + g[double])
        p = law = g
        del f, double
        rho = p * mod
        positive = rho[rho > 0]
        row = {"m": m, "mass": float(p.sum()),
               "relative_entropy": float((positive * np.log(positive)).sum() / mod),
               "squared_L2_norm": float((rho ** 2).mean()),
               "overlap_with_rotation": float((rho * rho[(4 * idx + 1) % mod]).mean()),
               "rotation_overlaps": {
                   str(e): float((rho * rho[(pow(4, e, 3 * mod) * idx
                                             + (pow(4, e, 3 * mod) - 1) // 3) % mod]).mean())
                   for e in ROTATION_SHIFTS},
               "fractional_moments": {str(e): float((rho ** (1 + e)).mean())
                                      for e in FRACTIONAL_EXPONENTS},
               "max_density": float(rho.max()),
               "min_density_on_units": float(rho[idx % 3 != 0].min())}
        if prev is not None:
            row["L1_distance_to_previous_level"] = float(
                np.abs(rho - prev[idx % (mod // 3)]).mean())
        # Proposition 8.1: residues modulo 2^(L+1) of the odd lift below 2 * 3^m
        lift = np.where(idx % 2 == 1, idx, idx + mod)
        post = []
        for width in POST_HORIZON_WIDTHS:
            cls = np.bincount(lift % (1 << (width + 1)), weights=p,
                              minlength=1 << (width + 1))[1::2]
            post.append({"L": width,
                         "total_variation": float(0.5 * np.abs(cls - 2.0 ** -width).sum()),
                         "max_relative_deviation": float(np.abs(cls * 2 ** width - 1).max())})
        row["post_horizon_residues"] = post
        rows.append(row)
        prev = rho
    return rows


# ------------------------------------------------ tilted Syracuse laws

def tilted_threshold():
    """Solve H_2(theta) = theta log_2 3 on (1/2, 1) by bisection."""
    lo, hi = 0.5, 0.7
    for _ in range(80):
        mid = (lo + hi) / 2
        entropy = -mid * math.log2(mid) - (1 - mid) * math.log2(1 - mid)
        if entropy > mid * math.log2(3):
            lo = mid
        else:
            hi = mid
    return lo


def tilted_syracuse(thetas, max_m):
    """Level densities when the gaps have P(a=k) = theta (1-theta)^(k-1).

    theta = 1/2 is the Syracuse law.  Floating point; illustration of the
    singularity proposition for theta above the threshold.
    """
    out = []
    for theta in thetas:
        rounds = int(60 / -math.log2(1 - theta)) + 5
        rows, prev, first = [], None, None
        for m in range(1, max_m + 1):
            mod = 3 ** m
            idx = np.arange(mod, dtype=np.int64)
            double = (2 * idx) % mod
            p = np.zeros(mod)
            p[0] = 1.0
            for _ in range(m):
                f = np.zeros(mod)
                np.add.at(f, (3 * idx + 1) % mod, p)
                g = np.zeros(mod)
                for _ in range(rounds):
                    g = theta * f[double] + (1 - theta) * g[double]
                p = g
            assert abs(p.sum() - 1) < 1e-9
            rho = p * mod
            fourier = np.abs(np.fft.fft(p))
            row = {"m": m,
                   "squared_L2_norm": float((rho ** 2).mean()),
                   "max_fourier_prime_to_three": float(fourier[idx % 3 != 0].max())}
            if prev is not None:
                row["L1_distance_to_previous_level"] = float(
                    np.abs(rho - prev[idx % (mod // 3)]).mean())
                row["L1_distance_to_level_one"] = float(
                    np.abs(rho - first[idx % 3]).mean())
            else:
                first = rho
            rows.append(row)
            prev = rho
        entropy = -theta * math.log2(theta) - (1 - theta) * math.log2(1 - theta)
        out.append({"theta": theta,
                    "dimension_bound": entropy / (theta * math.log2(3)),
                    "rows": rows})
    return out


# ------------------------------------------------- invariant labellings

def extend_tables(limit, sign):
    """Labels for the map n/2, (3n+sign)/2 on 1..limit by block doubling.

    sign=+1: total shortcut stopping time to reach one.
    sign=-1: basin label 1, 2, 3 of the three known cycles of 3x-1.
    """
    base = 256
    label = np.zeros(limit + 1, dtype=np.int8)
    steps = np.zeros(limit + 1, dtype=np.int32)
    oddct = np.zeros(limit + 1, dtype=np.int32)
    if sign == 1:
        cycle = {1: 1, 2: 1}
    else:
        cycle = {1: 1, 2: 1, 5: 2, 7: 2, 10: 2}
        cycle.update({x: 3 for x in (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)})
    for n in range(1, base):
        x, s, o = n, 0, 0
        while not (x in cycle and (sign == -1 or x == 1)):
            o += x & 1
            x = (3 * x + sign) // 2 if x & 1 else x // 2
            s += 1
            assert s < 10 ** 5
        label[n], steps[n], oddct[n] = cycle[x], s, o
    lo = base
    while lo <= limit:
        hi = min(2 * lo, limit + 1)
        cur = np.arange(lo, hi, dtype=np.int64)
        cnt = np.zeros(hi - lo, dtype=np.int32)
        odd = np.zeros(hi - lo, dtype=np.int32)
        active = np.arange(hi - lo)
        while active.size:
            c = cur[active]
            odd[active] += (c & 1).astype(np.int32)
            c = np.where(c & 1 == 1, (3 * c + sign) // 2, c // 2)
            cur[active] = c
            cnt[active] += 1
            active = active[c >= lo]
        label[lo:hi] = label[cur]
        steps[lo:hi] = cnt + steps[cur]
        oddct[lo:hi] = odd + oddct[cur]
        lo = hi
    return label, steps, oddct


def class_count(values, target, residue, modulus, low, high):
    """#{low <= n <= high : n = residue mod modulus, values[n] == target}."""
    first = low + ((residue - low) % modulus)
    if first > high:
        return 0
    return int(np.count_nonzero(values[first:high + 1:modulus] == target))


def counting_identities(steps_plus, odds_plus, basin_minus, limit):
    """Exact finite forms of the density transport, on actual integers."""
    checks = 0
    bound = (2 * limit) // 3 - 2
    for X in (997, 4096, 65537, 250000, bound):
        if X > bound:
            continue
        for M in (1, 2, 3, 5, 7, 9, 12, 25):
            for c in range(2 * M):
                # 3x+1, stopping-time residues: sigma(T n) = sigma(n) - 1, n >= 2
                for q in (2, 3, 5):
                    res = (steps_plus % q).astype(np.int8)
                    for k in range(q):
                        if c % 2 == 0:
                            left = class_count(res, k, c, 2 * M, 2, X)
                            right = class_count(res, (k - 1) % q, c // 2, M, 1, X // 2)
                        else:
                            left = class_count(res, k, c, 2 * M, 3, X)
                            right = class_count(res, (k - 1) % q, (3 * c + 1) // 2,
                                                3 * M, 5, (3 * X + 1) // 2)
                        assert left == right, ("plus", X, M, c, q, k, left, right)
                        checks += 1
                # 3x+1, joint residues of (stopping time, odd-step count)
                for q, qp in ((2, 2), (3, 2), (2, 3)):
                    joint = ((steps_plus % q) * qp + (odds_plus % qp)).astype(np.int8)
                    for k in range(q):
                        for kp in range(qp):
                            target = k * qp + kp
                            if c % 2 == 0:
                                left = class_count(joint, target, c, 2 * M, 2, X)
                                right = class_count(joint, ((k - 1) % q) * qp + kp,
                                                    c // 2, M, 1, X // 2)
                            else:
                                left = class_count(joint, target, c, 2 * M, 3, X)
                                right = class_count(
                                    joint, ((k - 1) % q) * qp + (kp - 1) % qp,
                                    (3 * c + 1) // 2, 3 * M, 5, (3 * X + 1) // 2)
                            assert left == right, ("joint", X, M, c, q, qp, k, kp)
                            checks += 1
                # 3x-1, basin labels: label(T n) = label(n) for every n >= 1
                for lab in (1, 2, 3):
                    if c % 2 == 0:
                        left = class_count(basin_minus, lab, c, 2 * M, 1, X)
                        right = class_count(basin_minus, lab, c // 2, M, 1, X // 2)
                    else:
                        left = class_count(basin_minus, lab, c, 2 * M, 1, X)
                        right = class_count(basin_minus, lab, (3 * c - 1) // 2,
                                            3 * M, 1, (3 * X - 1) // 2)
                    assert left == right, ("minus", X, M, c, lab, left, right)
                    checks += 1
    return checks


def uniformity_statistics(steps_plus, odds_plus, basin_minus, limit):
    """Statistical sanity only: class proportions against global ones."""
    n = np.arange(1, limit + 1)
    out = {"sample_limit": limit}
    moduli = (2, 3, 4, 5, 7, 8, 9, 11, 16, 27, 32, 45, 64, 81)
    # 3x-1 basins
    lab = basin_minus[1:limit + 1]
    overall = [float(np.mean(lab == i)) for i in (1, 2, 3)]
    worst = 0.0
    for M in moduli:
        table = np.bincount((n % M) * 4 + lab, minlength=4 * M).reshape(M, 4)[:, 1:]
        prop = table / table.sum(axis=1, keepdims=True)
        worst = max(worst, float(np.abs(prop - np.array(overall)).max()))
    out["three_x_minus_one_basins"] = {
        "global_proportions": overall,
        "moduli": list(moduli),
        "max_abs_class_deviation": worst,
    }
    # irrational rotations and dyadic scale profile for the same basins
    bohr = {}
    for name, alpha in (("sqrt2", math.sqrt(2)), ("golden", (math.sqrt(5) - 1) / 2),
                        ("log2_3", math.log2(3))):
        phase = np.exp(2j * math.pi * ((n * alpha) % 1.0))
        bohr[name] = [float(abs(np.sum(phase[lab == i])) / limit) for i in (1, 2, 3)]
    out["three_x_minus_one_basins"]["normalised_exponential_sums"] = bohr
    profile = []
    k = 12
    while 2 ** (k + 1) <= limit:
        block = lab[2 ** k - 1:2 ** (k + 1) - 1]
        profile.append([float(np.mean(block == i)) for i in (1, 2, 3)])
        k += 1
    spread = [float(max(r[i] for r in profile) - min(r[i] for r in profile)) for i in range(3)]
    out["three_x_minus_one_basins"]["dyadic_block_spread_from_2^12"] = spread
    # 3x+1 total stopping times modulo q inside residue classes
    sig = steps_plus[1:limit + 1]
    stop = {}
    for q in (2, 3, 5):
        res = sig % q
        overall_q = [float(np.mean(res == k)) for k in range(q)]
        worst = 0.0
        for M in moduli:
            table = np.bincount((n % M) * q + res, minlength=q * M).reshape(M, q)
            prop = table / table.sum(axis=1, keepdims=True)
            worst = max(worst, float(np.abs(prop - 1.0 / q).max()))
        stop[f"q={q}"] = {"global_proportions": overall_q,
                          "max_abs_deviation_from_uniform_over_classes": worst}
    out["three_x_plus_one_stopping_time_residues"] = stop
    oddres = {}
    odd = odds_plus[1:limit + 1]
    for q in (2, 3, 5):
        res = odd % q
        worst = 0.0
        for M in moduli:
            table = np.bincount((n % M) * q + res, minlength=q * M).reshape(M, q)
            prop = table / table.sum(axis=1, keepdims=True)
            worst = max(worst, float(np.abs(prop - 1.0 / q).max()))
        oddres[f"q={q}"] = {
            "global_proportions": [float(np.mean(res == k)) for k in range(q)],
            "max_abs_deviation_from_uniform_over_classes": worst}
    out["three_x_plus_one_odd_step_count_residues"] = oddres
    return out


def joint_residue_cutoffs(steps_plus, odds_plus, limit, q=2, q2=5):
    """Illustration for Theorem 5: joint cells of (sigma mod q, odd count mod q2).

    For each top cutoff 2^m the largest deviation from 1/(q q2) is reported
    at that single cutoff and for the mean of the counting ratios over the
    32 cutoffs 2^(m-2+i/16), a window of two octaves.  The theorem concerns
    long logarithmic windows, not single cutoffs; for (2, 5) the single
    cutoffs oscillate with a period of two octaves because 5 log_2 3 is
    close to 8.
    """
    cell = (steps_plus[1:limit + 1] % q) * q2 + (odds_plus[1:limit + 1] % q2)
    cumulative = np.zeros((q * q2, limit + 1), dtype=np.int32)
    for c in range(q * q2):
        cumulative[c, 1:] = np.cumsum(cell == c, dtype=np.int32)

    def ratio(cutoff):
        cutoff = int(cutoff)
        return cumulative[:, cutoff] / cutoff

    rows = []
    power = 16
    while (1 << power) <= limit:
        single = float(np.abs(ratio(1 << power) - 1 / (q * q2)).max())
        window = np.mean([ratio(2 ** (power - 2 + i / 16)) for i in range(32)], axis=0)
        rows.append({"cutoff_log2": power,
                     "single_cutoff_max_deviation": single,
                     "two_octave_window_max_deviation":
                         float(np.abs(window - 1 / (q * q2)).max())})
        power += 2
    return {"q": q, "q_odd_count": q2, "rows": rows}


def ascending_continuation(s, widths=(4, 8, 12)):
    """Illustration: the first parities beyond the horizon on ascending starts.

    A start a < 2^s is ascending when 3^j >= 2^t after each of its first s
    steps (j odd steps among the first t).  For those starts the collision
    probability of T^s(a) modulo 2^L, times 2^L, is compared with the value
    1 + (2^L - 1)/count expected from a uniform sample of the same size.
    """
    log3 = math.log2(3)
    x = np.arange(1 << s, dtype=np.int64)
    j = np.zeros(1 << s, dtype=np.int32)
    alive = np.ones(1 << s, dtype=bool)
    for t in range(1, s + 1):
        odd = (x & 1) == 1
        x = np.where(odd, (3 * x + 1) >> 1, x >> 1)
        j += odd
        alive &= (j * log3 >= t)
    image = x[alive]
    count = int(image.size)
    rows = []
    for width in widths:
        freq = np.bincount((image % (1 << width)).astype(np.int64),
                           minlength=1 << width) / count
        rows.append({"L": width,
                     "collision_times_2^L": float((freq ** 2).sum() * (1 << width)),
                     "uniform_sample_value": 1 + ((1 << width) - 1) / count})
    # multiplicities: how many ascending starts share a horizon iterate, exactly
    # and modulo 2^L (largest class against the uniform value count / 2^L)
    _, exact = np.unique(image, return_counts=True)
    classes = []
    for width in (8, 12, 16, 20, 24):
        _, sizes = np.unique(image & ((1 << width) - 1), return_counts=True)
        classes.append({"L": width, "largest_class": int(sizes.max()),
                        "uniform_value": count / (1 << width)})
    return {"s": s, "ascending_starts": count,
            "growth_exponent": math.log2(count) / s, "rows": rows,
            "distinct_horizon_iterates": int(exact.size),
            "largest_exact_multiplicity": int(exact.max()),
            "mean_square_multiplicity": float((exact.astype(np.float64) ** 2).sum() / count),
            "residue_class_multiplicities": classes}


# --------------------------------------------------------------- main

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--limit", type=int, default=1 << 23)
    parser.add_argument("--exact-levels", type=int, default=5)
    parser.add_argument("--float-levels", type=int, default=12)
    parser.add_argument("--fixed-time", type=int, default=14)
    parser.add_argument("--tilted-levels", type=int, default=11)
    parser.add_argument("--skip-lean", action="store_true")
    args = parser.parse_args()

    record = {
        "status": "passed",
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "collatz_status": "unresolved",
        "claim_scope": (
            "Kernel: finite arithmetic roots only. Exact: rational Syracuse laws, "
            "the stopped-chain and stationary laws, collision sums and integer counting identities "
            "on finite windows. Floating point and statistical: illustration only. "
            "The measure-theoretic theorems are written proofs depending on Tao's "
            "Proposition 1.14 (external, not replayed); they are not machine checked."),
        "script_sha256": sha256(__file__),
    }
    if not args.skip_lean:
        record["lean"] = lean_checks(find_lean(args.lean), args.threads)

    laws, exact = syracuse_exact_checks(args.exact_levels)
    record["syracuse_exact"] = exact
    record["second_moment_recursion_exact"] = second_moment_recursion(laws)
    record["stopped_chain_exact"] = stopped_chain_check(laws, min(5, args.exact_levels))
    record["stationary_chain_exact"] = stationary_chain_check(laws, min(4, args.exact_levels))
    record["horizon_identity_exact"] = horizon_identity_check(16, 12)
    record["post_horizon_exact"] = post_horizon_check(laws, 18)
    record["fixed_time_exact"] = fixed_time_collisions(args.fixed_time)
    floats = syracuse_float(args.float_levels)
    for a, b in zip(record["second_moment_recursion_exact"]["rows"][1:], floats):
        assert a["n"] == b["m"]
        assert abs(a["overlap_with_rotation"] - b["overlap_with_rotation"]) < 1e-9
    for a, b in zip(exact["rows"], floats):      # float pipeline agrees with exact
        assert abs(a["squared_L2_norm"] - b["squared_L2_norm"]) < 1e-9
        assert abs(a["max_density"] - b["max_density"]) < 1e-9
    for a, b in zip(record["post_horizon_exact"]["rows"], floats):
        for u, v in zip(a["post_horizon_residues"], b["post_horizon_residues"]):
            assert u["L"] == v["L"] and abs(u["total_variation"] - v["total_variation"]) < 1e-9
    record["syracuse_float"] = floats
    record["fractional_moment_bounds_float"] = fractional_moment_bounds(floats)
    threshold = tilted_threshold()
    assert 0.6090 < threshold < 0.6092 < math.log(2) / math.log(3)
    tilted = tilted_syracuse((0.2, 0.5, 0.58, 0.6309, 0.75, 0.9), args.tilted_levels)
    for a, b in zip(floats, tilted[1]["rows"]):  # theta = 1/2 reproduces Syracuse
        assert abs(a["squared_L2_norm"] - b["squared_L2_norm"]) < 1e-9
    record["tilted_syracuse_float"] = {"threshold_theta": threshold,
                                       "log_3_2": math.log(2) / math.log(3),
                                       "laws": tilted}

    table_limit = (3 * args.limit) // 2 + 8
    _, steps_plus, odds_plus = extend_tables(table_limit, +1)
    basin_minus, _, _ = extend_tables(table_limit, -1)
    # spot-check the tables against direct iteration
    rng = np.random.default_rng(20261120)
    for n in [1, 2, 3, 27, 255, 256, 257, 703, 6171] + list(rng.integers(1, table_limit, 400)):
        n = int(n)
        x, s, o = n, 0, 0
        while x != 1:
            o += x & 1
            x = (3 * x + 1) // 2 if x & 1 else x // 2
            s += 1
        assert steps_plus[n] == s and odds_plus[n] == o, n
        x = n
        seen = {1: 1, 5: 2, 17: 3}
        while x not in seen:
            x = (3 * x - 1) // 2 if x & 1 else x // 2
        assert basin_minus[n] == seen[x], n
    record["counting_identity_checks"] = counting_identities(
        steps_plus, odds_plus, basin_minus, table_limit)
    record["uniformity_statistics"] = uniformity_statistics(
        steps_plus, odds_plus, basin_minus, args.limit)
    record["joint_residue_cutoff_statistics"] = joint_residue_cutoffs(
        steps_plus, odds_plus, args.limit)
    record["ascending_continuation_statistics"] = ascending_continuation(22)

    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    (RESULT_DIR / "verification.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
