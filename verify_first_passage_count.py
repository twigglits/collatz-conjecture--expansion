#!/usr/bin/env python3
"""Rebuild and audit the kernel proofs of the first-passage descent count.

Kernel: every theorem of lean/FirstPassageCount.lean, with its axioms.
Exact Python: the kernel statements `class_count`, `transfer_count`,
`stage_descent`, `block_word_count`, `chain_count`, `chernoff` and
`tail_three_fifths`, and the parameters of the explicit chain, evaluated on
actual integers.  These replay the statements; they are not part of the
kernel proofs.  The explicit theorem `descent_count` is vacuous at every
height that can be enumerated, so it is not replayed.  The asymptotic
corollaries remain written mathematics.  No assertion here proves the
Collatz conjecture.
"""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
from math import comb, log2
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results/first-passage-count"
SOURCE = ROOT / "lean/FirstPassageCount.lean"
MAIN_ROOTS = ["class_count", "transfer_count", "stage_descent", "block_word_count",
              "chain_count", "chernoff", "tail_three_fifths", "block_descent",
              "descent_count", "rate_two", "polylog_descent", "million_bits",
              "ten_thousand_bits"]
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kernel(lean, threads):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ("sorry", "admit", "native_decide", "axiom ", "unsafe "):
        assert token not in source, token
    roots = re.findall(r"^theorem (\w+)", source, re.M)
    assert len(roots) == len(set(roots)) and set(MAIN_ROOTS) <= set(roots)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="first-passage-count-") as tmp:
        build = subprocess.run(
            [lean, "-j", str(threads), "-o", str(Path(tmp) / "FirstPassageCount.olean"),
             str(SOURCE)], cwd=ROOT, text=True, capture_output=True)
        assert build.returncode == 0 and not (build.stdout + build.stderr).strip(), build
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import FirstPassageCount\n" + "".join(
            f"#print axioms FirstPassageCount.{name}\n" for name in roots) + "".join(
            f"#check @FirstPassageCount.{name}\n" for name in MAIN_ROOTS))
        result = subprocess.run([lean, str(audit)], cwd=tmp, text=True,
                                env={"LEAN_PATH": tmp, "PATH": "/usr/bin:/bin"},
                                capture_output=True)
        assert result.returncode == 0 and not result.stderr, result
        found = re.findall(
            r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            result.stdout, re.M)
        axioms = {name.split(".")[-1]: sorted(a.strip() for a in raw.replace("\n", " ").split(",")
                                             if a.strip()) for name, raw in found}
        assert set(axioms) == set(roots)
        assert all(set(used) <= ALLOWED for used in axioms.values())
        # The definitions, evaluated by Lean and compared with Python below.  This is an
        # interpreter run, outside the kernel: it tests what the definitions mean.
        probe = Path(tmp) / "Probe.lean"
        probe.write_text("import FirstPassageCount\nopen FirstPassageCount\n" + "".join(
            f"#eval {expr}\n" for expr in PROBES))
        values = subprocess.run([lean, str(probe)], cwd=tmp, text=True,
                                env={"LEAN_PATH": tmp, "PATH": "/usr/bin:/bin"},
                                capture_output=True)
        assert values.returncode == 0 and not values.stderr, values
        text = values.stdout.replace("(", "[").replace(")", "]")
        evaluated, position, decoder = [], 0, json.JSONDecoder()
        while text[position:].strip():          # Lean wraps long lists over several lines
            position += len(text[position:]) - len(text[position:].lstrip())
            value, position = decoder.raw_decode(text, position)
            evaluated.append(value)
        assert evaluated == probe_values(), (evaluated, probe_values())
    (OUT / "axioms.txt").write_text(result.stdout)
    return {"version": version, "roots": len(roots), "main_roots": MAIN_ROOTS,
            "axioms": axioms, "native_evaluation": False,
            "definitions_probed": len(PROBES),
            "elapsed_seconds": round(time.monotonic() - start, 3)}


def T(x):
    return x >> 1 if x & 1 == 0 else (3 * x + 1) >> 1


def iterate(u, x):
    for _ in range(u):
        x = T(x)
    return x


def odd_count(u, x):
    k = 0
    for _ in range(u):
        k += x & 1
        x = T(x)
    return k


def first_below(h, fuel, x):
    u = 0
    while u < fuel and x >= h:
        x = T(x)
        u += 1
    return u


def next_scale(sigma):
    return (8 * (3 * max(sigma - 1, 0) // 5 + 1) + 4) // 5


def explicit_chain(m, fuel, sigma):
    stages = []
    while fuel > 0 and sigma > m:
        stages.append([sigma, 3 * (sigma - 1) // 5])
        sigma, fuel = next_scale(sigma), fuel - 1
    return stages, sigma


PROBES = [
    "(List.range 40).map T",
    "(List.range 40).map (iter 7)",
    "(List.range 40).map (odds 9)",
    "(List.range 14).map (atLeast 12)",
    "(List.range 40).map (fun x => fp 16 60 (x + 16))",
    "(List.range 40).map (fun x => iter (fp 16 60 (x + 16)) (x + 16))",
    "(List.range 60).map nxt",
    "chain 70 300 300",
    "bottomOf 70 300 300",
    "total (chain 70 300 300)",
    "cost 20 30 (15, 8)",
    "(List.range 40).map (fun x => bad 30 (4, 1) (x + 16))",
]


def probe_values():
    stages, bottom = explicit_chain(70, 300, 300)
    def bad(horizon, sigma, k, x):
        u = first_below(2 ** sigma, horizon + 1, x)
        return u <= horizon and k < odd_count(sigma - 1, iterate(u, x))
    return [
        [T(x) for x in range(40)],
        [iterate(7, x) for x in range(40)],
        [odd_count(9, x) for x in range(40)],
        [sum(comb(12, i) for i in range(j, 13)) for j in range(14)],
        [first_below(16, 60, x + 16) for x in range(40)],
        [iterate(first_below(16, 60, x + 16), x + 16) for x in range(40)],
        [next_scale(sigma) for sigma in range(60)],
        stages,
        bottom,
        sum(sigma - 1 for sigma, _ in stages),
        (30 * (sum(comb(14, i) for i in range(9, 15)) * (2 * 2 ** 15 + 30 * 2 ** 20))) // (2 * 2 ** 15),
        [bad(30, 4, 1, x + 16) for x in range(40)],
    ]


def at_least(length, j):
    """The recursion `atLeast` of the Lean file."""
    table = [[0] * (j + 2) for _ in range(length + 1)]
    for big in range(length + 1):
        table[big][0] = 2 ** big
        for small in range(1, j + 2):
            table[big][small] = 0 if big == 0 else table[big - 1][small] + table[big - 1][small - 1]
    return table[length][j]


def class_and_transfer(max_height):
    """`class_count` at every time up to the first passage, and `transfer_count`."""
    classes = pairs = 0
    for s in range(4, max_height + 1):
        for mu in range(2, s):
            h = 1 << mu
            by_class = defaultdict(int)          # (time, image) with the floor before that time
            passages = defaultdict(lambda: defaultdict(int))
            for x in range(1 << (s - 1), 1 << s):
                y, u = x, 0
                while y >= h and u < h:          # every earlier iterate is at least h
                    y = T(y)
                    u += 1
                    by_class[(u, y)] += 1
                    if y < h:
                        passages[y][u] += 1      # a first passage at time u <= h
            for (u, y), size in by_class.items():
                assert 2 * h * size <= 2 * h + u * 2 ** s                 # class_count
                classes += 1
            for times in passages.values():      # transfer_count with one target
                count = 0
                for u in sorted(times):
                    count += times[u]
                    horizon = u
                    assert 2 * h * count <= horizon * (2 * h + horizon * 2 ** s)
                    pairs += 1
    return {"max_height": max_height, "classes": classes, "target_horizon_pairs": pairs}


def stage_and_words(max_length):
    """`stage_descent` with the least admissible height, and `block_word_count`."""
    starts = 0
    for length in range(1, max_length + 1):
        tally = defaultdict(int)
        for y in range(1 << length, 2 << length):
            z, k, low = y, 0, y
            for _ in range(length):
                k += z & 1
                z = T(z)
                low = min(low, z)
            assert low < 3 ** (k + 1)                                     # stage_descent
            tally[k] += 1
            starts += 1
        for j in range(length + 2):
            assert sum(c for k, c in tally.items() if k >= j) == at_least(length, j)
    for length in range(0, 65):
        for j in range(0, length + 3):
            assert at_least(length, j) == sum(comb(length, i) for i in range(j, length + 1))
    return {"max_length": max_length, "starts": starts, "pascal_lengths": 65}


def chain_replay(max_height):
    """`chain_count` on every start of a block, for the chains used in the note."""
    from fractions import Fraction as F
    from math import ceil, floor, log2
    checked = 0
    rows = []
    for zeta in (F(1, 100), F(1, 20)):
        for s in range(8, max_height + 1):
            stages, sigma = [], s
            while True:
                k = floor((F(1, 2) + zeta) * (sigma - 1))
                nxt = ceil(k * log2(3)) + 2
                while 4 * 3 ** k > 2 ** nxt:
                    nxt += 1
                if not 2 <= nxt < sigma:
                    break
                stages.append((sigma, k))
                sigma = nxt
            if not stages:
                continue
            bottom = sigma
            horizon = sum(v - 1 for v, _ in stages)
            if any(horizon > 2 ** v for v, _ in stages[1:]):
                continue
            survivors = 0
            for x in range(1 << (s - 1), 1 << s):
                y, alive = x, True
                for _ in range(horizon):
                    y = T(y)
                    if y < 2 ** bottom:
                        alive = False
                        break
                survivors += alive
            bound = at_least(s - 1, stages[0][1] + 1) + sum(
                (horizon * (at_least(v - 1, k + 1) * (2 * 2 ** v + horizon * 2 ** s))) // (2 * 2 ** v)
                for v, k in stages[1:])
            assert survivors <= bound                                      # chain_count
            checked += 1
            if s == max_height:
                rows.append({"zeta": str(zeta), "stages": stages, "bottom": bottom,
                             "horizon": horizon, "survivors": survivors, "bound": bound})
    return {"max_height": max_height, "chains": checked, "rows": rows}


def explicit_parameters(max_length, max_scale):
    """`chernoff`, `tail_three_fifths`, `pow3_le`, and the explicit chain."""
    tails = 0
    for length in range(0, max_length + 1):
        for p, q in ((3, 2), (2, 1), (1, 1), (7, 3)):
            for j in range(0, length + 1):
                assert at_least(length, j) * p ** j * q ** (length - j) <= (p + q) ** length
                tails += 1
        assert (at_least(length, 3 * length // 5 + 1) * 3456 ** (length // 5)
                <= 3 * 2 ** length * 3125 ** (length // 5))
    def nxt(sigma):
        return (8 * (3 * (sigma - 1) // 5 + 1) + 4) // 5
    for j in range(0, 4 * max_scale):
        assert 3 ** j <= 2 ** ((8 * j + 4) // 5)
    chains = 0
    for sigma in range(1, max_scale + 1):
        assert 3 * 3 ** (3 * (sigma - 1) // 5) <= 2 ** nxt(sigma)
        assert 25 * nxt(sigma) <= 24 * sigma + 36
        assert sigma < 37 or nxt(sigma) < sigma
    for m in (70, 71, 100, 333):
        for start in range(m + 1, max_scale + 1, 7):
            sigma, total, stages = start, 0, 0
            while sigma > m:
                total += sigma - 1
                stages += 1
                sigma = nxt(sigma)
            assert total <= 50 * start and stages <= start and sigma <= m
            chains += 1
    for big in range(0, 400):
        assert 2 ** (big // 7) * 3125 ** big <= 3456 ** big                # rate_two
    for scale in range(1, 2000):
        assert 3 * (1 + scale * (50 * scale) ** 2) <= 7503 * scale ** 3    # cubic_bound
    # least thresholds admitted by `polylog_descent`, for illustration
    polylog = []
    for power, bits in ((1, 20), (1, 40), (2, 20)):
        scale = 2 ** bits
        m = 70
        while 7503 * scale ** (power + 3) > 2 ** (m // 35):
            m += 1
        assert m <= scale
        polylog.append({"A": power, "log2_s": bits, "least_m": m})
    # the numerical hypotheses of the two instances with numeral parameters
    assert 7503 * (3255 + 1045321) ** 4 <= 2 ** (3255 // 35) and 3255 + 1045321 == 2 ** 20
    assert 50 * 2 ** 20 == 52428800 and 50 * 10000 <= 2 ** 5001
    weight = 3 * (1 + 10000 * (50 * 10000) ** 2) * 3125 ** 1000
    assert weight * 2 ** 92 <= 3456 ** 1000 < weight * 2 ** 93
    rho = 3125 / 3456
    height = 71
    while 3 * (1 + height * (50 * height) ** 2) * rho ** ((height - 1) // 5) >= 1:
        height += 1
    return {"max_length": max_length, "chernoff_cases": tails, "max_scale": max_scale,
            "explicit_chains": chains, "polylog_examples": polylog,
            "float_rate_bits_per_bit": -log2(rho) / 5,
            "float_least_height_with_nonvacuous_bound": height}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean")
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-height", type=int, default=13)
    ap.add_argument("--max-length", type=int, default=15)
    ap.add_argument("--chain-height", type=int, default=15)
    args = ap.parse_args()
    pin = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    lean = args.lean or str(Path.home() / ".elan/toolchains" / pin / "bin/lean")
    OUT.mkdir(parents=True, exist_ok=True)
    parent = json.loads((ROOT / "results/power-saving-descent/verification.json").read_text())
    assert parent["status"] == "passed"
    assert all(sha(ROOT / path) == digest for path, digest in parent["sha256"].items())
    report = {
        "status": "passed", "collatz_status": "unresolved",
        "scope": "Kernel proofs of the first-passage transfer, the one-stage lemma, the chain "
                 "and an explicit descent count, with exact replays of the intermediate "
                 "statements on actual integers. The explicit count is vacuous at every "
                 "enumerable height and is not replayed. The asymptotic corollaries are "
                 "written mathematics.",
        "kernel": kernel(lean, args.threads),
        "classes": class_and_transfer(args.max_height),
        "stages": stage_and_words(args.max_length),
        "chains": chain_replay(args.chain_height),
        "explicit": explicit_parameters(120, 1500),
    }
    paths = ["lean/FirstPassageCount.lean", "verify_first_passage_count.py",
             "docs/FIRST-PASSAGE-COUNT.md", "results/first-passage-count/axioms.txt",
             "results/power-saving-descent/verification.json"]
    report["sha256"] = {path: sha(ROOT / path) for path in paths}
    report["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "kernel_roots": report["kernel"]["roots"],
                      "classes": report["classes"]["classes"],
                      "stage_starts": report["stages"]["starts"],
                      "chains": report["chains"]["chains"]}, indent=2))


if __name__ == "__main__":
    main()
