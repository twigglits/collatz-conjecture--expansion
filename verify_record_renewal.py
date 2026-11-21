#!/usr/bin/env python3
"""Exact finite support for a written joint record-renewal theorem.

Mixing, renewal probabilities and infinite tails remain written. Finite
nonentry is censored, never classified as an infinite actual wait.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import comb
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

import verify_record_waiting_law as previous

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results/record-renewal'
SOURCE = ROOT / 'lean/RecordRenewal.lean'
CENSORED = (-1,)
COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    result = {}
    for name in ('record-waiting-law', 'record-correction-tail',
                 'horizon-transfer', 'coefficient-stopping'):
        path = ROOT / 'results' / name / 'verification.json'
        rec = json.loads(path.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT / file) == digest, (name, file)
        result[name] = {'manifest_entries': len(rec['sha256']),
                        'record_sha256': sha(path)}
    return result


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and COMMIT in version
    roots = re.findall(r'^theorem (\w+)', SOURCE.read_text(), re.M)
    assert len(roots) == 21
    modules = [('CollatzAffine.lean', 'CollatzAffine'),
               ('lean/RecordWaitingLaw.lean', 'RecordWaitingLaw'),
               ('lean/RecordRenewal.lean', 'RecordRenewal')]
    for file, _ in modules:
        source = (ROOT / file).read_text()
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in source, (file, token)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-renewal-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for file, name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o',
                                str(folder / (name + '.olean')), str(ROOT / file)],
                               cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not p.stderr, p.stdout + p.stderr
            if name != 'CollatzAffine':
                assert not p.stdout.strip(), p.stdout
        audit = folder / 'Audit.lean'
        audit.write_text('import RecordRenewal\n' + ''.join(
            f'#print axioms RecordRenewal.{name}\n' for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env,
                           capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout + p.stderr
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        p.stdout, re.M)
    axioms = {name.split('.')[-1]: sorted(a.strip() for a in raw.replace('\n', ' ').split(',')
                                        if a.strip()) for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(a) <= {'propext', 'Quot.sound', 'Classical.choice'} for a in axioms.values())
    (OUT / 'axioms.txt').write_text(p.stdout)
    return {'version': version, 'roots': len(roots), 'axioms': axioms,
            'fresh_modules': [name for _, name in modules], 'native_evaluation': False,
            'elapsed_seconds': round(time.monotonic() - started, 3)}


def record_times(values):
    best = values[0]
    times = []
    for t, value in enumerate(values[1:], 1):
        if value < best:
            times.append(t)
            best = value
    return times


def gaps(times):
    return tuple(t - s for s, t in zip([0] + times[:-1], times))


def coefficient_times(bits, H):
    j = 0
    grid = []
    for t in range(H + 1):
        if t:
            j += 1 if t == 1 else (bits >> (t - 2)) & 1
        grid.append(3**j * 2**(H - t))
    return record_times(grid), grid, j


def product_law(H, R, star, later):
    """Enumerate every complete comparison tuple with sum at most H."""
    result = {}
    def walk(prefix, total, probability):
        if len(prefix) == R:
            result[prefix] = probability
            return
        distribution = star if not prefix else later
        for t, p in distribution.items():
            if p and total + t + (R - len(prefix) - 1) <= H:
                walk(prefix + (t,), total + t, probability * p)
    walk((), 0, F(1))
    tail = 1 - sum(result.values(), F(0))
    assert 0 <= tail <= 1
    if tail:
        result[CENSORED] = tail
    return result


def binary_renewal_checks(star, later):
    rows = []
    words = cells = count_checks = 0
    laws = {}
    for H in (8, 12, 16):
        records = {R: Counter() for R in range(1, 9)}
        for bits in range(2**(H - 1)):
            times, grid, odd_count = coefficient_times(bits, H)
            waits = gaps(times)
            best = grid[0]
            count = 0
            for t in range(1, H + 1):
                assert grid[t - 1] <= 2 * grid[t]
                if grid[t] < best:
                    best = grid[t]
                    count += 1
                assert grid[0] <= 2**count * best
                count_checks += 1
            if H % 16 == 0 and odd_count <= 9 * (H // 16):
                assert len(times) > H // 16
            for R, observed in records.items():
                observed[waits[:R] if len(waits) >= R else CENSORED] += 1
            words += 1
        for R, observed in records.items():
            model = product_law(H, R, star, later)
            assert set(observed) == set(model), (H, R)
            for key, p in model.items():
                assert F(observed[key], 2**(H - 1)) == p, (H, R, key)
                cells += 1
            laws[H, R] = model
            rows.append({'clock': H, 'record_count': R, 'tuple_cells': len(model),
                         'censored_mass': str(model.get(CENSORED, F(0)))})
    return {'binary_words': words, 'joint_law_checks': len(rows),
            'exact_tuple_cells': cells, 'record_floor_checks': count_checks,
            'rows': rows}, laws


def upper_dyadic(q, bits=128):
    scale = 2**bits
    bound = F((q.numerator * scale + q.denominator - 1) // q.denominator, scale)
    assert q <= bound < q + F(1, scale)
    return bound


def comparison_checks(star):
    z, r, H0 = F(257, 256), F(7, 9), 1024
    finite = sum((p * z**t for t, p in star.items()), F(0))
    remainder = F(3, 4) * z**8 * (z**8 * r)**(H0 // 8) / (1 - z**8 * r)
    assert z**8 * r < 1
    assert finite + remainder < F(41, 40)
    finite_upper, remainder_upper = upper_dyadic(finite), upper_dyadic(remainder)
    assert finite_upper + remainder_upper < F(41, 40)
    later_cap = (z + F(41, 40)) / 2
    assert later_cap == F(2597, 2560)
    assert later_cap**4 / z**15 < F(999, 1000)
    binomial_checks = 0
    for b in range(1, 65):
        H = 16 * b
        probability = F(sum(comb(H - 1, j) for j in range(9 * b, H)), 2**(H - 1))
        assert probability <= F(7, 8) * F(8**16, 7**7 * 9**9)**b
        assert probability < F(7, 8) * F(9, 10)**b
        binomial_checks += 1
    # Independent integer convolution of first-passage word counts.
    # A coefficient at total t has probability count / 2^(t-1).
    Hmax = 480
    initial = [0] * (Hmax + 1)
    transition = [0] * (Hmax + 1)
    transition[1] = 1
    for t in range(2, Hmax + 1):
        a = star.get(t, F(0)) * 2**(t - 1)
        assert a.denominator == 1
        initial[t] = transition[t] = a.numerator
    nonzero = [(t, a) for t, a in enumerate(transition) if a]
    wanted = {4*b+1: b for b in (1, 2, 4, 8, 16, 32)}
    poly = initial
    clock_rows = []
    for R in range(1, max(wanted) + 1):
        if R in wanted:
            b = wanted[R]
            H = 15 * b
            success = sum(poly[t] * 2**(H - t) for t in range(R + 1, H + 1))
            tail = F(2**(H - 1) - success, 2**(H - 1))
            bound = F(41, 40) * F(999, 1000)**b
            assert 0 <= tail <= 1 and tail <= bound
            clock_rows.append({'records': R, 'clock': H, 'tail': str(tail),
                               'tail_decimal_illustration': float(tail),
                               'bound': str(bound), 'bound_below_one': bound < 1})
        if R < max(wanted):
            nxt = [0] * (Hmax + 1)
            for s in range(R + 1, Hmax + 1):
                if not poly[s]:
                    continue
                for t, a in nonzero:
                    if s + t > Hmax:
                        break
                    nxt[s + t] += poly[s] * a
            poly = nxt
    return {'comparison_clock': H0, 'mgf_parameter': str(z),
            'finite_mgf_upper_dyadic': str(finite_upper),
            'infinite_remainder_upper_dyadic': str(remainder_upper),
            'star_mgf_cap': '41/40', 'later_mgf_cap': str(later_cap),
            'renewal_chernoff_ratio_cap': '999/1000',
            'rational_binomial_tail_checks': binomial_checks,
            'joint_clock_convolution_checks': len(clock_rows), 'clock_rows': clock_rows,
            'infinite_scope': 'The tail assembly and renewal independence remain written'}


def actual_large_checks():
    sources = pairs = prefixes = many = 0
    for H in (8, 16, 32, 64, 128):
        for offset in range(256):
            y = 3**H + 1 + offset
            states, counts = [y], [0]
            for _ in range(H):
                counts.append(counts[-1] + states[-1] % 2)
                states.append(previous.T(states[-1]))
            powers2 = [2**t for t in range(H + 1)]
            powers3 = [3**j for j in counts]
            grid = [a * 2**(H - t) for t, a in enumerate(powers3)]
            for s in range(H + 1):
                assert 3**(H - s) < states[s]
                assert y <= powers2[s] * states[s]
                if s:
                    prefixes += 1
                for t in range(s + 1, H + 1):
                    assert (states[t] < states[s]) == (powers3[t] * powers2[s] < powers3[s] * powers2[t])
                    pairs += 1
            assert record_times(states) == record_times(grid)
            if H % 16 == 0 and counts[-1] <= 9 * (H // 16):
                assert len(record_times(states)) > H // 16
                many += 1
            sources += 1
    return {'actual_sources': sources, 'actual_prefixes': prefixes,
            'pairwise_order_checks': pairs, 'record_list_agreements': sources,
            'many_record_cases': many, 'max_clock': 128,
            'sources': '256 consecutive starts strictly above 3^H at each horizon; both parities'}


def actual_vector(y, H, R):
    if y == 1:
        return (0,) * R
    value = best = y
    previous_time = 0
    waits = []
    for t in range(1, H + 1):
        value = previous.T(value)
        if value < best:
            waits.append(t - previous_time)
            best, previous_time = value, t
            if len(waits) == R:
                return tuple(waits)
            if value == 1:
                return tuple(waits) + (0,) * (R - len(waits))
    return CENSORED


def joint_distance(observed, total, coarse, model):
    # Include all unobserved product cells by starting from total product mass.
    numerator = F(1)
    for (a, key), count in observed.items():
        q = F(coarse[a], total) * model.get(key, F(0))
        numerator += abs(F(count, total) - q) - q
    return numerator / 2


def central_checks(max_depth, star, later):
    rows = []
    words = strict = steps = checks = margins = 0
    models = {(H, R): product_law(H, R, star, later)
              for H in (4, 8, 12) for R in (2, 3, 4)}
    for n in range(2, max_depth + 1):
        counts, nw, ns = previous.central_records(n)
        total = sum(counts.values())
        words += nw
        strict += total
        steps += ns
        vectors = {(H, R): {y: actual_vector(y, H, R) for y in counts}
                   for H, R in models}
        for H in (4, 8, 12):
            for y in counts:
                if y <= 3**H:
                    continue
                value, bits = y, 0
                for t in range(1, H):
                    value = previous.T(value)
                    bits |= (value & 1) << (t - 1)
                times, _, _ = coefficient_times(bits, H)
                waits = gaps(times)
                for R in (2, 3, 4):
                    expected = waits[:R] if len(waits) >= R else CENSORED
                    assert vectors[H, R][y] == expected
                    margins += 1
        cases = []
        for m in sorted({1, n // 2}):
            modulus, N = 3**m, 3**(n - m)
            coarse, occupied = Counter(), Counter()
            for y, count in counts.items():
                coarse[y % modulus] += count
                occupied[y % modulus] += 1
            fine_num = sum(abs(N*count - coarse[y % modulus]) for y, count in counts.items())
            fine_num += sum((N - occupied[a])*count for a, count in coarse.items())
            fine = F(fine_num, 2*N*total)
            for (H, R), model in models.items():
                observed = Counter()
                for y, count in counts.items():
                    observed[y % modulus, vectors[H, R][y]] += count
                distance = joint_distance(observed, total, coarse, model)
                M = 2**(H - 1)
                u = N % M
                delta = F(u*(M-u), M*N)
                small = F(sum(count for y, count in counts.items() if y <= 3**H), total)
                assert 0 <= distance <= 1
                assert distance <= fine + delta + small
                checks += 1
                cases.append({'coarse_depth': m, 'clock': H, 'records': R,
                              'joint_tv': str(distance), 'fine_tv': str(fine),
                              'progression_tv': str(delta), 'small_endpoint_mass': str(small)})
        rows.append({'depth': n, 'central_words': nw, 'strict_record_words': total,
                     'distinct_record_endpoints': len(counts), 'joint_checks': cases})
        print(f'Central depth {n}: {nw} words, {total} strict records, {len(cases)} joint checks.', flush=True)
    return {'max_depth': max_depth, 'central_words': words, 'strict_record_words': strict,
            'canonical_shortcut_steps': steps, 'joint_transfer_checks': checks,
            'nonvacuous_vector_agreements': margins, 'rows': rows}


def conditioning_checks():
    checks = 0
    rows = []
    for k in range(1, 33):
        p = F(1, 2**k)
        q = {(0, 0): (1-p)/2, (0, 1): (1-p)/2, (1, 0): p/2, (1, 1): p/2}
        for fraction in (F(0), F(1, 8), F(1, 4), F(1, 2)):
            shift = p * fraction
            actual = dict(q)
            actual[1, 0] -= shift
            actual[1, 1] += shift
            distance = sum(abs(actual[key]-q[key]) for key in q)/2
            conditional = sum(abs(actual[1, bit]/p-F(1, 2)) for bit in (0, 1))/2
            assert distance == shift and conditional == fraction
            assert conditional <= 2*distance/p
            checks += 1
        rows.append({'rare_history_mass': str(p), 'joint_tv': str(p/2),
                     'conditional_tv': '1/2'})
    return {'finite_conditioning_checks': checks, 'rare_history_examples': rows,
            'scope': 'Abstract probability examples, not Collatz trajectories'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--max-depth', type=int, default=10)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    assert 3 <= args.max_depth <= 12
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = authenticate()
    build = kernel(args.lean, args.threads)
    _, star, _ = previous.coefficient_model()
    later = {1: F(1, 2), **{t: p/2 for t, p in star.items() if p}}
    binary, _ = binary_renewal_checks(star, later)
    comparison = comparison_checks(star)
    large = actual_large_checks()
    conditioning = conditioning_checks()
    print('Kernel, exact renewal factorization, clock bounds and large-source comparisons passed.', flush=True)
    central = central_checks(args.max_depth, star, later)
    finite = {'binary_renewal': binary, 'comparison_clocks': comparison, 'large_sources': large,
              'central_records': central, 'conditioning': conditioning}
    (OUT/'finite-checks.json').write_text(json.dumps(finite, indent=2)+'\n')
    summary = {'kernel_roots': build['roots'], 'binary_words': binary['binary_words'],
               'joint_product_laws': binary['joint_law_checks'],
               'exact_tuple_cells': binary['exact_tuple_cells'],
               'actual_large_sources': large['actual_sources'],
               'pairwise_order_checks': large['pairwise_order_checks'],
               'central_words': central['central_words'],
               'central_strict_record_words': central['strict_record_words'],
               'joint_transfer_checks': central['joint_transfer_checks'],
               'nonvacuous_vector_agreements': central['nonvacuous_vector_agreements'],
               'finite_conditioning_checks': conditioning['finite_conditioning_checks']}
    files = ['docs/RECORD-RENEWAL.md', 'lean/RecordRenewal.lean', 'verify_record_renewal.py',
             'CollatzAffine.lean', 'lean/RecordWaitingLaw.lean', 'verify_record_waiting_law.py',
             'docs/RECORD-WAITING-LAW.md', 'results/record-renewal/axioms.txt',
             'results/record-renewal/finite-checks.json']
    files += [f'results/{name}/verification.json' for name in inputs]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': inputs,
           'finite_summary': summary,
           'written_claim': 'One shared parity block controls a linear number of successive actual record waits jointly',
           'analytic_dependencies': {'central_population': ['Tao mixing', 'written joint premise (J)', 'written record-density bounds'],
                                     'independent_gap_population': ['Tao mixing', 'written record-density bounds']},
           'not_kernel_formalized': ['Renewal probability factorization', 'Infinite exponential-moment remainder',
                                     'Mixing and total-variation assembly', 'Conditional-history and asymptotic theorems'],
           'not_proved': ['Vanishing of every actual infinity atom', 'Fairness after an exponentially rare history',
                         'A fresh block after the original linear window', 'Exclusion of all cycles and divergence'],
           'censoring': 'Finite nonentry is censored; zeros after reaching one are absorbing marks, not new records',
           'commands': [f'python3 verify_record_renewal.py --threads {args.threads} --max-depth {args.max_depth}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary, 'manifest_entries': len(files),
                      'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
