#!/usr/bin/env python3
"""Finite checks for the written stationary odd-record law.

Infinite probability identities, mixing, and asymptotic transfer remain
written. Every finite missing hit is censored, not called infinite.
"""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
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

import verify_record_waiting_law as waiting
import verify_record_renewal as renewal

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'results/record-stationarity'
SOURCE = ROOT/'lean/RecordStationarity.lean'
CENSORED = -1


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    result = {}
    for name in ('record-renewal', 'record-waiting-law', 'record-correction-tail',
                 'horizon-transfer', 'coefficient-stopping'):
        p = ROOT/'results'/name/'verification.json'
        rec = json.loads(p.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT/file) == digest, (name, file)
        result[name] = {'manifest_entries': len(rec['sha256']), 'record_sha256': sha(p)}
    return result


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and waiting.COMMIT in version
    roots = re.findall(r'^theorem (\w+)', SOURCE.read_text(), re.M)
    assert len(roots) == 14
    modules = [('CollatzAffine.lean', 'CollatzAffine'),
               ('lean/RecordWaitingLaw.lean', 'RecordWaitingLaw'),
               ('lean/RecordRenewal.lean', 'RecordRenewal'),
               ('lean/RecordStationarity.lean', 'RecordStationarity')]
    for file, _ in modules:
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in (ROOT/file).read_text(), (file, token)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-stationarity-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for file, name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o', str(folder/(name+'.olean')),
                                str(ROOT/file)], cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
            if name != 'CollatzAffine':
                assert not p.stdout.strip(), p.stdout
        audit = folder/'Audit.lean'
        audit.write_text('import RecordStationarity\n'+''.join(
            f'#print axioms RecordStationarity.{name}\n' for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env, capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                       p.stdout, re.M)
    axioms = {name.split('.')[-1]: sorted(a.strip() for a in raw.replace('\n', ' ').split(',') if a.strip())
              for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(a) <= {'propext', 'Quot.sound', 'Classical.choice'} for a in axioms.values())
    (OUT/'axioms.txt').write_text(p.stdout)
    return {'version': version, 'roots': len(roots), 'axioms': axioms, 'native_evaluation': False,
            'fresh_modules': [name for _, name in modules],
            'elapsed_seconds': round(time.monotonic()-started, 3)}


def compositions(total):
    for cuts in range(2**(total-1)):
        word, last = [], 0
        for i in range(1, total):
            if cuts >> (i-1) & 1:
                word.append(i-last)
                last = i
        yield tuple(word+[total-last])


def outer_data(word):
    total, multiplier, correction = 0, F(1), F(0)
    multipliers = []
    for i, a in enumerate(word, 1):
        total += a
        multiplier = F(3**i, 2**total)
        correction += multiplier/3
        multipliers.append(multiplier)
    return multipliers, correction


def first_drop(word):
    total = 0
    for i, a in enumerate(word, 1):
        total += a
        if 3**i < 2**total:
            return i == len(word)
    return False


def finite_word_checks(T=16, m=3):
    q = 3**m
    records = Counter({(0, 0, 0): 1})
    blocks = Counter()
    words = splits = 0
    for total in range(1, T+1):
        for word in compositions(total):
            n = len(word)
            multipliers, correction = outer_data(word)
            if all(v < 1 for v in multipliers):
                residue = correction.numerator*pow(correction.denominator, -1, q) % q
                records[n, total, residue] += 1
                k = max(range(n), key=multipliers.__getitem__)+1
                assert sum(v == multipliers[k-1] for v in multipliers) == 1
                block, tail = word[:k][::-1], word[k:]
                assert first_drop(block)
                tail_multipliers, tail_correction = outer_data(tail)
                assert all(v < 1 for v in tail_multipliers)
                _, prefix_correction = outer_data(word[:k])
                assert correction == prefix_correction + multipliers[k-1]*tail_correction
                splits += 1
            if first_drop(word):
                B = t = 0
                for a in word:
                    B = 3*B + 2**t
                    t += a
                blocks[n, total, B % q] += 1
            words += 1
    tails_by_total = defaultdict(list)
    for (n, t, residue), count in records.items():
        tails_by_total[t].append((n, residue, count))
    convolution = Counter()
    pairs = 0
    for (k, u, B), count in blocks.items():
        inv = pow(2**u, -1, q)
        for t in range(T-u+1):
            for n, residue, number in tails_by_total[t]:
                convolution[k+n, u+t, (3**k*residue+B)*inv % q] += count*number
                pairs += 1
    expected = records.copy()
    del expected[0, 0, 0]
    assert convolution == expected
    return {'valuation_words': words, 'maximum_splits': splits,
            'retained_total_residue_cells': len(expected), 'convolution_pairs': pairs,
            'max_total': T, 'modulus': q}


def block_kernel(star, H=48, m=3):
    q = 3**m
    alive = Counter({(0, 0): 1})
    blocks = Counter()
    for k in range(1, H+1):
        nxt = Counter()
        for (t, B), count in alive.items():
            newB = (3*B+2**t) % q
            for u in range(t+1, H+1):
                if 3**k < 2**u:
                    blocks[k, u, newB] += count
                else:
                    nxt[u, newB] += count
        alive = nxt
    clocks = Counter()
    matrix = [[0]*q for _ in range(q)]
    for (k, t, B), count in blocks.items():
        clocks[t] += count
        weight = count*2**(H-t)
        inv = pow(2**t, -1, q)
        for x in range(q):
            matrix[x][(3**k*x+B)*inv % q] += weight
    clock_law = {}
    cumulative = 0
    for t in range(2, H+1):
        a = star.get(t, F(0))*2**(t-1)
        assert a.denominator == 1
        cumulative += a.numerator
        assert clocks[t] == cumulative
        clock_law[t] = F(clocks[t], 2**t)
    W = sum(matrix[0])
    assert all(sum(row) == W for row in matrix) and 0 < W < 2**H
    power = matrix
    for _ in range(1, m):
        power = [[sum(power[x][u]*matrix[u][y] for u in range(q)) for y in range(q)]
                 for x in range(q)]
    assert all(row == power[0] for row in power)
    stationary_counts = power[0]
    assert all(sum(stationary_counts[x]*matrix[x][y] for x in range(q)) ==
               W*stationary_counts[y] for y in range(q))
    stationary = [F(c, W**m) for c in stationary_counts]
    missing = 1-F(W, 2**H)
    assert sum(clock_law.values()) == 1-missing
    # The universal m-block requirement is sharp for degree-one blocks.
    sharp_checks = 0
    for depth in range(1, 9):
        modulus = 3**depth
        inv = pow(4, -1, modulus)
        x, y = 0, 1
        for _ in range(depth-1):
            x, y = (3*x+1)*inv % modulus, (3*y+1)*inv % modulus
        assert x != y
        assert (3*x+1)*inv % modulus == (3*y+1)*inv % modulus
        sharp_checks += 1
    result = {'clock_cutoff': H, 'modulus': q, 'first_drop_block_cells': len(blocks),
              'clock_identity_checks': H-1, 'missing_block_mass': str(missing),
              'forgetting_rows': q, 'stationarity_cells': q, 'sharp_depth_checks': sharp_checks,
              'stationary_probabilities': [str(p) for p in stationary],
              'scope': 'Exact kernel conditioned on a block clock at most the stated cutoff'}
    return result, stationary, missing, clock_law


def record_dp(star, stationary, missing, N=256, T=768, m=3):
    q = 3**m
    dp = [[0]*q for _ in range(T+1)]
    dp[0][0] = 1
    inverses = [pow(2**t, -1, q) for t in range(T+1)]
    for n in range(1, N+1):
        prefix = [0]*q
        nxt = [[0]*q for _ in range(T+1)]
        threshold = 3**n
        for t in range(1, T+1):
            prefix = [x+y for x, y in zip(prefix, dp[t-1])]
            if 2**t > threshold:
                shift = 3**(n-1)*inverses[t] % q if n <= m else 0
                if shift:
                    for r, count in enumerate(prefix):
                        nxt[t][(r+shift) % q] = count
                else:
                    nxt[t] = prefix.copy()
        dp = nxt
    counts = [sum(dp[t][r]*2**(T-t) for t in range(N, T+1)) for r in range(q)]
    mass = F(sum(counts), 2**T)
    total_tail = F(sum(comb(T, k) for k in range(N)), 2**T)
    powers3 = [3**j for j in range(1026)]
    length_law = Counter()
    for t, p in star.items():
        if p:
            k = bisect_left(powers3, 2**t)-1
            length_law[k] += p
    renewal_mass = [F(1)]
    for n in range(1, N+1):
        renewal_mass.append(sum((length_law[k]*renewal_mass[n-k] for k in range(1, n+1)), F(0)))
    exact = renewal_mass[N]
    assert 0 <= exact-mass <= total_tail
    distribution = [F(c, sum(counts)) for c in counts]
    distance = sum(abs(a-b) for a, b in zip(distribution, stationary))/2
    qlo = F(2863153965297, 10**13)
    qhi = F(2863153965302, 10**13)
    assert qlo < 2/(1+F(598530370438, 10**11))
    assert 2/(1+F(598530370437, 10**11)) < qhi
    assert exact >= qlo
    record_error = (2*exact-mass-qlo)/exact
    bound = m*missing+record_error
    assert distance <= bound
    return {'depth': N, 'total_cutoff': T, 'modulus': q,
            'exact_renewal_mass': str(exact), 'truncated_record_mass': str(mass),
            'omitted_total_probability': str(total_tail),
            'normalization_lower': str(qlo), 'normalization_upper': str(qhi),
            'stationary_comparison_tv': str(distance), 'comparison_bound': str(bound),
            'tv_decimal_illustration': float(distance), 'bound_decimal_illustration': float(bound),
            'scalar_renewal_steps': N}


def actual_records(y, H):
    if y == 1:
        return []
    z = best = y
    result = []
    for t in range(1, H+1):
        z = waiting.T(z)
        if z & 1 and z < best:
            result.append((t, z))
            best = z
            if z == 1:
                break
    return result


def actual_checks(stationary, missing, clocks, max_depth=10):
    cache = {}
    words = 0
    for n in range(2, max_depth+1):
        cache[n], count, _ = waiting.central_records(n)
        words += count
    continuation_rows = []
    for n in range(2, max_depth):
        for j in range(1, min(4, max_depth-n)+1):
            updated = Counter()
            for y, count in cache[n].items():
                z = best = y
                total = 0
                for _ in range(j):
                    v = 3*z+1
                    a = (v & -v).bit_length()-1
                    total += a
                    z = v >> a
                    record = z < best
                    best = min(best, z)
                if total == 2*j and record:
                    updated[z] += count
            if not updated:
                continuation_rows.append({'old_depth': n, 'extension': j, 'retained_words': 0})
                continue
            N = n+j
            fresh = cache[N]
            assert all(count <= fresh[y] for y, count in updated.items())
            total, fresh_total = sum(updated.values()), sum(fresh.values())
            cap = (6*3**N+N*4**j-1)//(3*4**j)
            assert max(updated) < 2*3**n and max(updated) <= cap
            energy = F(3**N*sum(c*c for c in updated.values()), total**2)
            assert energy >= 3**j and energy >= F(3**N, (cap+1)//2)
            tv = sum(abs(F(updated.get(y, 0), total)-F(fresh.get(y, 0), fresh_total))
                     for y in set(updated)|set(fresh))/2
            support_mass = F(sum(c for y, c in fresh.items() if y < 2*3**n), fresh_total)
            assert tv >= 1-support_mass
            continuation_rows.append({'old_depth': n, 'extension': j, 'retained_words': total,
                                      'distinct_endpoints': len(updated), 'fresh_words': fresh_total,
                                      'conditional_subset_mass': str(F(total, fresh_total)),
                                      'tv_to_fresh': str(tv), 'tv_decimal_illustration': float(tv),
                                      'density_energy': str(energy), 'energy_floor': 3**j})
    clock_tails = {}
    poly = {0: F(1)}
    for r in range(1, 4):
        nxt = Counter()
        for s, p in poly.items():
            for t, q in clocks.items():
                if s+t <= 16:
                    nxt[s+t] += p*q
        poly = nxt
        for H in (8, 12, 16):
            clock_tails[r, H] = 1-sum(p for t, p in poly.items() if t <= H)
    rows = []
    for n, counts in cache.items():
        total = sum(counts.values())
        paths = {y: actual_records(y, 16) for y in counts}
        for m in range(1, min(3, n//2)+1):
            q, N = 3**m, 3**(n-m)
            coarse, occupied = Counter(), Counter()
            reference = Counter()
            for y, p in enumerate(stationary):
                reference[y % q] += p
            for y, count in counts.items():
                coarse[y % q] += count
                occupied[y % q] += 1
            fine_num = sum(abs(N*count-coarse[y % q]) for y, count in counts.items())
            fine_num += sum((N-occupied[a])*count for a, count in coarse.items())
            fine = F(fine_num, 2*N*total)
            for H in (8, 12, 16):
                joint = Counter()
                for y, count in counts.items():
                    path = paths[y]
                    endpoint = path[m-1][1] % q if len(path) >= m and path[m-1][0] <= H else CENSORED
                    joint[y % q, endpoint] += count
                distance = renewal.joint_distance(joint, total, coarse, reference)
                M = 2**H
                u = N % M
                delta = F(u*(M-u), M*N)
                small = F(sum(c for y, c in counts.items() if y <= 3**H), total)
                bound = fine+delta+small+clock_tails[m, H]+m*missing
                assert distance <= bound
                rows.append({'depth': n, 'records_and_modulus_depth': m, 'clock': H,
                             'joint_tv': str(distance), 'finite_bound': str(bound),
                             'bound_below_one': bound < 1})
    return {'central_words': words, 'continuation_cases': len(continuation_rows),
            'nonempty_continuations': sum(row['retained_words'] > 0 for row in continuation_rows),
            'joint_forgetting_checks': len(rows),
            'informative_bounds': sum(row['bound_below_one'] for row in rows),
            'continuations': continuation_rows, 'joint_checks': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = authenticate()
    build = kernel(args.lean, args.threads)
    words = finite_word_checks()
    print('Kernel and finite maximum-split convolution passed.', flush=True)
    _, star, _ = waiting.coefficient_model()
    model, stationary, missing, clocks = block_kernel(star)
    dp = record_dp(star, stationary, missing)
    print('Stationary finite kernel, exact forgetting and depth-256 renewal comparison passed.', flush=True)
    actual = actual_checks(stationary, missing, clocks)
    finite = {'word_splits': words, 'finite_kernel': model, 'record_density_dp': dp,
              'actual_continuation': actual}
    (OUT/'finite-checks.json').write_text(json.dumps(finite, indent=2)+'\n')
    summary = {'kernel_roots': build['roots'], 'valuation_words': words['valuation_words'],
               'maximum_splits': words['maximum_splits'],
               'retained_total_residue_cells': words['retained_total_residue_cells'],
               'finite_modulus': model['modulus'], 'block_clock_cutoff': model['clock_cutoff'],
               'forgetting_rows': model['forgetting_rows'], 'renewal_depth': dp['depth'],
               'central_words': actual['central_words'],
               'nonempty_continuations': actual['nonempty_continuations'],
               'joint_forgetting_checks': actual['joint_forgetting_checks']}
    files = ['docs/RECORD-STATIONARITY.md', 'lean/RecordStationarity.lean',
             'verify_record_stationarity.py', 'CollatzAffine.lean', 'lean/RecordWaitingLaw.lean',
             'lean/RecordRenewal.lean', 'verify_record_waiting_law.py', 'verify_record_renewal.py',
             'docs/RECORD-CORRECTION-TAIL.md', 'docs/RECORD-RENEWAL.md',
             'results/record-stationarity/axioms.txt', 'results/record-stationarity/finite-checks.json']
    files += [f'results/{name}/verification.json' for name in inputs]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': inputs,
           'finite_summary': summary,
           'written_claims': ['Unique stationary ternary law for stochastic odd-record blocks',
                              'Exact normalization q_infinity=2/(1+E tau_star)',
                              'Conditional actual coarse-address forgetting',
                              'Full canonical endpoint-law restart fails at the extended depth'],
           'analytic_dependencies': {'stationarity_and_normalization': ['Written probability and limits; no mixing'],
                                     'actual_independent_gap_population': ['Tao mixing', 'written record-density arguments'],
                                     'actual_central_population': ['Tao mixing', 'written premise (J)', 'written record-density arguments']},
           'not_kernel_formalized': ['Infinite maximum partition and renewal limit', 'Probability normalization and clock expectations',
                                     'Stationary measure and uniqueness', 'Density bounds and asymptotic actual transfer'],
           'not_proved': ['Fresh full endpoint law after a record', 'Control at the changing real height',
                         'Exclusion of individual infinite waits or all cycles and divergence'],
           'censoring': 'Finite nonentry is censored, never classified as infinite',
           'commands': [f'python3 verify_record_stationarity.py --threads {args.threads}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary, 'manifest_entries': len(files),
                      'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
