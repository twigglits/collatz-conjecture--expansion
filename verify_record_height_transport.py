#!/usr/bin/env python3
"""Exact finite checks for the written joint odd-record height transport.

The probability coupling, bin-boundary argument and infinite asymptotics
remain written. Finite nonentry is censored, never called infinite.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

import verify_record_waiting_law as waiting
import verify_record_stationarity as stationarity

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'results/record-height-transport'
SOURCE = ROOT/'lean/RecordHeightTransport.lean'
CENSORED = -1


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    records = {}
    for name in ('record-stationarity', 'record-renewal', 'record-waiting-law',
                 'record-correction-tail', 'horizon-transfer', 'coefficient-stopping'):
        path = ROOT/'results'/name/'verification.json'
        rec = json.loads(path.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT/file) == digest, (name, file)
        records[name] = {'manifest_entries': len(rec['sha256']), 'record_sha256': sha(path)}
    return records


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and waiting.COMMIT in version
    roots = re.findall(r'^theorem (\w+)', SOURCE.read_text(), re.M)
    assert len(roots) == 10
    modules = [('CollatzAffine.lean', 'CollatzAffine'),
               ('lean/RecordWaitingLaw.lean', 'RecordWaitingLaw'),
               ('lean/RecordRenewal.lean', 'RecordRenewal'),
               ('lean/RecordStationarity.lean', 'RecordStationarity'),
               ('lean/RecordHeightTransport.lean', 'RecordHeightTransport')]
    for file, _ in modules:
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in (ROOT/file).read_text(), (file, token)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-height-transport-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for file, name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o', str(folder/(name+'.olean')),
                                str(ROOT/file)], cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
            if name != 'CollatzAffine':
                assert not p.stdout.strip(), p.stdout
        audit = folder/'Audit.lean'
        audit.write_text('import RecordHeightTransport\n'+''.join(
            f'#print axioms RecordHeightTransport.{name}\n' for name in roots))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env, capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                       p.stdout, re.M)
    axioms = {name.split('.')[-1]: sorted(a.strip() for a in raw.replace('\n', ' ').split(',') if a.strip())
              for name, raw in found}
    assert set(axioms) == set(roots)
    assert all(set(a) <= {'propext', 'Quot.sound', 'Classical.choice'} for a in axioms.values())
    (OUT/'axioms.txt').write_text(p.stdout)
    return {'version': version, 'roots': len(roots), 'axioms': axioms,
            'native_evaluation': False, 'fresh_modules': [name for _, name in modules],
            'elapsed_seconds': round(time.monotonic()-started, 3)}


def quantile_checks():
    long_count = short_count = 0
    for M in range(17):
        for q in range(17):
            for u in range(M+1):
                for r in range(u+1):
                    for h in range(q+1):
                        assert (q+1)*(r+M*h) <= (M*q+u)*h+M*(q+1)
                        assert (M*q+u)*(h+1) <= (q+1)*(r+M*h)+M*(q+1)
                        long_count += 1
                for r in range(u, M+1):
                    for h in range(q):
                        assert q*(r+M*h) <= (M*q+u)*h+M*q
                        assert (M*q+u)*(h+1) <= q*(r+M*h)+M*q
                        short_count += 1
    offsets = (F(0), F(1, 3), F(1, 2), F(999, 1000))
    moduli = (1, 2, 4, 8, 32, 128)
    lengths = sorted(set(range(1, 129)) | {3**i for i in range(9)})
    endpoints = 0
    for N in lengths:
        for M in moduli:
            q, u = divmod(N, M)
            for r in range(min(N, M)):
                K = q+(r < u)
                assert K > 0
                for h in range(K):
                    k = r+M*h
                    assert k < N
                    for v in (h, h+1):
                        assert abs(K*k-N*v) <= M*K
                    for theta in offsets:
                        tn, td = theta.numerator, theta.denominator
                        for v in (h, h+1):
                            assert abs(K*(k*td+tn)-N*td*v) <= (M+1)*td*K
                            endpoints += 1
    return {'long_class_parameter_cases': long_count,
            'short_class_parameter_cases': short_count,
            'rational_quantile_endpoint_checks': endpoints,
            'max_progression_length': max(lengths), 'moduli': list(moduli),
            'fractional_offsets': [str(x) for x in offsets]}


def progression_bin_checks():
    rows = []
    for N in (1, 2, 3, 7, 16, 31, 64, 127, 243, 729, 2187, 6561):
        for M in (1, 2, 4, 8, 32, 128):
            for theta in (F(0), F(1, 3), F(1, 2), F(999, 1000)):
                tn, td = theta.numerator, theta.denominator
                for J in (1, 2, 3, 7, 16):
                    cells = Counter((k % M, (J*(k*td+tn))//(N*td)) for k in range(N))
                    assert all(0 <= b < J for _, b in cells)
                    C = M*J
                    numerator = sum(abs(C*c-N) for c in cells.values())+(C-len(cells))*N
                    distance = F(numerator, 2*C*N)
                    u = N % M
                    delta = F(u*(M-u), M*N)
                    bound = delta+F(2*(J+1)*(M+1), N)
                    assert distance <= bound
                    rows.append({'length': N, 'modulus': M, 'bins': J, 'offset': str(theta),
                                 'joint_tv': str(distance), 'bound': str(bound),
                                 'bound_below_one': bound < 1})
    return {'exact_joint_laws': len(rows),
            'informative_bounds': sum(row['bound_below_one'] for row in rows),
            'rows': rows}


def actual_records(y, H):
    if y == 1:
        return []
    z = best = y
    K = B = 0
    result = []
    for t in range(1, H+1):
        bit = z & 1
        B = 3**bit*B+bit*2**(t-1)
        K += bit
        z = waiting.T(z)
        assert 2**t*z == 3**K*y+B
        if z & 1 and z < best:
            assert 3**K < 2**t and 3*B <= K*2**t
            result.append((t, K, z, B))
            best = z
            if z == 1:
                break
    return result


def large_height_checks():
    starts = records = 0
    for H in (8, 16, 32, 64):
        n = H+2
        S = 2*3**n
        for offset in range(256):
            y = 3**H+2+2*offset
            assert y < S and y > 3**H
            for A, K, z, B in actual_records(y, H):
                lam = F(3**K, 2**A)
                V = F(z, S)/lam
                error = F(B, 3**K*S)
                assert V-F(y, S) == error
                assert 0 <= error <= F(H*2**H, 3*S)
                assert 0 <= F(z, S)-lam*F(y, S) <= F(H, 3*S)
                records += 1
            starts += 1
    return {'large_actual_starts': starts, 'actual_odd_records': records,
            'max_clock': 64, 'affine_identity_checked_at_every_replayed_step': True,
            'eventual_entry_assumed': False}


def reused_models():
    previous = json.loads((ROOT/'results/record-stationarity/finite-checks.json').read_text())
    kernel = previous['finite_kernel']
    assert kernel['modulus'] == 27 and kernel['clock_cutoff'] == 48
    stationary = [F(p) for p in kernel['stationary_probabilities']]
    missing = F(kernel['missing_block_mass'])
    assert len(stationary) == 27 and sum(stationary) == 1 and 0 < missing < 1
    previous_wait = json.loads((ROOT/'results/record-waiting-law/finite-checks.json').read_text())
    star = {row['clock']: F(row['first_drop_mass']) for row in previous_wait['comparison_model']['rows']}
    clocks = {}
    cumulative = 0
    for t in range(2, 13):
        a = star[t]*2**(t-1)
        assert a.denominator == 1
        cumulative += a.numerator
        clocks[t] = F(cumulative, 2**t)
    tails = {}
    poly = {0: F(1)}
    for r in range(1, 4):
        nxt = Counter()
        for s, p in poly.items():
            for t, q in clocks.items():
                if s+t <= 12:
                    nxt[s+t] += p*q
        poly = nxt
        for H in (4, 8, 12):
            tails[r, H] = 1-sum(p for t, p in poly.items() if t <= H)
    return stationary, missing, tails


def actual_population_checks(stationary, missing, tails):
    words = record_words = replay_steps = 0
    rows = []
    for n in range(2, 11):
        counts, count, steps = waiting.central_records(n)
        total = sum(counts.values())
        words += count
        record_words += total
        replay_steps += steps
        S = 2*3**n
        paths = {y: actual_records(y, 12) for y in counts}
        for m in range(1, min(3, n//2)+1):
            q, N = 3**m, 3**(n-m)
            coarse, occupied, reference = Counter(), Counter(), Counter()
            for y, p in enumerate(stationary):
                reference[y % q] += p
            for y, count in counts.items():
                coarse[y % q] += count
                occupied[y % q] += 1
            fine_num = sum(abs(N*count-coarse[y % q]) for y, count in counts.items())
            fine_num += sum((N-occupied[a])*count for a, count in coarse.items())
            fine = F(fine_num, 2*N*total)
            for H in (4, 8, 12):
                M = 2**H
                u = N % M
                delta = F(u*(M-u), M*N)
                small = F(sum(c for y, c in counts.items() if y <= 3**H), total)
                epsilon = F(M+1, N)+F(H*M, 6*3**n)
                for J in (2, 4, 8):
                    joint = Counter()
                    for y, count in counts.items():
                        path = paths[y]
                        if len(path) < m or path[m-1][0] > H:
                            b = z = CENSORED
                        else:
                            A, K, endpoint, _ = path[m-1]
                            V = F(2**A*endpoint, 3**K*S)
                            b = min(J, (J*V.numerator)//V.denominator)
                            z = endpoint % q
                        joint[y % q, b, z] += count
                    overlap = F(0)
                    for (a, b, z), c in joint.items():
                        p = F(c, total)
                        reference_p = F(coarse[a], total*J)*reference[z] if 0 <= b < J and z >= 0 else F(0)
                        overlap += abs(p-reference_p)-reference_p
                    distance = (1+overlap)/2
                    bound = fine+delta+small+tails[m, H]+2*(J+1)*epsilon+m*missing
                    assert 0 <= distance <= 1 and distance <= bound
                    rows.append({'depth': n, 'record_and_residue_depth': m, 'clock': H, 'bins': J,
                                 'observed_cells': len(joint), 'joint_tv': str(distance),
                                 'fine_lift_tv': str(fine), 'progression_error': str(delta),
                                 'small_endpoint_mass': str(small), 'model_clock_tail': str(tails[m, H]),
                                 'height_error': str(epsilon), 'stationary_truncation_error': str(m*missing),
                                 'finite_bound': str(bound), 'bound_below_one': bound < 1})
    return {'central_words': words, 'strict_record_words': record_words,
            'canonical_shortcut_steps': replay_steps, 'joint_transport_checks': len(rows),
            'informative_bounds': sum(row['bound_below_one'] for row in rows),
            'observed_joint_cells': sum(row['observed_cells'] for row in rows),
            'censoring': 'Missing odd records by the finite clock receive a distinct mark',
            'rows': rows}


def overlap_checks():
    data = []
    for word in ((2,), (1, 4)):
        assert stationarity.first_drop(word)
        A = B = 0
        for a in word:
            B = 3*B+2**A
            A += a
        K = len(word)
        lo, hi = F(B, 2**A), F(3**K+B, 2**A)
        ternary_center = B*pow(2**A, -1, 3**K) % (3**K)
        assert ternary_center == 1
        assert F(3**K, 2**A)*F(1, 3**K) == F(1, 2**A)
        data.append({'word': list(word), 'clock': A, 'odd_steps': K,
                     'real_interval': [str(lo), str(hi)], 'ternary_modulus': 3**K,
                     'ternary_center': ternary_center})
    lo = max(F(row['real_interval'][0]) for row in data)
    hi = min(F(row['real_interval'][1]) for row in data)
    assert lo == F(1, 4) and hi == F(7, 16) and (hi-lo)/9 == F(1, 48)
    return {'blocks': data, 'intersection_real_interval': [str(lo), str(hi)],
            'intersection_ternary_class': '1 modulo 9', 'product_volume': '1/48',
            'scope': 'Images of [0,1) times Z_3; no assertion about an unknown stationary support'}


def scale_dependence_checks():
    witnesses = Counter()
    words = sequences = 0
    for total in range(1, 17):
        for word in stationarity.compositions(total):
            K = A = r = 0
            for a in word:
                K += 1
                A += a
                if 3**K < 2**A:
                    r += 1
                    K = A = 0
            words += 1
            if K:
                continue
            sequences += 1
            if 3**len(word)*4**r == 3**r*2**total:
                assert word == (2,)*r
                witnesses[r] += 1
    assert witnesses == Counter({r: 1 for r in range(1, 9)})
    for x in range(3):
        assert (3*x+1)*pow(4, -1, 3) % 3 == 1
        assert (3*x+1)*pow(8, -1, 3) % 3 == 2
    return {'valuation_words': words, 'complete_record_sequences': sequences,
            'max_total_clock': 16, 'unique_scale_witnesses': len(witnesses),
            'residue_two_mass_lower_bound': '1/8',
            'rows': [{'records': r, 'scale': str(F(3, 4)**r), 'atom_mass': str(F(1, 4)**r),
                      'tv_lower_bound': str(F(1, 4)**r/8)} for r in range(1, 9)],
            'scope': 'Finite witness checks; general unique-factorization and probability argument is written'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = authenticate()
    build = kernel(args.lean, args.threads)
    quantiles = quantile_checks()
    progressions = progression_bin_checks()
    print('Kernel, quantile bounds and exact progression/bin laws passed.', flush=True)
    large = large_height_checks()
    stationary, missing, tails = reused_models()
    actual = actual_population_checks(stationary, missing, tails)
    overlap = overlap_checks()
    dependence = scale_dependence_checks()
    finite = {'quantiles': quantiles, 'binned_progressions': progressions,
              'large_height_paths': large, 'actual_population': actual, 'rectangle_overlap': overlap,
              'scale_residue_dependence': dependence,
              'reused_stationary_model': {'modulus': 27, 'block_clock_cutoff': 48,
                                         'missing_block_mass': str(missing)}}
    (OUT/'finite-checks.json').write_text(json.dumps(finite, indent=2)+'\n')
    summary = {'kernel_roots': build['roots'],
               'quantile_parameter_cases': quantiles['long_class_parameter_cases']+quantiles['short_class_parameter_cases'],
               'rational_quantile_endpoints': quantiles['rational_quantile_endpoint_checks'],
               'progression_bin_laws': progressions['exact_joint_laws'],
               'informative_progression_bounds': progressions['informative_bounds'],
               'large_actual_starts': large['large_actual_starts'], 'large_odd_records': large['actual_odd_records'],
               'central_words': actual['central_words'], 'joint_transport_checks': actual['joint_transport_checks'],
               'informative_actual_bounds': actual['informative_bounds'],
               'scale_dependence_word_checks': dependence['valuation_words'],
               'unique_scale_witnesses': dependence['unique_scale_witnesses'],
               'rectangle_overlap_volume': overlap['product_volume']}
    files = ['docs/RECORD-HEIGHT-TRANSPORT.md', 'lean/RecordHeightTransport.lean',
             'verify_record_height_transport.py', 'CollatzAffine.lean',
             'lean/RecordWaitingLaw.lean', 'lean/RecordRenewal.lean', 'lean/RecordStationarity.lean',
             'verify_record_waiting_law.py', 'verify_record_stationarity.py',
             'docs/RECORD-RENEWAL.md', 'docs/RECORD-STATIONARITY.md', 'docs/RECORD-CORRECTION-TAIL.md',
             'results/record-waiting-law/finite-checks.json', 'results/record-stationarity/finite-checks.json',
             'results/record-height-transport/axioms.txt', 'results/record-height-transport/finite-checks.json']
    files += [f'results/{name}/verification.json' for name in inputs]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': inputs,
           'finite_summary': summary,
           'written_claims': ['Joint quantile coupling retaining initial height, coarse address and future bits',
                              'Actual odd-record height transport retaining complete future block tuples',
                              'Binned height/coarse-residue product approximation at every inverse-power rate',
                              'Exact scale/residue independence fails for every finite positive record count'],
           'analytic_dependencies': {'finite_transport_inequality': ['Written coupling', 'previous all-pairs arithmetic', 'written model stationarity'],
                                     'actual_independent_gap_asymptotics': ['Tao mixing', 'written record-density results'],
                                     'actual_central_asymptotics': ['Tao mixing', 'written premise (J)', 'written record-density results']},
           'not_kernel_formalized': ['Measure coupling and bin-boundary estimate', 'Infinite probability laws and stationarity',
                                     'Mixing and asymptotic conclusions'],
           'not_proved': ['Fresh full canonical law at the new physical height', 'Independence of physical height and final residue',
                         'Joint stationary density or disjoint stationary support', 'Exclusion of individual infinite waits, all cycles or divergence'],
           'external_context': {'title': 'Rational self-affine tiles', 'authors': ['Wolfgang Steiner', 'Jörg M. Thuswaldner'],
                                'url': 'https://www.math.tugraz.at/~tichy/publications/padic.pdf',
                                'use': 'Literature context only; no tile theorem imported'},
           'censoring': 'Finite nonentry is censored, never classified as infinite',
           'commands': [f'python3 verify_record_height_transport.py --threads {args.threads}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary,
                      'manifest_entries': len(files), 'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
