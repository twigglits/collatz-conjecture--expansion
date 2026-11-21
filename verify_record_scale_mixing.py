#!/usr/bin/env python3
"""Exact finite support for written square-root record-scale mixing.

Infinite remainder bounds, probability couplings and characteristic limits
remain written. Finite nonentry is censored, never declared infinite.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import comb, sqrt
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

import verify_record_waiting_law as waiting
import verify_record_stationarity as stationarity
import verify_record_height_transport as height

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'results/record-scale-mixing'
SOURCE = ROOT/'lean/RecordScaleMixing.lean'
CENSORED = -1


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    records = {}
    for name in ('record-height-transport', 'record-stationarity', 'record-renewal',
                 'record-waiting-law', 'record-correction-tail', 'horizon-transfer',
                 'coefficient-stopping'):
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
    assert len(roots) == 12
    modules = [('CollatzAffine.lean', 'CollatzAffine')]
    modules += [('lean/'+name+'.lean', name) for name in
                ('RecordWaitingLaw', 'RecordRenewal', 'RecordStationarity',
                 'RecordHeightTransport', 'RecordScaleMixing')]
    for file, _ in modules:
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in (ROOT/file).read_text(), (file, token)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-scale-mixing-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for file, name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o', str(folder/(name+'.olean')),
                                str(ROOT/file)], cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
            if name != 'CollatzAffine':
                assert not p.stdout.strip(), p.stdout
        audit = folder/'Audit.lean'
        audit.write_text('import RecordScaleMixing\n'+''.join(
            f'#print axioms RecordScaleMixing.{name}\n' for name in roots))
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


def shape_recurrence(H):
    alive = [1]
    p3 = 1
    shapes = []
    for k in range(1, H):
        p3 *= 3
        h = p3.bit_length()
        if h > H:
            break
        assert 2**(h-1) < p3 < 2**h
        even, odd = sum(alive[::2]), sum(alive[1::2])
        shapes.append((k, h, even, odd))
        nxt, running = [], 0
        for t in range(h):
            nxt.append(running)
            if t < len(alive):
                running += alive[t]
        alive = nxt
    return shapes


def moment_certificate(H=512):
    shapes = shape_recurrence(H)
    masses = {k: F(even+odd, 2**(h-1)) for k, h, even, odd in shapes}
    assert masses[1] == F(1, 2) and masses[2] == F(1, 8)
    # Independent fair-bit first-hit recurrence, retaining the odd count.
    alive = {1: 1}
    bit_masses = Counter()
    p3 = [3**k for k in range(H+2)]
    survival_checks = 0
    old = json.loads((ROOT/'results/record-waiting-law/finite-checks.json').read_text())
    old_rows = {row['clock']: row for row in old['comparison_model']['rows']}
    comparisons = 0
    for t in range(2, H+1):
        nxt, dead = Counter(), 0
        for k, count in alive.items():
            for j in (k, k+1):
                if p3[j] < 2**t:
                    assert 2**(t-1) < p3[j] and p3[j].bit_length() == t
                    bit_masses[j] += F(count, 2**(t-1))
                    dead += count
                else:
                    nxt[j] += count
        alive = nxt
        if t % 8 == 0:
            assert F(sum(alive.values()), 2**(t-1)) <= F(3, 4)*F(7, 9)**(t//8)
            survival_checks += 1
        if t in old_rows:
            assert F(dead, 2**(t-1)) == F(old_rows[t]['first_drop_mass'])
            comparisons += 1
    assert dict(bit_masses) == masses
    mass = sum(masses.values())
    assert 1-mass == F(sum(alive.values()), 2**(H-1))
    k2 = rho = cross = covd = d2 = F(0)
    for k, h, even, odd in shapes:
        pk = masses[k]
        signed_count = even-odd if h % 2 == 0 else odd-even
        s = F(signed_count, 2**(h-1))
        d = h-2*k
        pi = pk/2+s/6
        assert 0 <= pi <= pk
        k2 += k*k*pk
        rho += pi
        cross += k*pi
        covd += s*F(3*d-1, 18)
        d2 += (d*d+2*d+3)*pk
    q, B = F(7, 9), H//8
    tail = F(3, 4)*q**B
    t1 = H*tail+6*q**B/(1-q)
    t2 = H*H*tail+q**B*((96*B+48)/(1-q)+96*q/(1-q)**2)
    assert 1-mass <= tail
    mu_lo, mu_hi = F(3492651852185, 10**12), F(3492651852190, 10**12)
    assert 2*mu_hi < 7
    var_k_hi = k2+t2-mu_lo*mu_lo
    cov_d_lo, cov_d_hi = covd-t1/6-tail/18, covd+t1/6+tail/18
    cov_k_lo, cov_k_hi = cross-mu_hi*(rho+tail), cross+t1-mu_lo*rho
    assert var_k_hi < 29 and cov_d_hi < -F(1, 100) and cov_k_hi < -F(1, 10)
    assert d2 < 2*mu_hi and 2*mu_lo < d2+t2+2*t1+3*tail
    assert var_k_hi < F(28548169, 10**6)
    assert -F(14855420, 10**9) < cov_d_lo and cov_d_hi < -F(14841237, 10**9)
    assert -F(185636413, 10**9) < cov_k_lo and cov_k_hi < -F(185593621, 10**9)
    result = {'clock_cutoff': H, 'shape_depths': len(shapes),
              'independent_shape_bit_matches': len(masses),
              'authenticated_clock_rows_reused': comparisons, 'finite_survival_checks': survival_checks,
              'truncated_mass': str(mass), 'written_tail_mass_bound': str(tail),
              'written_first_moment_tail_bound': str(t1), 'written_second_moment_tail_bound': str(t2),
              'mean_K_interval': [str(mu_lo), str(mu_hi)], 'variance_K_upper': str(var_k_hi),
              'variance_D_identity': 'Var(D)=E(A)=2E(K)<7; written infinite stopping argument',
              'rho_one_interval': [str(rho), str(rho+tail)],
              'covariance_D_indicator_interval': [str(cov_d_lo), str(cov_d_hi)],
              'covariance_K_indicator_interval': [str(cov_k_lo), str(cov_k_hi)],
              'decimal_illustrations': {'variance_K_upper': float(var_k_hi),
                                       'covariance_D_interval': [float(cov_d_lo), float(cov_d_hi)],
                                       'covariance_K_interval': [float(cov_k_lo), float(cov_k_hi)]},
              'scope': 'Exact finite inputs and rational enclosure arithmetic; infinite remainder is written'}
    return result, shapes


def stopped_bit_checks(max_H=16):
    rows = []
    for H in range(1, max_H+1):
        sum_d = sum_d2 = sum_clock = hits = 0
        for bits in range(2**H):
            K = 1
            D = 0
            A = H
            for t in range(1, H+1):
                bit = (bits >> (t-1)) & 1
                D += 1-2*bit
                if 3**K < 2**t and bit:
                    A = t
                    assert D == A-2*K
                    hits += 1
                    break
                K += bit
            sum_d += D
            sum_d2 += D*D
            sum_clock += A
        assert sum_d == 0 and sum_d2 == sum_clock
        rows.append({'clock_cutoff': H, 'fair_words': 2**H, 'odd_record_hits': hits,
                     'stopped_sum_numerator': sum_d, 'square_and_clock_numerator': sum_clock})
    return {'fair_words': sum(row['fair_words'] for row in rows),
            'stopped_mean_square_identities': len(rows), 'rows': rows}


def translation_checks():
    peak_cases = 0
    for L in range(257):
        counts = [comb(L, k) for k in range(L+1)]
        peak = max(counts)
        variation = counts[0]+counts[-1]+sum(abs(a-b) for a, b in zip(counts, counts[1:]))
        assert variation == 2*peak
        assert peak*peak*(L+1) <= 4**L
        peak_cases += 1
    reciprocal_cases = 0
    for N in range(1, 129):
        value = sum((F(comb(N, l)*3**(N-l), 4**N*(l+1)) for l in range(N+1)), F(0))
        assert value == 4*(1-F(3, 4)**(N+1))/(N+1)
        reciprocal_cases += 1
    rows = []
    for N in (1, 2, 4, 8, 16, 32, 64):
        cutoff = 4*N+32
        masses = [F(comb(N+t-1, t), 2**(N+t)) for t in range(cutoff+9)]
        for d in range(-8, 9):
            pa = pb = dist = F(0)
            for x in range(min(0, d), cutoff+1):
                a = masses[x] if x >= 0 else F(0)
                b = masses[x-d] if x-d >= 0 else F(0)
                pa += a
                pb += b
                dist += abs(a-b)
            distance = (dist+abs(pa-pb))/2
            assert distance*distance*4*(2*N-1) <= d*d
            rows.append({'summands': N, 'shift': d, 'observed_cutoff': cutoff,
                         'coarsened_translation_tv': str(distance),
                         'bound_below_one': d*d < 4*(2*N-1)})
    return {'binomial_peak_cases': peak_cases, 'binomial_reciprocal_identities': reciprocal_cases,
            'negative_binomial_translation_checks': len(rows),
            'informative_translation_bounds': sum(row['bound_below_one'] for row in rows),
            'tail_handling': 'Common observation map collapses the unbounded upper tail to a separate mark',
            'rows': rows}


def truncated_block_counts(shapes, H):
    counts = Counter()
    for k, h, even, odd in shapes:
        if h > H:
            break
        for a in range(h, H+1):
            d = a-2*k
            c1, c2 = (even, odd) if a % 2 == 0 else (odd, even)
            counts[d, 1] += c1*2**(H-a)
            counts[d, 2] += c2*2**(H-a)
    return Counter({key: count for key, count in counts.items() if count})


def block_enumeration_check(shapes, H=16):
    observed = Counter()
    words = blocks = 0
    for total in range(1, H+1):
        for word in stationarity.compositions(total):
            words += 1
            if stationarity.first_drop(word):
                blocks += 1
                z = 1 if word[-1] % 2 == 0 else 2
                observed[total-2*len(word), z] += 2**(H-total)
    assert observed == truncated_block_counts(shapes, H)
    return {'valuation_words': words, 'first_record_words': blocks, 'joint_D_residue_cells': len(observed),
            'max_total_clock': H}


def dependence_checks(shapes, H=192, max_r=16):
    joint = truncated_block_counts(shapes, H)
    marginal = Counter()
    c1 = 0
    for (d, z), count in joint.items():
        marginal[d] += count
        if z == 1:
            c1 += count
    W = sum(marginal.values())
    missing = 1-F(W, 2**H)
    assert 0 < missing < 1
    selected = {1, 2, 4, 8, 16}
    dp = Counter({0: 1})
    rows = []
    items = list(marginal.items())
    ones = [(d, count) for (d, z), count in joint.items() if z == 1]
    for r in range(1, max_r+1):
        nxt = Counter()
        for s, count in dp.items():
            for d, number in items:
                nxt[s+d] += count*number
        assert sum(nxt.values()) == W**r
        if r in selected:
            joint_one = Counter()
            for s, count in dp.items():
                for d, number in ones:
                    joint_one[s+d] += count*number
            assert sum(joint_one.values()) == c1*W**(r-1)
            numerator = sum(abs(W*joint_one[s]-count*c1) for s, count in nxt.items())
            distance = F(numerator, W**(r+1))
            error = (2*r+1)*missing
            lower = distance-error
            assert lower > 0
            rows.append({'records': r, 'total_D_cells': len(nxt), 'truncated_model_joint_tv': str(distance),
                         'full_model_comparison_error': str(error),
                         'full_model_D_residue_tv_lower': str(lower),
                         'sqrt_r_times_truncated_tv_decimal_illustration': sqrt(r)*float(distance)})
        dp = nxt
    return {'block_clock_cutoff': H, 'missing_one_block_mass': str(missing),
            'joint_D_residue_cells': len(joint), 'positive_full_model_lower_bounds': len(rows),
            'rows': rows, 'scope': 'Exact truncated convolutions and explicit coupling error; no empirical asymptotic extrapolation'}


def finite_record_models(H=12):
    models = {}
    for m in (1, 2):
        q = 3**m
        blocks = Counter()
        for total in range(1, H+1):
            for word in stationarity.compositions(total):
                if not stationarity.first_drop(word):
                    continue
                A = B = 0
                for a in word:
                    B = 3*B+2**A
                    A += a
                blocks[len(word), A, B % q] += 1
        state = Counter({(0, 0, 0): 1})
        for _ in range(m):
            nxt = Counter()
            for (A, K, z), count in state.items():
                for (k, a, B), number in blocks.items():
                    if A+a <= H:
                        endpoint = (3**k*z+B)*pow(2**a, -1, q) % q
                        nxt[A+a, K+k, endpoint] += count*number
            state = nxt
        models[m] = state
    return models


def binned_model(state, H, J):
    law = Counter()
    mass = F(0)
    for (A, K, z), count in state.items():
        if A > H:
            continue
        p = F(count, 2**A)
        lam = F(3**K, 2**A)
        assert 0 < lam < 1
        mass += p
        for b in range(J):
            length = min(lam, F(b+1, J))-F(b, J)
            if length > 0:
                law[b, z] += p*length/lam
    assert 0 < mass <= 1
    law[CENSORED, CENSORED] = 1-mass
    assert sum(law.values()) == 1
    return law


def actual_physical_checks():
    models = finite_record_models()
    reference = {(m, H, J): binned_model(state, H, J)
                 for m, state in models.items() for H in (4, 8, 12) for J in (2, 8, 32)}
    sources = records = 0
    rows = []
    for n in range(4, 11):
        total, S = 3**n, 2*3**n
        paths = {y: height.actual_records(y, 12) for y in range(1, S, 2)}
        sources += len(paths)
        records += sum(map(len, paths.values()))
        for m in (1, 2):
            q, N = 3**m, 3**(n-m)
            for H in (4, 8, 12):
                M = 2**H
                u = N % M
                delta = F(u*(M-u), M*N)
                small = F(min(total, (3**H+1)//2), total)
                error = F(M+1, N)+F(H, 6*3**n)
                for J in (2, 8, 32):
                    observed = Counter()
                    model = reference[m, H, J]
                    for y, path in paths.items():
                        if len(path) >= m and path[m-1][0] <= H:
                            endpoint = path[m-1][2]
                            b, z = J*endpoint//S, endpoint % q
                            assert 0 <= b < J
                        else:
                            b = z = CENSORED
                        observed[y % q, b, z] += 1
                    adjustment = F(0)
                    for (a, b, z), count in observed.items():
                        p = F(count, total)
                        ref = model.get((b, z), F(0))/q
                        adjustment += abs(p-ref)-ref
                    distance = (1+adjustment)/2
                    bound = delta+small+2*(J+1)*F(M, 3**m)*error
                    assert isinstance(distance, F) and isinstance(bound, F)
                    assert 0 <= distance <= 1 and distance <= bound
                    rows.append({'depth': n, 'initial_and_final_residue_depth': m, 'records': m,
                                 'clock': H, 'physical_height_bins': J, 'joint_cells': len(observed),
                                 'censored_correlated_model_tv': str(distance),
                                 'finite_bound': str(bound), 'bound_below_one': bound < 1})
    return {'uniform_odd_sources': sources, 'replayed_odd_records': records,
            'censored_physical_transfer_checks': len(rows),
            'informative_bounds': sum(row['bound_below_one'] for row in rows),
            'observed_joint_cells': sum(row['joint_cells'] for row in rows),
            'population': 'Complete uniform odd intervals below 2*3^n for 4<=n<=10; not canonical word sampling',
            'comparison': 'Both laws censored at the same clock; correlated model retains scale/residue dependence',
            'rows': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = authenticate()
    build = kernel(args.lean, args.threads)
    moments, shapes = moment_certificate()
    stopped = stopped_bit_checks()
    translations = translation_checks()
    words = block_enumeration_check(shapes)
    print('Kernel, two moment recurrences, finite stopping identities and translation checks passed.', flush=True)
    dependence = dependence_checks(shapes)
    print('Exact scale-statistic/residue convolutions and full-model lower bounds passed.', flush=True)
    actual = actual_physical_checks()
    finite = {'moment_certificate': moments, 'stopped_fair_bits': stopped,
              'translation_kernels': translations, 'block_enumeration': words,
              'finite_dependence': dependence, 'actual_physical_transfer': actual}
    (OUT/'finite-checks.json').write_text(json.dumps(finite, indent=2)+'\n')
    summary = {'kernel_roots': build['roots'], 'moment_clock_cutoff': moments['clock_cutoff'],
               'shape_bit_matches': moments['independent_shape_bit_matches'],
               'stopped_fair_words': stopped['fair_words'],
               'translation_checks': translations['negative_binomial_translation_checks'],
               'valuation_words': words['valuation_words'],
               'positive_full_model_dependence_bounds': dependence['positive_full_model_lower_bounds'],
               'uniform_odd_sources': actual['uniform_odd_sources'],
               'censored_physical_transfer_checks': actual['censored_physical_transfer_checks'],
               'informative_actual_bounds': actual['informative_bounds']}
    files = ['docs/RECORD-SCALE-MIXING.md', 'lean/RecordScaleMixing.lean', 'verify_record_scale_mixing.py',
             'CollatzAffine.lean', 'lean/RecordWaitingLaw.lean', 'lean/RecordRenewal.lean',
             'lean/RecordStationarity.lean', 'lean/RecordHeightTransport.lean',
             'verify_record_waiting_law.py', 'verify_record_stationarity.py', 'verify_record_height_transport.py',
             'docs/RECORD-WAITING-LAW.md', 'docs/RECORD-STATIONARITY.md', 'docs/RECORD-HEIGHT-TRANSPORT.md',
             'results/record-waiting-law/finite-checks.json',
             'results/record-scale-mixing/axioms.txt', 'results/record-scale-mixing/finite-checks.json']
    files += [f'results/{name}/verification.json' for name in inputs]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': inputs,
           'finite_summary': summary,
           'written_claims': ['Independent geometric excess clock and Var(A-2K)=E(A)',
                              'Explicit two-dimensional translation smoothing of accumulated record marks',
                              'Scale/residue and physical-height/residue dependence is Theta(r^-1/2) at fixed depth',
                              'Conditional coarse residue control after selecting actual physical height bins',
                              'Actual binned physical-height/residue dependence is Theta(n^-1/2) at fixed depth under the stated inputs'],
           'analytic_dependencies': {'stochastic_model': ['Written stopping limit, moment remainders, couplings and characteristic expansions'],
                                     'actual_independent_gap_law': ['Tao mixing', 'previous written density and height-transport results'],
                                     'actual_central_law': ['Tao mixing', 'written premise (J)', 'previous written density and height-transport results']},
           'not_kernel_formalized': ['Infinite moment and covariance bounds', 'Translation-coupling probability theorem',
                                     'Characteristic-function lower limit', 'Actual-population asymptotic and conditional claims'],
           'not_proved': ['Fresh canonical restart at the smaller physical height', 'Control of all finer integer digits',
                         'Unrestricted rare-event conditioning', 'Exclusion of individual infinite waits, all cycles or divergence'],
           'finite_evidence_limits': ['Truncated dependence calculations retain their comparison error',
                                      'Actual finite transfer uses uniform odd intervals and a correlated censored model',
                                      'Finite numerical laws do not establish the infinite square-root theorem'],
           'censoring': 'Finite nonentry is censored, never classified as infinite',
           'commands': [f'python3 verify_record_scale_mixing.py --threads {args.threads}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary,
                      'manifest_entries': len(files), 'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
