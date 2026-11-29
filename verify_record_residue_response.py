#!/usr/bin/env python3
"""Exact support for written central record residue response.

Probability limits and differentiability remain written. No Collatz proof.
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
import sys
import tempfile
import time

import verify_record_fair_transfer as fair
import verify_record_stationarity as stationarity

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'results/record-residue-response'
SOURCE = ROOT/'lean/RecordResidueResponse.lean'
R = F(35, 36)
N, DEPTH, Q = 2048, 2, 9
UNITS = (1, 2, 4, 5, 7, 8)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    result = {}
    for name in ('record-fair-transfer', 'central-bridge-density', 'record-stationarity',
                 'record-tilt-singularity', 'record-correction-tail'):
        path = ROOT/'results'/name/'verification.json'
        rec = json.loads(path.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT/file) == digest, (name, file)
        result[name] = {'manifest_entries': len(rec['sha256']), 'record_sha256': sha(path)}
    return result


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and fair.COMMIT in version
    roots = re.findall(r'^theorem (\w+)', SOURCE.read_text(), re.M)
    assert len(roots) == 21
    modules = ['RecordCorrectionTail', 'SyracuseEnergy', 'RecordTiltSingularity',
               'RecordFairTransfer', 'CentralBridgeDensity', 'RecordResidueResponse']
    for name in modules:
        source = (ROOT/'lean'/f'{name}.lean').read_text()
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in source, (name, token)
    reused = ['CentralBridgeDensity.probability_mode', 'RecordFairTransfer.score_absolute_budget',
              'RecordFairTransfer.first_exit_arithmetic']
    names = ['RecordResidueResponse.'+name for name in roots]+reused
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-residue-response-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o', str(folder/(name+'.olean')),
                                str(ROOT/'lean'/f'{name}.lean')],
                               cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not (p.stdout+p.stderr).strip(), p.stdout+p.stderr
        audit = folder/'Audit.lean'
        audit.write_text('import RecordResidueResponse\n'+''.join(f'#print axioms {name}\n' for name in names))
        p = subprocess.run([lean, str(audit)], cwd=folder, env=env, capture_output=True, text=True)
        assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                       p.stdout, re.M)
    axioms = {name: sorted(a.strip() for a in raw.replace('\n', ' ').split(',') if a.strip())
              for name, raw in found}
    assert set(axioms) == set(names)
    assert all(set(a) <= {'propext', 'Quot.sound', 'Classical.choice'} for a in axioms.values())
    (OUT/'axioms.txt').write_text(p.stdout)
    return {'version': version, 'new_roots': len(roots), 'reused_roots_audited': reused,
            'axioms': axioms, 'native_evaluation': False, 'fresh_modules': modules,
            'elapsed_seconds': round(time.monotonic()-start, 3)}


def gap_counts():
    cap = (3**N).bit_length()-1
    inv = [pow(2, -t, Q) for t in range(cap+1)]
    dp = [[0]*(cap+1) for _ in range(Q)]
    dp[0][0] = 1
    power, base, rows, central = 1, None, [], {}
    for j in range(1, N+1):
        power *= 3
        H = power.bit_length()-1
        nxt = [[0]*(cap+1) for _ in range(Q)]
        exits = [0]*Q
        for z in ((0,) if j == 1 else UNITS):
            acc, old = 0, dp[z]
            if j > DEPTH:
                dest = nxt[z]
                for t in range(1, cap+1):
                    acc += old[t-1]
                    if t <= H:
                        assert acc == 0 or t == H
                        exits[z] += acc
                    else:
                        dest[t] = acc
            else:
                for t in range(1, cap+1):
                    acc += old[t-1]
                    zz = (z+3**(j-1)*inv[t]) % Q
                    if t <= H:
                        assert acc == 0 or t == H
                        exits[zz] += acc
                    else:
                        nxt[zz][t] += acc
        dp = nxt
        rows.append((j, H, exits))
        if j == DEPTH:
            base = [row[:] for row in dp]
        if 2*j <= cap and (DEPTH < j <= 256 or j in (512, 1024)):
            central[j] = [dp[z][2*j] for z in range(Q)]
        if j % 512 == 0:
            print(f'Gap residue recurrence reached {j} exits.', flush=True)
    return cap, base, rows, central


def binary_counts(cap):
    powers = [3**j for j in range(N+2)]
    dp = [[0]*Q for _ in range(N+1)]
    dp[0][0] = 1
    exits = [[0]*Q for _ in range(N+1)]
    two = 1
    for t in range(1, cap+1):
        two *= 2
        inv = pow(2, -t, Q)
        nxt = [[0]*Q for _ in range(N+1)]
        for j in range(min(t, N)):
            old = dp[j]
            if not any(old):
                continue
            shift = powers[j]*inv % Q if j < DEPTH else 0
            accepted = powers[j+1] < two
            if not accepted:
                assert t == powers[j+1].bit_length()-1
            for z, count in enumerate(old):
                if count:
                    nxt[j][z] += count
                    zz = (z+shift) % Q
                    if accepted:
                        nxt[j+1][zz] += count
                    else:
                        exits[j+1][zz] += count
        dp = nxt
        if t % 1024 == 0:
            print(f'Binary residue recurrence reached clock {t}.', flush=True)
    return exits


def point(x):
    return F(x), F(x)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def mul(x, y):
    v = [a*b for a in x for b in y]
    return min(v), max(v)


def div(x, y):
    assert 0 < y[0]
    return mul(x, (1/y[1], 1/y[0]))


def absolute(x):
    if x[0] >= 0:
        return x
    if x[1] <= 0:
        return -x[1], -x[0]
    return F(0), max(-x[0], x[1])


def sum_intervals(xs):
    out = point(0)
    for x in xs:
        out = add(out, x)
    return out


def outward(x, digits=13):
    scale = 10**digits
    low = x[0].numerator*scale//x[0].denominator
    high = -((-x[1].numerator*scale)//x[1].denominator)
    return [str(F(low, scale)), str(F(high, scale))]


def response_intervals(base, rows, parent):
    cutoff = 256
    den = 2**rows[-1][1]
    raw = {key: [] for key in ('G', 'B', 'G1', 'G2')}
    for z in range(Q):
        a = c = g1 = g2 = 0
        for t in range(DEPTH, cutoff+1):
            w = base[z][t]*(den//2**t)
            D = t-2*DEPTH
            a += w
            c += (2*DEPTH+3*D-D*D)*w
            g1 += -2*D*w
            g2 += 4*(D*D-t)*w
        for j, H, counts in rows[DEPTH:]:
            w = counts[z]*(den//2**H)
            D = H-2*j
            a -= w
            c -= (2*j+3*D-D*D)*w
            g1 -= -2*D*w
            g2 -= 4*(D*D-H)*w
        raw['G'].append(F(a, den))
        raw['B'].append(F(c, 4*den))
        raw['G1'].append(F(g1, den))
        raw['G2'].append(F(g2, den))
        assert F(c, 4*den) == -F(g2, 16*den)-F(g1, 4*den)
    q = (F(parent['q_partial'])-F(parent['q_remainder_upper']), F(parent['q_partial']))
    c = (F(parent['coefficient_partial']),
         F(parent['coefficient_partial'])+F(parent['coefficient_remainder_upper']))
    t0, t1, t2 = (fair.tail_moment(N, k) for k in range(3))
    q1p = sum(F(2*(H-2*j)*sum(counts), 2**H) for j, H, counts in rows)
    q2p = -sum(F(4*((H-2*j)**2-H)*sum(counts), 2**H) for j, H, counts in rows)
    q1 = q1p-2*t1, q1p+2*t1
    q2 = q2p-12*t2, q2p+12*t2
    assert sub(point(0), add(div(q2, point(16)), div(q1, point(4))))[0] <= c[1]
    M2 = sum(F(j*j*sum(counts), 2**H) for j, H, counts in rows)
    assert M2+t2 < 13
    b0 = 2**DEPTH*F(3, 4)**cutoff
    b2 = (9*DEPTH**2+6*DEPTH)*b0
    errors = {'G': b0+t0, 'B': b2+t2, 'G1': 2*b2+2*t1, 'G2': 8*b2+12*t2}
    sigma, gamma, derivative, cells = [], [], [], []
    for z in range(Q):
        iv = {key: (value[z]-errors[key], value[z]+errors[key]) for key, value in raw.items()}
        if z not in UNITS:
            assert all(value[z] == 0 for value in raw.values())
            iv = {key: point(0) for key in raw}
        ss = div(iv['G'], q)
        gg = div(sub(mul(iv['B'], q), mul(iv['G'], c)), mul(q, q))
        dd = div(sub(mul(iv['G1'], q), mul(iv['G'], q1)), mul(q, q))
        sigma.append(ss)
        gamma.append(gg)
        derivative.append(dd)
        cells.append({'residue': z, 'stationary_interval': outward(ss), 'response_interval': outward(gg),
                      'bias_derivative_interval': outward(dd)})
    assert sum_intervals(sigma)[0] <= 1 <= sum_intervals(sigma)[1]
    assert sum_intervals(gamma)[0] <= 0 <= sum_intervals(gamma)[1]
    projected = sum_intervals(gamma[z] for z in (1, 4, 7))
    assert F(324829733946, 10**13) < projected[0] <= projected[1] < F(324829733948, 10**13)
    kappa = div(sum_intervals(absolute(x) for x in gamma), point(2))
    assert F(2769967137273, 10**13) < kappa[0] <= kappa[1] < F(2769967137277, 10**13)
    determinant = sub(mul(gamma[1], derivative[5]), mul(gamma[5], derivative[1]))
    slope_sum = add(absolute(derivative[1]), absolute(derivative[5]))
    assert determinant[1] < -F(3, 4000) and slope_sum[1] < F(19, 100)
    assert gamma[1][0] > 0 and derivative[1][0] > 0
    assert gamma[5][0] > 0 and derivative[5][1] < 0
    # Independent closed base at depth one, then exits after the first letter.
    one_G, one_B = F(1, 3), F(4, 27)
    for j, H, counts in rows[1:]:
        w = F(sum(counts[z] for z in (1, 4, 7)), 2**H)
        D = H-2*j
        one_G -= w
        one_B -= F(2*j+3*D-D*D, 4)*w
    one_sigma = div((one_G-t0, one_G+t0), q)
    one_gamma = div(sub(mul((one_B-t2, one_B+t2), q), mul((one_G-t0, one_G+t0), c)), mul(q, q))
    proj_sigma = sum_intervals(sigma[z] for z in (1, 4, 7))
    assert max(one_sigma[0], proj_sigma[0]) <= min(one_sigma[1], proj_sigma[1])
    assert max(one_gamma[0], projected[0]) <= min(one_gamma[1], projected[1])
    return {'exit_cutoff': N, 'prefix_total_cutoff': cutoff,
            'second_exit_moment_partial': str(M2), 'second_exit_moment_tail': str(t2),
            'second_exit_moment_upper': 13, 'base_probability_tail': str(b0),
            'base_second_moment_tail': str(b2),
            'q_derivative_interval': outward(q1), 'q_second_derivative_interval': outward(q2),
            'cells': cells, 'mod3_response_interval': outward(projected),
            'mod9_tv_coefficient_interval': outward(kappa), 'determinant_interval': outward(determinant),
            'slope_sum_interval': outward(slope_sum), 'nearby_tilt_lower_constant': '1/256',
            'independent_mod3_closed_base_matches': 2,
            'scope': 'Exact finite sums with explicit written geometric remainder bounds'}, sigma, gamma


def central_fibre(n, base, exits):
    denominator = comb(2*n-1, n-1)
    out = []
    for z in range(Q):
        number = sum(base[z][s]*comb(2*n-s-1, n-DEPTH-1)
                     for s in range(DEPTH, n+DEPTH+1))
        number -= sum(counts[z]*comb(2*n-H-1, n-j-1)
                      for j, H, counts in exits[DEPTH:n-1])
        assert number >= 0
        out.append(number)
    assert sum(out) <= denominator
    return out


def central_checks(base, exits, direct, sigma, gamma):
    checks = 0
    for n, vector in direct.items():
        assert central_fibre(n, base, exits) == vector
        checks += 1
    samples = []
    for n in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        vector = central_fibre(n, base, exits)
        mass = sum(vector)
        p = [F(v, mass) for v in vector]
        distance = div(sum_intervals(absolute(sub(point(v), s)) for v, s in zip(p, sigma)), point(2))
        corrected = sum_intervals(absolute(sub(sub(point(v), s), div(g, point(n))))
                                  for v, s, g in zip(p, sigma, gamma))
        samples.append({'depth': n, 'central_record_probability': str(F(mass, comb(2*n-1, n-1))),
                        'n_times_tv_interval': outward(mul(point(n), distance)),
                        'n_squared_corrected_l1_interval': outward(mul(point(n*n), corrected))})
    return {'independent_central_residue_vectors': checks,
            'independent_central_residue_cells': checks*Q, 'samples': samples,
            'scope': 'Coefficient-record laws; actual-record transfer is the preceding written exponential theorem'}


def prefix_checks():
    peak_checks = total_variations = informative = 0
    rows = []
    for n in (4, 8, 16, 32, 64, 128, 256):
        denominator = comb(2*n-1, n-1)
        bn = F(comb(2*n, n), 4**n)
        for m in sorted({1, 2, n//4, n//2, n-2}):
            peak = F(comb(2*(n-m-1), n-m-1), 4**(n-m-1))/bn
            assert peak*peak <= F(n, n-m-1)
            fair_mass = F(0)
            differences = F(0)
            central_mass = F(0)
            for s in range(m, n+m+1):
                a = F(comb(s-1, m-1), 2**s)
                b = F(comb(s-1, m-1)*comb(2*n-s-1, n-m-1), denominator)
                assert b <= peak*a
                fair_mass += a
                central_mass += b
                differences += abs(a-b)
                peak_checks += 1
            assert central_mass == 1
            tv = (differences+1-fair_mass)/2
            bound = F(m+1, 2*(n-m-1))
            assert tv <= bound
            total_variations += 1
            informative += bound < 1
            rows.append({'n': n, 'prefix_length': m, 'exact_tv': str(tv), 'upper': str(bound)})
    exit_checks = 0
    for n in (4, 8, 16, 32, 64, 128, 256):
        for j in range(1, n//2+1):
            H = (3**j).bit_length()-1
            ratio = F(2**H*comb(2*n-H-1, n-j-1), comb(2*n-1, n-1))
            assert ratio <= 2 and abs(ratio-1) <= F(6*j*j, n)
            exit_checks += 1
    general_checks = 0
    for j in range(1, 33):
        for s in sorted({j, 2*j, 4*j, 8*j}):
            n = 16*s*s
            ratio = F(1)
            for i in range(1, j+1):
                ratio *= F(n-i, n)
            for i in range(s-j):
                ratio *= F(n-i, n)
            for i in range(1, s+1):
                ratio /= F(2*n-i, 2*n)
            D = s-2*j
            score = F(2*j+3*D-D*D, 4)
            assert abs(score) <= s*s
            assert abs(ratio-1-score/n) <= F(8*s**4, n*n)
            general_checks += 1
    n, m = 4608, 64
    chi = 4*(n+1)**3*F(3, 8)**(n//36)
    coarse = 4*(F(m+1, n-m-1)+F(78, n)+36*(4*n+1)*R**(n//2+1)+chi)
    assert coarse < F(1, 8)
    assert R**256 < F(1, 1000)
    assert 4*(F(65, 4543)+F(78, 4608)+F(36*18433, 10**27)+F(1, 2**128)) < F(1, 8)
    return {'pointwise_peak_checks': peak_checks, 'exact_prefix_tv_checks': total_variations,
            'informative_tv_bounds': informative, 'exit_likelihood_checks': exit_checks,
            'general_likelihood_remainder_checks': general_checks, 'rows': rows,
            'explicit_coarse_instance': {'depth': n, 'residue_depth': m, 'tv_bound_interval': outward(point(coarse)),
                                         'comparison': '<1/8', 'population_enumerated': False}}


def word_checks(exits, direct, max_total=16):
    full_exits = Counter()
    central_record = {}
    central_actual = {}
    words = records = actual = 0
    for total in range(1, max_total+1):
        for word in stationarity.compositions(total):
            n, A, B, offset, first_exit = len(word), 0, 0, 0, None
            for j, a in enumerate(word, 1):
                B = 2**a*B+3**(j-1)
                A += a
                if j <= DEPTH:
                    offset = (offset+3**(j-1)*pow(2, -A, Q)) % Q
                if first_exit is None and 2**A < 3**j:
                    first_exit = j
            if first_exit == n:
                full_exits[n, offset] += 1
            modulus = 2**(A+1)
            x = (2**A-B)*pow(3**n, -1, modulus) % modulus
            assert x > 0 and x % 2
            states = [x]
            for a in reversed(word):
                v = 3*states[-1]+1
                assert v % 2**a == 0 and (v//2**a) % 2
                states.append(v//2**a)
            y = states[-1]
            selected = first_exit is None
            is_actual = y < min(states[:-1])
            assert not is_actual or selected
            if n >= DEPTH:
                assert offset == y % Q
            records += selected
            actual += is_actual
            if n >= DEPTH and A == 2*n:
                rec = central_record.setdefault(n, [0]*Q)
                act = central_actual.setdefault(n, [0]*Q)
                if selected:
                    rec[offset] += 1
                if is_actual:
                    act[offset] += 1
            words += 1
    exit_cells = 0
    for j, H, vector in exits:
        if H > max_total:
            break
        for z, count in enumerate(vector):
            assert full_exits[j, z] == count
            exit_cells += 1
    rows = []
    for n, vector in central_record.items():
        if n > DEPTH:
            assert vector == direct[n]
        rows.append({'depth': n, 'coefficient_residue_counts': vector,
                     'actual_residue_counts': central_actual[n]})
    # Positive actual central event via chronological (1,3,2,...,2).
    for n in range(2, 129):
        word = (1, 3)+(2,)*(n-2)
        A = B = 0
        for a in word:
            B = 3*B+2**A
            A += a
        x = (2**A-B)*pow(3**n, -1, 2**(A+1)) % 2**(A+1)
        states = [x]
        for a in word:
            v = 3*states[-1]+1
            assert v % 2**a == 0 and (v//2**a) % 2
            states.append(v//2**a)
        assert A == 2*n and states[-1] < min(states[:-1]) and states[-1] > 1
    return {'valuation_words': words, 'coefficient_record_words': records, 'actual_record_words': actual,
            'independent_exit_residue_cells': exit_cells, 'positive_central_witness_lengths': 127,
            'central_residue_rows': rows, 'scope': 'All positive words of total at most 16, plus the stated witness family'}


def main():
    sys.set_int_max_str_digits(100000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    parents = authenticate()
    build = kernel(args.lean, args.threads)
    print('Kernel arithmetic passed.', flush=True)
    cap, base, exits, direct = gap_counts()
    binary = binary_counts(cap)
    parent = json.loads((ROOT/'results/record-fair-transfer/finite-checks.json').read_text())['exit_certificate']
    for (j, H, vector), old in zip(exits, parent['counts']):
        assert vector == binary[j]
        assert j == old['odd_count'] and H == old['clock'] and sum(vector) == old['count']
    print('Independent residue recurrences and parent exit counts passed.', flush=True)
    response, sigma, gamma = response_intervals(base, exits, parent)
    central = central_checks(base, exits, direct, sigma, gamma)
    prefix = prefix_checks()
    words = word_checks(exits, direct)
    counts = {'modulus': Q, 'max_exit_length': N, 'max_exit_clock': cap,
              'rows': [{'odd_count': j, 'clock': H, 'residue_counts': v} for j, H, v in exits]}
    (OUT/'exit-residues.json').write_text(json.dumps(counts, indent=2)+'\n')
    data = {'response_intervals': response, 'central_counts': central, 'prefix_checks': prefix, 'actual_words': words}
    (OUT/'finite-checks.json').write_text(json.dumps(data, indent=2)+'\n')
    summary = {'new_kernel_roots': build['new_roots'], 'reused_kernel_roots': len(build['reused_roots_audited']),
               'independent_exit_lengths': N, 'independent_exit_residue_cells': N*Q,
               'max_exit_clock': cap, 'central_residue_vectors': central['independent_central_residue_vectors'],
               'exact_prefix_tv_checks': prefix['exact_prefix_tv_checks'],
               'informative_prefix_tv_bounds': prefix['informative_tv_bounds'],
               'exit_likelihood_checks': prefix['exit_likelihood_checks'],
               'general_likelihood_remainders': prefix['general_likelihood_remainder_checks'],
               'valuation_words': words['valuation_words'], 'actual_record_words': words['actual_record_words']}
    files = ['docs/RECORD-RESIDUE-RESPONSE.md', 'lean/RecordResidueResponse.lean', 'verify_record_residue_response.py',
             'lean/RecordFairTransfer.lean', 'lean/CentralBridgeDensity.lean',
             'lean/RecordCorrectionTail.lean', 'lean/SyracuseEnergy.lean', 'lean/RecordTiltSingularity.lean',
             'docs/RECORD-FAIR-TRANSFER.md', 'verify_record_fair_transfer.py', 'verify_record_stationarity.py',
             'results/record-fair-transfer/finite-checks.json',
             'results/record-residue-response/axioms.txt', 'results/record-residue-response/finite-checks.json',
             'results/record-residue-response/exit-residues.json']
    files += [f'results/{name}/verification.json' for name in parents]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': parents,
           'finite_summary': summary,
           'written_claims': ['Central actual residue law approaches stationary projections at O((m+1)/n) for m=o(n)',
                              'Fixed-depth normalized law has the stated signed first-order correction and O(n^-2) remainder',
                              'For every m=o(n^(1/4)), the first-order signed expansion has o(1/n) L1 remainder',
                              'The consistent signed correction has L1 norm at most 8*(m+3/4*sqrt(2m)+13) at depth m',
                              'The fixed-depth 1/n rate is sharp already modulo three',
                              'No gap-bias sequence approaching 1/2 absorbs the correction modulo nine to o(1/n)'],
           'external_mixing_used': False,
           'analytic_dependencies': ['Written negative-binomial counting and prefix-likelihood bounds',
                                     'Previous written first-exit and exponential actual-record transfer',
                                     'Written geometric remainders and termwise differentiation near bias 1/2',
                                     'Written finite-product expansion and normalization'],
           'not_kernel_formalized': ['Probability and counting interpretation of the recurrences',
                                     'Infinite tails, differentiability and asymptotic measure expansions',
                                     'Complete total-variation theorems and nearby-bias obstruction'],
           'not_proved': ['Full-depth central stationary limit without joint mixing',
                         'Uniform lifting inside the retained coarse classes',
                         'Uniform second-order control as residue depth grows',
                         'A finite-variation derivative measure on all ternary integers',
                         'Control of every exceptional deterministic trajectory',
                         'Exclusion of all cycles or divergence'],
           'commands': [f'python3 verify_record_residue_response.py --threads {args.threads}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary,
                      'manifest_entries': len(files), 'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
