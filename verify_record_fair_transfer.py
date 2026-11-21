#!/usr/bin/env python3
"""Exact support for written fair-record transfer and central mass asymptotics.

Infinite probability limits remain written. No Collatz proof is claimed.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import comb, isqrt
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import verify_record_stationarity as stationarity

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'results/record-fair-transfer'
SOURCE = ROOT/'lean/RecordFairTransfer.lean'
COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
R = F(35, 36)
GEOM = (36, 1260, 89460, 9526860, 1352724660)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    records = {}
    for name in ('record-tilt-singularity', 'record-stationarity',
                 'record-correction-tail', 'central-bridge-density', 'syracuse-energy'):
        path = ROOT/'results'/name/'verification.json'
        rec = json.loads(path.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT/file) == digest, (name, file)
        records[name] = {'manifest_entries': len(rec['sha256']), 'record_sha256': sha(path)}
    return records


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and COMMIT in version
    roots = re.findall(r'^theorem (\w+)', SOURCE.read_text(), re.M)
    assert len(roots) == 19
    modules = ['RecordCorrectionTail', 'SyracuseEnergy', 'RecordTiltSingularity', 'RecordFairTransfer']
    for name in modules:
        source = (ROOT/'lean'/f'{name}.lean').read_text()
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in source, (name, token)
    reused = ['SyracuseEnergy.fixed_total_injective', 'RecordTiltSingularity.rank_record_fibre',
              'RecordCorrectionTail.record_from_coarse_bounds']
    names = ['RecordFairTransfer.'+name for name in roots]+reused
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-fair-transfer-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o', str(folder/(name+'.olean')),
                                str(ROOT/'lean'/f'{name}.lean')],
                               cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not (p.stdout+p.stderr).strip(), p.stdout+p.stderr
        audit = folder/'Audit.lean'
        audit.write_text('import RecordFairTransfer\n'+''.join(f'#print axioms {name}\n' for name in names))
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
            'elapsed_seconds': round(time.monotonic()-started, 3)}


def gap_exit_counts(N):
    cap = (3**N).bit_length()-1
    dp = [0]*(cap+1)
    dp[0] = 1
    power = 1
    rows = []
    for j in range(1, N+1):
        power *= 3
        H = power.bit_length()-1
        assert 2**H < power < 2**(H+1)
        nxt, total, exit_count = [0]*(cap+1), 0, 0
        for t in range(1, cap+1):
            total += dp[t-1]
            if t <= H:
                assert total == 0 or t == H
                exit_count += total
            else:
                nxt[t] = total
        dp = nxt
        d = 2*j-H
        assert 2*j < 5*d and d <= j
        h = F(2*j-3*d-d*d, 4)
        assert h <= 0 and abs(h) <= j*j
        rows.append((j, H, exit_count))
    return rows


def binary_exit_counts(N, cap):
    powers = [3**j for j in range(N+2)]
    dp = [0]*(N+1)
    dp[0] = 1
    exits = Counter()
    two = 1
    for t in range(1, cap+1):
        two *= 2
        nxt = [0]*(N+1)
        for j, count in enumerate(dp):
            if not count:
                continue
            nxt[j] += count
            if powers[j+1] < two:
                assert j+1 <= N
                nxt[j+1] += count
            else:
                assert t == powers[j+1].bit_length()-1
                exits[j+1] += count
        dp = nxt
    return exits


def tail_moment(N, k):
    return R**(N+1)*sum(F(comb(k, ell)*(N+1)**(k-ell)*GEOM[ell]) for ell in range(k+1))


def exit_certificate(N=2048):
    rows = gap_exit_counts(N)
    binary = binary_exit_counts(N, rows[-1][1])
    assert all(binary[j] == count for j, H, count in rows)
    assert set(binary) <= set(range(1, N+1))
    q, c, fourth = F(1), F(0), F(0)
    for j, H, count in rows:
        weight = F(count, 2**H)
        assert weight <= R**j
        d = 2*j-H
        q -= weight
        c += F(d*d+3*d-2*j, 4)*weight
        fourth += j**4*weight
    q_tail, c_tail, fourth_tail = (tail_moment(N, k) for k in (0, 2, 4))
    q_lo, q_hi = F(2863153965300013, 10**16), F(2863153965300015, 10**16)
    c_lo, c_hi = F(6789045671350545, 10**16), F(6789045671350547, 10**16)
    assert F(1, 4) < q_lo < q-q_tail <= q < q_hi
    assert F(1, 4) < c_lo < c <= c+c_tail < c_hi
    assert fourth+fourth_tail < 15080
    assert GEOM[0] == 1+R*GEOM[0]
    for k in range(1, 5):
        assert GEOM[k] == R*sum(comb(k, ell)*GEOM[ell] for ell in range(k+1))
    info = {'max_exit_odd_count': N, 'max_exit_clock': rows[-1][1],
            'independent_gap_binary_matches': len(rows),
            'positive_exit_counts': sum(count > 0 for _, _, count in rows),
            'q_partial': str(q), 'q_remainder_upper': str(q_tail),
            'q_interval': [str(q_lo), str(q_hi)],
            'coefficient_partial': str(c), 'coefficient_remainder_upper': str(c_tail),
            'coefficient_interval': [str(c_lo), str(c_hi)],
            'fourth_moment_partial': str(fourth), 'fourth_moment_remainder_upper': str(fourth_tail),
            'fourth_moment_upper': 15080, 'geometric_moments': GEOM,
            'counts': [{'odd_count': j, 'clock': H, 'count': count} for j, H, count in rows],
            'scope': 'Finite counts checked by two recurrences; infinite remainders use the written envelope and geometric sums'}
    return info, rows, (q-q_tail, q), (c, c+c_tail)


def central_probability(n, exits):
    total = comb(2*n-1, n-1)
    failed = sum(count*comb(2*n-H-1, n-j-1) for j, H, count in exits[:n-1])
    return F(total-failed, total)


def central_counts(exits, q_interval, c_interval, max_n=256):
    # Direct surviving-composition count at total 2n, independent of exit decomposition.
    cap = 2*max_n
    dp = [0]*(cap+1)
    dp[0] = 1
    power = 1
    checks = []
    for n in range(1, max_n+1):
        power *= 3
        H = power.bit_length()-1
        nxt, total = [0]*(cap+1), 0
        for t in range(1, cap+1):
            total += dp[t-1]
            if t > H:
                nxt[t] = total
        dp = nxt
        mass = F(dp[2*n], comb(2*n-1, n-1))
        assert mass == central_probability(n, exits)
        checks.append({'depth': n, 'surviving_words': dp[2*n], 'central_record_probability': str(mass)})
    sample = []
    for n in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        mass = central_probability(n, exits)
        assert mass > q_interval[1]
        sample.append({'depth': n, 'central_record_probability': str(mass),
                       'scaled_difference_interval': [str(n*(mass-q_interval[1])), str(n*(mass-q_interval[0]))],
                       'second_scaled_remainder_interval':
                           [str(n*n*(mass-q_interval[1]-c_interval[1]/n)),
                            str(n*n*(mass-q_interval[0]-c_interval[0]/n))]})
    return {'independent_central_count_matches': len(checks), 'rows': checks, 'asymptotic_samples': sample,
            'scope': 'Exact coefficient-record probabilities; samples do not prove the asymptotic expansion'}


def likelihood_checks():
    rows = []
    binomial_matches = 0
    for j in range(1, 65):
        for s in sorted({j, (3**j).bit_length()-1, 2*j}):
            d = s-2*j
            h = F(2*j+3*d-d*d, 4)
            linear = F(s*(s+1), 4)-F(j*(j+1)+(s-j)*(s-j-1), 2)
            assert linear == h and abs(h) <= j*j
            for factor in (16, 32, 64):
                n = factor*j*j
                ratio = F(1)
                for i in range(1, j+1):
                    ratio *= F(n-i, n)
                for i in range(s-j):
                    ratio *= F(n-i, n)
                for i in range(1, s+1):
                    ratio /= F(2*n-i, 2*n)
                error = abs(ratio-1-h/n)
                assert error <= F(8*j**4, n*n)
                if n <= 2048:
                    assert ratio == F(2**s*comb(2*n-s-1, n-j-1), comb(2*n-1, n-1))
                    binomial_matches += 1
                rows.append({'n': n, 'prefix_length': j, 'prefix_total': s,
                             'scaled_second_order_error': str(n*n*error), 'upper': 8*j**4})
    # Finite rational increment laws with mean zero and variance two.
    martingale_checks = 0
    for a in range(1, 17):
        inc = ((F(-a), F(2, a*a+2)), (F(2, a), F(a*a, a*a+2)))
        assert sum(w for d, w in inc) == 1
        assert sum(d*w for d, w in inc) == 0
        assert sum(d*d*w for d, w in inc) == 2
        for j in (1, 4, 16):
            for D in (-8, -1, 0, 5):
                score = F(2*j+3*D-D*D, 4)
                mean = sum(w*F(2*(j+1)+3*(D+d)-(D+d)**2, 4) for d, w in inc)
                assert mean == score
                martingale_checks += 1
    return {'likelihood_remainder_checks': len(rows), 'independent_binomial_matches': binomial_matches,
            'finite_martingale_checks': martingale_checks, 'rows': rows}


def actual_word_checks(exits, max_total=16):
    counts = defaultdict(Counter)
    atoms = defaultdict(Counter)
    actual_counts = Counter()
    first_exits = Counter()
    words = records = actual = margin_checks = witnesses = 0
    fair_record = Counter()
    for t in range(1, max_total+1):
        for word in stationarity.compositions(t):
            n = len(word)
            B = A = 0
            prefixes = []
            first_failure = None
            for j, a in enumerate(word, 1):
                B = 2**a*B+3**(j-1)
                A += a
                prefixes.append((j, A))
                if first_failure is None and 2**A < 3**j:
                    first_failure = j
                    assert a == 1 and A == (3**j).bit_length()-1
            if first_failure == n:
                first_exits[n] += 1
            modulus = 2**(A+1)
            x = (2**A-B)*pow(3**n, -1, modulus) % modulus
            assert 0 < x < modulus and x % 2
            states = [x]
            for a in reversed(word):
                v = 3*states[-1]+1
                assert v % 2**a == 0 and (v//2**a) % 2
                states.append(v//2**a)
            y = states[-1]
            assert 0 < y < 2*3**n and y % 2 and 2**A*y == 3**n*x+B
            selected = first_failure is None
            is_actual = y < min(states[:-1])
            assert not is_actual or selected
            if selected:
                assert 3*B <= n*2**A
                counts[n, t][y] += 1
                fair_record[n] += F(1, 2**t)
                if t <= 4*n:
                    atoms[n][y] += F(1, 2**t)
                records += 1
                for s in range(n+1):
                    sufficient = y > 2*n*3**s and all(2*3**j <= 2**a for j, a in prefixes if j > s)
                    assert not sufficient or is_actual
                    margin_checks += 1
                    witnesses += sufficient
            if is_actual:
                actual_counts[n, t] += 1
                actual += 1
            if all(a == 3 for a in word):
                assert is_actual
            words += 1
    atom_cells = 0
    for (n, t), fibres in counts.items():
        for number in fibres.values():
            assert F(number, 2**t) <= F(1, 2**t)+F(n, 3*3**n)
            atom_cells += 1
    for n, fibres in atoms.items():
        assert max(fibres.values()) <= (2+F(4*n*n, 3))/3**n
    central_rows = []
    for n in range(1, max_total//2+1):
        total = comb(2*n-1, n-1)
        selected = sum(counts[n, 2*n].values())
        assert F(selected, total) == central_probability(n, exits)
        central_rows.append({'depth': n, 'central_words': total, 'coefficient_record_words': selected,
                             'actual_record_words': actual_counts[n, 2*n],
                             'conditional_event_difference': str(F(selected-actual_counts[n, 2*n], total))})
    fair_rows = []
    for n in range(1, max_total+1):
        qn = 1-sum(F(b, 2**H) for j, H, b in exits[:n])
        tail = 1-sum(F(comb(t-1, n-1), 2**t) for t in range(n, max_total+1))
        assert 0 <= qn-fair_record[n] <= tail
        fair_rows.append({'depth': n, 'full_coefficient_record_mass': str(qn),
                          'truncated_record_mass': str(fair_record[n]), 'omitted_clock_mass': str(tail)})
    for j, H, b in exits:
        if H > max_total:
            break
        assert first_exits[j] == b
    return {'max_total': max_total, 'valuation_words': words, 'coefficient_record_words': records,
            'actual_record_words': actual, 'fixed_total_atom_cells': atom_cells,
            'truncated_atom_depths': len(atoms), 'margin_checks': margin_checks,
            'sufficient_margin_witnesses': witnesses, 'central_actual_rows': central_rows,
            'fair_truncation_rows': fair_rows,
            'scope': 'All positive words with total at most 16; canonical trajectories are replayed exactly'}


def budget_checks():
    assert F(4, 3)/2/(1-F(4, 3)/2) == 2
    assert 2/F(4, 3)**4 == F(81, 128)
    assert R**35 < F(3, 8) and F(81, 128)**36 < F(3, 8)
    assert F(3**35, 4**36) < F(3, 8)
    polynomial_cases = 0
    for n in range(36, 4097):
        assert (n+1)*(2+F(4*n*n, 3))+73 <= 2*(n+1)**3
        assert (n+1)*(1+F(n, 3))+72 <= (n+1)**2
        assert 8*(n+1)**3+144 <= 12*(n+1)**3
        polynomial_cases += 1
    n = 4608
    bound = 12*(n+1)**3*F(3, 8)**(n//36)
    assert bound < F(1, 2**128)
    # A finite nonvacuous instance of the written central asymptotic bound.
    n2, M = 2**26, 2048
    assert 16*M*M == n2
    remainder = F(8*15080, n2*n2)+(4*n2+1)*tail_moment(M, 0)+tail_moment(M, 2)/n2
    assert remainder < F(1, 2**35)
    return {'polynomial_parameter_cases': polynomial_cases,
            'explicit_fair_transfer_depth': n, 'explicit_fair_tv_upper': str(bound),
            'explicit_comparison': '<2^-128',
            'central_asymptotic_instance': {'n': n2, 'exit_cutoff': M, 'remainder_upper': str(remainder),
                                            'comparison': '<2^-35', 'event': 'Coefficient record'},
            'scope': 'Constants for written probability bounds; neither large canonical population is enumerated'}


def main():
    # Exact interval endpoints combine two large rational denominators.
    sys.set_int_max_str_digits(50000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    parents = authenticate()
    build = kernel(args.lean, args.threads)
    print('Kernel arithmetic and reused roots passed.', flush=True)
    certificate, exits, q_interval, c_interval = exit_certificate()
    print('Independent gap/binary exit counts and geometric enclosures passed.', flush=True)
    central = central_counts(exits, q_interval, c_interval)
    likelihood = likelihood_checks()
    words = actual_word_checks(exits)
    budgets = budget_checks()
    data = {'exit_certificate': certificate, 'central_counts': central, 'likelihood_checks': likelihood,
            'actual_words': words, 'budgets': budgets}
    (OUT/'finite-checks.json').write_text(json.dumps(data, indent=2)+'\n')
    summary = {'new_kernel_roots': build['new_roots'], 'reused_kernel_roots': len(build['reused_roots_audited']),
               'independent_exit_matches': certificate['independent_gap_binary_matches'],
               'max_exit_clock': certificate['max_exit_clock'],
               'central_count_matches': central['independent_central_count_matches'],
               'likelihood_remainder_checks': likelihood['likelihood_remainder_checks'],
               'binomial_likelihood_matches': likelihood['independent_binomial_matches'],
               'finite_martingale_checks': likelihood['finite_martingale_checks'],
               'valuation_words': words['valuation_words'], 'actual_record_words': words['actual_record_words'],
               'fixed_total_atom_cells': words['fixed_total_atom_cells'], 'margin_checks': words['margin_checks'],
               'explicit_transfer_depth': budgets['explicit_fair_transfer_depth']}
    files = ['docs/RECORD-FAIR-TRANSFER.md', 'lean/RecordFairTransfer.lean', 'verify_record_fair_transfer.py',
             'lean/RecordCorrectionTail.lean', 'lean/SyracuseEnergy.lean', 'lean/RecordTiltSingularity.lean',
             'verify_record_stationarity.py', 'docs/RECORD-CORRECTION-TAIL.md', 'docs/RECORD-STATIONARITY.md',
             'docs/RECORD-TILT-SINGULARITY.md', 'docs/CENTRAL-BRIDGE-DENSITY.md',
             'results/record-fair-transfer/axioms.txt', 'results/record-fair-transfer/finite-checks.json']
    files += [f'results/{name}/verification.json' for name in parents]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': parents,
           'finite_summary': summary,
           'written_claims': ['Exponential coefficient/actual record comparison for fair and central canonical populations',
                              'Exponential full-depth fair actual approximation to the stationary record projection',
                              'Central actual record probability is q_infinity+c/n+O(n^-2), with the stated positive c'],
           'external_mixing_used': False,
           'analytic_dependencies': ['Written rational multiplier envelope and record margin',
                                     'Kernel numerator injection and rank arithmetic',
                                     'Written geometric sums, finite-product logarithmic expansion and conditioning',
                                     'Written maximum-split identification of the stationary law'],
           'not_kernel_formalized': ['Probability/counting interpretation of finite words',
                                     'Infinite remainder bounds and asymptotic expansion',
                                     'Total-variation and actual probability theorems'],
           'not_proved': ['Fine-scale uniformity from a coarse address without mixing inputs',
                         'A full-depth central stationary limit without premise (J)',
                         'Occurrence of the next record on every deterministic orbit',
                         'Exclusion of all cycles or divergence'],
           'commands': [f'python3 verify_record_fair_transfer.py --threads {args.threads}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary,
                      'manifest_entries': len(files), 'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
