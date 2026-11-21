#!/usr/bin/env python3
"""Exact finite support for written descending tilted-record singularity.

The depth-2^20 statement uses a written argument and checked constants;
the population at that depth is not enumerated. No Collatz proof is claimed.
"""
import argparse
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

import verify_record_stationarity as stationarity
import verify_record_scale_mixing as scale

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'results/record-tilt-singularity'
SOURCE = ROOT/'lean/RecordTiltSingularity.lean'
COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
P, Q, RHO = F(5, 8), F(3, 8), F(9999, 10000)
ALPHA = F(5**3*3**5*13**13, 2**63)
BETA = F(2**39, 5**8*3**13)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    result = {}
    for name in ('record-scale-mixing', 'record-height-transport', 'record-stationarity',
                 'record-renewal', 'record-waiting-law', 'record-correction-tail',
                 'horizon-transfer', 'coefficient-stopping', 'syracuse-energy'):
        path = ROOT/'results'/name/'verification.json'
        rec = json.loads(path.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT/file) == digest, (name, file)
        result[name] = {'manifest_entries': len(rec['sha256']), 'record_sha256': sha(path)}
    return result


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and COMMIT in version
    roots = re.findall(r'^theorem (\w+)', SOURCE.read_text(), re.M)
    assert len(roots) == 18
    modules = [('lean/'+name+'.lean', name) for name in
               ('RecordCorrectionTail', 'SyracuseEnergy', 'RecordTiltSingularity')]
    for file, _ in modules:
        for token in ('sorry', 'native_decide', 'axiom ', 'unsafe '):
            assert token not in (ROOT/file).read_text(), (file, token)
    reused = ['SyracuseEnergy.fixed_total_injective', 'RecordCorrectionTail.record_from_coarse_bounds']
    names = ['RecordTiltSingularity.'+name for name in roots]+reused
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-tilt-singularity-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for file, name in modules:
            p = subprocess.run([lean, '-j', str(threads), '-o', str(folder/(name+'.olean')),
                                str(ROOT/file)], cwd=ROOT, env=env, capture_output=True, text=True)
            assert p.returncode == 0 and not p.stderr and not p.stdout.strip(), p.stdout+p.stderr
        audit = folder/'Audit.lean'
        audit.write_text('import RecordTiltSingularity\n'+''.join(
            f'#print axioms {name}\n' for name in names))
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
            'axioms': axioms, 'native_evaluation': False,
            'fresh_modules': [name for _, name in modules],
            'elapsed_seconds': round(time.monotonic()-started, 3)}


def constant_checks():
    den, u3, l2 = 10**12, 1034927767080, 1021897148654
    assert 3*den**32 < u3**32 and l2**32 < 2*den**32
    ratio = F(5*u3, 8*l2-3*den)
    assert ratio < RHO
    assert 3*120**32 < 4*119**32
    assert F(15, 64)*(1-F(119, 120)) == F(1, 512)
    assert 3**5 < 2**8 and 2**24 < 5**5*3**8
    assert ALPHA == F(25, 24)**8/F(40, 39)**13 and ALPHA < F(399, 400)
    assert BETA < F(9, 10)
    assert P*F(40, 39)/(1-Q*F(40, 39)) == F(25, 24)
    # Exact rational majorant for the fractional-moment geometric series.
    first = F(5*u3, 8*l2)
    common = F(3*den, 8*l2)
    geometric_checks = 0
    for cutoff in (1, 2, 8, 32, 128):
        partial = sum((first*common**j for j in range(cutoff)), F(0))
        remainder = first*common**cutoff/(1-common)
        assert partial+remainder == ratio
        geometric_checks += 1
    assert RHO**256 < F(39, 40) and F(39, 40)**64 < F(1, 4)
    assert F(399, 400)**256 < F(8, 15) and F(8, 15)**16 < F(1, 2**14)
    assert 3*F(9, 10)**16 < F(9, 16) and F(9, 16)**8 < F(1, 2**6)
    n = 2**20
    s, b, m = n//2, n//8, n//128
    assert s == 32*(256*64) and b == 32*(256*16) and b == 16*m and m == 8*1024
    assert 4*(n+1)**2 < 2**44 and s > 108
    # Use block inequalities, without expanding powers of order n.
    record_loss = F(20001, 2**64)
    assert record_loss < F(1, 1024)
    actual_mass_lower = F(1, 512)-record_loss
    assert actual_mass_lower > F(1, 1024)
    fine_loss = F(1, 2**438)+F(1, 2**6144)
    assert fine_loss < F(1, 2**400)
    return {'root_denominator': den, 'root_three_upper_numerator': u3,
            'root_two_lower_numerator': l2, 'fractional_moment_upper': str(ratio),
            'geometric_majorant_checks': geometric_checks, 'rho': str(RHO),
            'coefficient_record_mass_lower': '1/512', 'alpha': str(ALPHA), 'beta': str(BETA),
            'explicit_instance': {'word_depth': n, 'margin_depth': s, 'cover_blocks': b,
                                  'coarse_depth': m, 'actual_record_loss_upper': str(record_loss),
                                  'actual_record_mass_lower': str(actual_mass_lower),
                                  'fine_lift_tv_lower': '1-2^-400',
                                  'arithmetic_loss_upper': str(fine_loss),
                                  'scope': 'Written probability/counting argument with exact constant checks; this population is not enumerated'}}


def word_checks(T=16):
    all_numerators = defaultdict(set)
    record_fibres = Counter()
    actual_fibres = Counter()
    mark_fibres = defaultdict(Counter)
    records_by_n = Counter()
    actual_by_n = Counter()
    cap_residues = set()
    cap_words = cap_records = 0
    words = steps = records = actual = complete = margin_checks = margin_witnesses = 0
    for total in range(1, T+1):
        for word in stationarity.compositions(total):
            n = len(word)
            A = B = 0
            pieces = []
            seg = []
            seg_a = seg_b = seg_k = 0
            for a in word:
                B = 3*B+2**A
                A += a
                seg_b = 3*seg_b+2**seg_a
                seg_a += a
                seg_k += 1
                seg.append(a)
                if 3**seg_k < 2**seg_a:
                    pieces.append((seg_k, seg_a, seg_b))
                    seg, seg_a, seg_b, seg_k = [], 0, 0, 0
            assert A == total
            assert B not in all_numerators[n, A]
            all_numerators[n, A].add(B)
            modulus = 2**(A+1)
            x = (2**A-B)*pow(3**n, -1, modulus) % modulus
            y = (3**n*x+B)//2**A
            assert 0 < x < modulus and x % 2 == 1 and 0 < y < 2*3**n and y % 2 == 1
            assert 2**A*y == 3**n*x+B
            z = x
            is_actual = True
            for a in word:
                is_actual = is_actual and y < z
                v = 3*z+1
                assert v % 2**a == 0 and (v//2**a) % 2 == 1
                z = v//2**a
                steps += a
            assert z == y
            reverse_total = 0
            suffixes = []
            for j, a in enumerate(reversed(word), 1):
                reverse_total += a
                suffixes.append((j, reverse_total))
            is_record = all(3**j < 2**t for j, t in suffixes)
            assert not is_actual or is_record
            if is_record:
                assert 3*B <= n*2**A
                record_fibres[n, A, y] += 1
                records_by_n[n] += 1
                records += 1
                for s in range(n+1):
                    sufficient = y > 2*n*3**s and all(2*3**j <= 2**t for j, t in suffixes if j > s)
                    assert not sufficient or is_actual
                    margin_checks += 1
                    margin_witnesses += sufficient
            if is_actual:
                actual_fibres[n, A, y] += 1
                actual_by_n[n] += 1
                actual += 1
            if n == 8 and A <= 13:
                cap_words += 1
                cap_residues.add(y % 3**8)
                cap_records += is_actual
            if seg_k == 0:
                r = len(pieces)
                assert r > 0 and n >= r and A >= 2*r
                q = 3**r
                z0, z1 = 0, 1
                for k, a, c in pieces:
                    inv = pow(2**a, -1, q)
                    z0, z1 = (3**k*z0+c)*inv % q, (3**k*z1+c)*inv % q
                assert z0 == z1 == B*pow(2**A, -1, q) % q
                if r <= 4:
                    mark_fibres[r, A, n][z0] += 1
                complete += 1
            words += 1
    assert words == 2**T-1 and cap_words == comb(13, 8)
    assert F(len(cap_residues), 3**8) <= BETA
    weighted = defaultdict(Counter)
    for (n, A, y), count in record_fibres.items():
        assert 3*3**n*count <= 3*3**n+n*2**A
        weighted[n][y] += count*P**n*Q**(A-n)
    atom_rows = []
    for n, atoms in weighted.items():
        h = (3**n).bit_length()
        bound = (P/Q)**n*(Q**h/(1-Q)+F(n, 3*3**n)*(2*Q)**h/(1-2*Q))
        coefficient = F(8, 5)+F(8*n, 3)
        assert bound*bound <= coefficient*coefficient*F(75, 512)**n
        assert max(atoms.values()) <= bound
        atom_rows.append({'word_depth': n, 'distinct_record_endpoints': len(atoms),
                          'truncated_record_mass': str(sum(atoms.values())),
                          'largest_truncated_atom': str(max(atoms.values())),
                          'full_series_atom_bound': str(bound)})
    # Independent shape recurrence and convolution of block mark counts.
    shapes = scale.shape_recurrence(T)
    blocks = Counter()
    for k, h, even, odd in shapes:
        for a in range(h, T+1):
            blocks[a, k] = even+odd
    dp = Counter({(0, 0): 1})
    convolution_checks = 0
    for r in range(1, 5):
        nxt = Counter()
        for (A, K), count in dp.items():
            for (a, k), number in blocks.items():
                if A+a <= T:
                    nxt[A+a, K+k] += count*number
        expected = Counter({(A, K): sum(c.values()) for (rr, A, K), c in mark_fibres.items() if rr == r})
        assert nxt == expected
        convolution_checks += len(expected)
        dp = nxt
    info = {'max_total_clock': T, 'valuation_words': words, 'fixed_length_total_injection_cells': len(all_numerators),
            'coefficient_record_words': records, 'actual_record_words': actual,
            'actual_odd_trajectory_shortcut_steps': steps,
            'record_fibres_checked': len(record_fibres), 'pointwise_atom_depths': len(atom_rows),
            'record_margin_checks': margin_checks, 'sufficient_margin_witnesses': margin_witnesses,
            'complete_first_record_block_sequences': complete,
            'independent_mark_convolution_cells': convolution_checks,
            'small_cover': {'word_depth': 8, 'total_cap': 13, 'words': cap_words,
                            'distinct_ternary_residues': len(cap_residues), 'actual_record_words': cap_records,
                            'haar_mass': str(F(len(cap_residues), 3**8))},
            'atom_rows': atom_rows,
            'scope': 'All positive compositions through total clock 16; no infinite trajectory classified'}
    return info, mark_fibres


def binomial_cover_checks(max_b=64):
    rows = []
    for b in range(1, max_b+1):
        n, cap = 8*b, 13*b
        number = comb(cap, n)
        min_word_weight = P**n*Q**(cap-n)
        assert number*min_word_weight <= 1
        assert F(number, 3**n) <= BETA**b
        numerator = sum(comb(cap, k)*5**k*3**(cap-k) for k in range(n))
        tail = F(numerator, 8**cap)
        assert tail <= ALPHA**b
        # Independent coefficient sum for the complementary negative-binomial event.
        mass = sum((F(comb(t-1, n-1)*5**n*3**(t-n), 8**t) for t in range(n, cap+1)), F(0))
        assert mass+tail == 1
        rows.append({'cover_blocks': b, 'word_depth': n, 'total_cap': cap,
                     'valuation_word_count': number, 'total_tail_probability': str(tail),
                     'markov_tail_bound': str(ALPHA**b), 'haar_count_bound': str(F(number, 3**n)),
                     'entropy_cover_bound': str(BETA**b)})
    return {'binomial_negative_binomial_matches': len(rows), 'max_word_depth': 8*max_b,
            'exact_count_and_cover_checks': len(rows), 'rows': rows}


def fine_tv(counts, depth, coarse_depth=1):
    N = sum(counts.values())
    q, L = 3**coarse_depth, 3**(depth-coarse_depth)
    coarse, occupied = Counter(), Counter()
    for z, count in counts.items():
        coarse[z % q] += count
        occupied[z % q] += 1
    numerator = sum(abs(L*count-coarse[z % q]) for z, count in counts.items())
    numerator += sum((L-occupied[a])*count for a, count in coarse.items())
    return F(numerator, 2*L*N)


def bridge_checks(fibres):
    rows = []
    mixtures = {}
    normalizations = Counter()
    conditional_average = Counter()
    fair_rare_mass = Counter()
    cells = rare_cells = 0
    for (r, A, K), counts in sorted(fibres.items()):
        if r < 2:
            continue
        N = sum(counts.values())
        fair, biased = F(1, 2**A), P**K*Q**(A-K)
        for count in counts.values():
            assert count*fair/(N*fair) == count*biased/(N*biased) == F(count, N)
            cells += 1
        distance = fine_tv(counts, r)
        weight = N*biased
        normalizations[r] += weight
        conditional_average[r] += weight*distance
        law = mixtures.setdefault(r, Counter())
        for z, count in counts.items():
            law[z] += count*biased
        rare = 5*K >= 3*A
        if rare:
            ratio = biased/fair
            assert ratio**5 >= F(1125, 1024)**A
            assert A >= 2*r
            fair_rare_mass[r] += N*fair
            rare_cells += 1
        rows.append({'records': r, 'clock': A, 'odd_count': K, 'word_tuples': N,
                     'conditional_fine_lift_tv': str(distance), 'biased_cell_mass': str(weight),
                     'fair_cell_mass': str(N*fair), 'high_odd_frequency_region': rare})
    mixture_rows = []
    for r, law in mixtures.items():
        mass = normalizations[r]
        assert 0 < mass < 1 and sum(law.values()) == mass
        coarse = Counter()
        for z, p in law.items():
            coarse[z % 3] += p
        distance = sum(abs(law[z]/mass-coarse[z % 3]/(mass*3**(r-1))) for z in range(3**r))/2
        average = conditional_average[r]/mass
        assert distance <= average
        assert fair_rare_mass[r]**5*1125**(2*r) <= 1024**(2*r)
        mixture_rows.append({'records': r, 'completed_clock_mass': str(mass),
                             'truncated_biased_mixture_fine_tv': str(distance),
                             'average_conditional_fine_tv': str(average),
                             'fair_truncated_high_frequency_mass': str(fair_rare_mass[r])})
    return {'conditional_mark_fibres': len(rows), 'conditional_residue_cells': cells,
            'high_frequency_mark_fibres': rare_cells, 'convexity_checks': len(mixture_rows),
            'rows': rows, 'mixtures': mixture_rows,
            'scope': 'Exact fibres and mixtures restricted to completed total clock at most 16; not an infinite-limit estimate'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=16)
    parser.add_argument('--lean', default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = authenticate()
    build = kernel(args.lean, args.threads)
    constants = constant_checks()
    print('Kernel roots, reused injection/margin roots and explicit-depth arithmetic passed.', flush=True)
    words, fibres = word_checks()
    covers = binomial_cover_checks()
    bridges = bridge_checks(fibres)
    finite = {'constants': constants, 'word_and_actual_checks': words,
              'binomial_cover_checks': covers, 'retained_mark_bridges': bridges}
    (OUT/'finite-checks.json').write_text(json.dumps(finite, indent=2)+'\n')
    summary = {'new_kernel_roots': build['new_roots'], 'reused_kernel_roots_audited': len(build['reused_roots_audited']),
               'valuation_words': words['valuation_words'], 'coefficient_record_words': words['coefficient_record_words'],
               'actual_record_words': words['actual_record_words'],
               'record_margin_checks': words['record_margin_checks'],
               'independent_mark_convolution_cells': words['independent_mark_convolution_cells'],
               'binomial_cover_checks': covers['exact_count_and_cover_checks'],
               'conditional_mark_fibres': bridges['conditional_mark_fibres'],
               'conditional_residue_cells': bridges['conditional_residue_cells'],
               'explicit_word_depth': constants['explicit_instance']['word_depth'],
               'explicit_coarse_depth': constants['explicit_instance']['coarse_depth'],
               'explicit_depth_scope': 'Constants checked; population not enumerated'}
    files = ['docs/RECORD-TILT-SINGULARITY.md', 'lean/RecordTiltSingularity.lean', 'verify_record_tilt_singularity.py',
             'lean/RecordCorrectionTail.lean', 'lean/SyracuseEnergy.lean',
             'verify_record_stationarity.py', 'verify_record_scale_mixing.py',
             'docs/RECORD-CORRECTION-TAIL.md', 'docs/RECORD-STATIONARITY.md', 'docs/RECORD-SCALE-MIXING.md',
             'docs/PROFINITE-ERGODICITY.md',
             'results/record-tilt-singularity/axioms.txt', 'results/record-tilt-singularity/finite-checks.json']
    files += [f'results/{name}/verification.json' for name in inputs]
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': build, 'authenticated_inputs': inputs,
           'finite_summary': summary,
           'written_claims': ['Strictly descending biased record process with stationary singular ternary law',
                              'Pointwise atom bound and exponential coefficient/actual-record transfer at bias 5/8',
                              'Explicit actual canonical biased law has fine-lift TV greater than 1-2^-400 at the stated depths',
                              'Exact fixed-clock/count bridge laws are invariant under the bias change',
                              'Nearly maximal fine-lift failure occurs in exponentially rare fair-model retained histories'],
           'analytic_dependencies': ['Previous written maximum-split stationarity', 'Written finite-stopping and geometric-tail arguments',
                                     'Kernel numerator injection and record-margin arithmetic', 'Written counting, conditioning and strong-law assembly'],
           'external_mixing_used': False,
           'not_kernel_formalized': ['Infinite stopping and stationarity', 'Counting bounds as probability inequalities',
                                     'Singularity and actual-law approximation', 'The complete explicit-depth TV theorem',
                                     'Rare-mark probability limits'],
           'not_proved': ['Typical fair-mark fine-scale restart', 'A law for every deterministic orbit',
                         'Nonconvergence of any constructed source', 'Exclusion of all cycles or divergence'],
           'finite_evidence_limits': ['No enumeration of the depth-2^20 population',
                                      'Truncated word and bridge populations are reported with their finite scope',
                                      'The singular biased law is not uniform interval sampling and is not a counterexample to Collatz'],
           'commands': [f'python3 verify_record_tilt_singularity.py --threads {args.threads}'],
           'sha256': {file: sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary,
                      'manifest_entries': len(files), 'conjecture_status': 'unresolved'}, indent=2))


if __name__ == '__main__':
    main()
