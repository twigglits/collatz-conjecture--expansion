#!/usr/bin/env python3
"""Finite evidence for record-correction tails; analytic limits remain written."""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import comb, factorial, isqrt
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results/record-correction-tail'
SOURCE = ROOT / 'lean/RecordCorrectionTail.lean'
COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    rows = {}
    for name in ('central-bridge-density', 'record-minimum-transfer', 'syracuse-energy'):
        p = ROOT / 'results' / name / 'verification.json'
        rec = json.loads(p.read_text())
        assert rec['status'] == 'passed'
        for file, digest in rec['sha256'].items():
            assert sha(ROOT / file) == digest, (name, file)
        rows[name] = {'manifest_entries': len(rec['sha256']), 'record_sha256': sha(p)}
    return rows


def kernel(lean, threads):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    assert 'version 4.33.1,' in version and COMMIT in version
    source = SOURCE.read_text()
    for token in ('sorry', 'admit', 'native_decide', 'axiom ', 'unsafe '):
        assert token not in source
    roots = re.findall(r'^theorem (\w+)', source, re.M)
    assert len(roots) == 15
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-correction-tail-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        p = subprocess.run([lean, '-j', str(threads), '-o', str(folder / 'RecordCorrectionTail.olean'),
                            str(SOURCE)], capture_output=True, text=True, env=env, cwd=ROOT)
        assert p.returncode == 0 and not (p.stdout+p.stderr).strip(), p.stdout+p.stderr
        audit = folder / 'Audit.lean'
        audit.write_text('import RecordCorrectionTail\n'+''.join(
            f'#print axioms RecordCorrectionTail.{name}\n' for name in roots))
        p = subprocess.run([lean, str(audit)], capture_output=True, text=True, cwd=folder, env=env)
        assert p.returncode == 0 and not p.stderr, p.stdout+p.stderr
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        p.stdout, re.M)
    axioms = {name.split('.')[-1]: sorted(a.strip() for a in raw.replace('\n',' ').split(',')
                                        if a.strip()) for name,raw in found}
    assert set(axioms) == set(roots)
    assert all(set(a) <= {'propext','Quot.sound','Classical.choice'} for a in axioms.values())
    (OUT / 'axioms.txt').write_text(p.stdout)
    return {'version': version, 'roots': len(roots), 'axioms': axioms, 'native_evaluation': False,
            'elapsed_seconds': round(time.monotonic()-started, 3)}


def root_upper(x, scale=1 << 80):
    a = isqrt(x.numerator*scale*scale//x.denominator)
    return F(a if a*a*x.denominator == x.numerator*scale*scale else a+1, scale)


def dyadic_upper(x, scale=1 << 48):
    return F((x.numerator*scale+x.denominator-1)//x.denominator,scale)


def one_step_checks():
    states = sorted({F(j, 64) for j in range(65)} | {F(1, 2**j) for j in range(1, 33)})
    rows = []
    B = 32
    for v in states:
        upper = F(0)
        for a in range(1, B+1):
            z = F(3, 2**a)*v*v
            if z > 1:
                factor = F(1)
            else:
                u = root_upper(z)
                assert u*u >= z
                factor = (1+z/71)*(1+u)
            upper += factor / 2**a
        # Exact upper bound for the omitted infinite gap tail, using
        # sqrt(3/2^a) <= (7/4)(5/7)^a and a geometric sum.
        upper += F(1,2**B) + F(73,71)*v*F(35,36)*F(5,14)**B
        assert upper <= 1+v, (v, upper)
        rows.append({'sqrt_state': str(v), 'rational_upper_bound': str(upper),
                     'supersolution': str(1+v)})
    return {'states': len(states), 'explicit_gaps_per_state': B,
            'infinite_gap_tail_bounded_geometrically': True, 'rows': rows}


def compositions(total, n):
    if n == 1:
        yield (total,)
    else:
        for a in range(1, total-n+2):
            for tail in compositions(total-a, n-1):
                yield (a,)+tail


def word_data(word):
    n, t = len(word), sum(word)
    B = s = 0
    prefixes = []
    selected = True
    for j,a in enumerate(word, 1):
        B = 2**a*B+3**(j-1)
        s += a
        selected = selected and 3**j <= 2**s
        prefixes.append((j,s,B))
    G = total = 0
    for a in reversed(word):
        G = 3*G+2**total
        total += a
    assert G == B
    modulus = 2**(t+1)
    x = ((2**t-B)*pow(3**n,-1,modulus)) % modulus
    assert 0 < x < modulus and x % 2
    states = [x]
    for a in reversed(word):
        z = 3*states[-1]+1
        assert z % 2**a == 0 and (z//2**a) % 2
        states.append(z//2**a)
    y = states[-1]
    assert y < 2*3**n and y % 2
    assert 2**t*y == 3**n*x+B
    for j,s,b in prefixes:
        assert 2**s*y == 3**j*states[n-j]+b
    actual = y < min(states[:-1])
    assert not actual or selected
    if selected:
        assert 3*B <= n*2**t
    return selected, actual, B, y, prefixes


def exact_words(max_total):
    cross = {}
    rows = []
    words = selected_count = actual_count = margins = suffixes = rank_checks = target_checks = 0
    mismatches = []
    exponential_by_length = defaultdict(F)
    for t in range(1, max_total+1):
        for n in range(1,t+1):
            values = defaultdict(list)
            powers = [0]*5
            actual_here = selected_here = 0
            for word in compositions(t,n):
                selected, actual, B, y, prefixes = word_data(word)
                words += 1
                suffixes += n
                actual_count += actual
                actual_here += actual
                if not selected:
                    continue
                selected_count += 1
                selected_here += 1
                values[y % (3**n)].append(B)
                for k in range(5):
                    powers[k] += B**k
                # C/24 < 1 in this finite range, so the geometric series
                # is a rigorous rational UPPER bound for exp(C/24).
                z = F(B,24*2**t)
                assert z < 1
                exponential_by_length[n] += dyadic_upper(1/(1-z))/2**t
                for m in sorted({0,1,n//2,n}):
                    if m > n:
                        continue
                    late_ok = all(2*3**j <= 2**s for j,s,b in prefixes if j > m)
                    if y > 2*n*3**m and late_ok:
                        assert actual
                        margins += 1
                if not actual and len(mismatches) < 8:
                    mismatches.append({'word': word, 'endpoint': y})
            cross[n,t] = powers
            if not selected_here:
                continue
            q, den = 3**n, 2**t
            counts = [len(v) for v in values.values()]
            assert sum(counts) == selected_here
            for nums in values.values():
                nums.sort()
                assert len(nums) == len(set(nums))
                assert all(i*q <= b for i,b in enumerate(nums))
                rank_checks += 1
            for p in (2,3,4,6):
                left = q**(p-1)*sum(c**p for c in counts)
                right = p*sum((q+b)**(p-1) for nums in values.values() for b in nums)
                assert left <= right
                assert F(left,den**p) <= 2*factorial(p)*25**(p-1)
            exp_upper = F(1)
            for c in counts:
                z = F(q*c,50*den)
                assert z < 1
                exp_upper += (dyadic_upper(1/(1-z))-1)/q
            assert exp_upper <= F(27,25)
            for Q in (F(0), F(1,4), F(1,2), F(1), F(2), F(4)):
                high = sum(b > Q*den for nums in values.values() for b in nums)
                for nums in values.values():
                    low = sum(b <= Q*den for b in nums)
                    assert F(q*low,den) <= 1+Q
                hits = 0
                for size,c in enumerate(sorted(counts,reverse=True),1):
                    hits += c
                    assert F(hits,den) <= (1+Q)*F(size,q)+F(high,den)
                    target_checks += 1
            rows.append({'n':n,'t':t,'coefficient_records':selected_here,
                         'actual_strict_records':actual_here,'nonempty_fibres':len(values),
                         'density_exponential_rational_upper':str(exp_upper)})
    assert words == 2**max_total-1
    assert all(value <= 2 for value in exponential_by_length.values())
    assert mismatches and margins > 0
    return {'max_total':max_total,'words':words,'coefficient_records':selected_count,
            'actual_strict_records':actual_count,'actual_suffix_identities':suffixes,
            'nonvacuous_actual_record_margins':margins,'fibre_rank_checks':rank_checks,
            'target_split_checks':target_checks,'coefficient_only_examples':mismatches,
            'truncated_correction_exponential_upper':{
                str(n):str(v) for n,v in exponential_by_length.items()},'rows':rows},cross


def dynamic_moments(max_n, cross, max_total):
    # Independent DP: aggregate integer numerator powers after each gap.
    # Prefix sums over the previous total avoid enumerating gap words.
    T, K = 2*max_n, 4
    prev = [[0]*(T+1) for _ in range(K+1)]
    prev[0][0] = 1
    rows = []
    cross_checks = moment_checks = 0
    for n in range(1,max_n+1):
        cur = [[0]*(T+1) for _ in range(K+1)]
        prefix = [F(0)]*(K+1)
        b = 3**(n-1)
        for t in range(1,T+1):
            for k in range(K+1):
                prefix[k] += F(prev[k][t-1],2**((t-1)*k))
            if 2**t < 3**n:
                continue
            for k in range(K+1):
                value = sum(comb(k,j)*b**(k-j)*2**(t*j)*prefix[j] for j in range(k+1))
                assert value.denominator == 1
                cur[k][t] = value.numerator
            if t <= max_total and n <= t:
                assert [cur[k][t] for k in range(K+1)] == cross[n,t]
                cross_checks += 1
        for k in range(K+1):
            truncated = sum(F(cur[k][t],2**(t*(k+1))) for t in range(n,T+1))
            assert truncated <= 2*factorial(k)*24**k
            moment_checks += 1
        den = comb(2*n-1,n-1)
        row = {'n':n,'central_record_words':cur[0][2*n],
               'central_record_probability':str(F(cur[0][2*n],den)),
               'central_restricted_correction_moments':[
                   str(F(cur[k][2*n],2**(2*n*k)*den)) for k in range(1,K+1)]}
        if n <= 12 or n & (n-1) == 0:
            rows.append(row)
        prev = cur
    return {'max_depth':max_n,'total_cutoff':T,'moment_orders':list(range(K+1)),
            'independent_enumeration_cross_checks':cross_checks,
            'truncated_moment_bounds':moment_checks,
            'scope':'Finite exact word counts and moments; omitted totals are not claimed absent',
            'rows':rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads',type=int,default=16)
    parser.add_argument('--max-total',type=int,default=16)
    parser.add_argument('--moment-depth',type=int,default=128)
    parser.add_argument('--lean',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args = parser.parse_args()
    assert 4 <= args.max_total <= 20 and args.moment_depth >= args.max_total
    OUT.mkdir(parents=True,exist_ok=True)
    parents = authenticate()
    build = kernel(args.lean,args.threads)
    steps = one_step_checks()
    words,cross = exact_words(args.max_total)
    print('Kernel, finite Lyapunov, word and actual-record checks passed.',flush=True)
    moments = dynamic_moments(args.moment_depth,cross,args.max_total)
    finite = {'one_step':steps,'words':words,'moments':moments}
    (OUT/'finite-checks.json').write_text(json.dumps(finite,indent=2)+'\n')
    summary = {k:words[k] for k in ('words','coefficient_records','actual_strict_records',
               'actual_suffix_identities','nonvacuous_actual_record_margins','fibre_rank_checks','target_split_checks')}
    summary.update({'lyapunov_states':steps['states'],'moment_depth':args.moment_depth,
                    'independent_moment_cross_checks':moments['independent_enumeration_cross_checks'],
                    'truncated_moment_bounds':moments['truncated_moment_bounds']})
    files = ['docs/RECORD-CORRECTION-TAIL.md','lean/RecordCorrectionTail.lean',
             'verify_record_correction_tail.py','results/record-correction-tail/axioms.txt',
             'results/record-correction-tail/finite-checks.json',
             'docs/RECORD-MINIMUM-DESCENT.md','docs/CENTRAL-BRIDGE-DENSITY.md',
             'docs/PROFINITE-ERGODICITY.md','docs/INTEGER-HORIZON-TRANSITION.md']
    files += [f'results/{name}/verification.json' for name in parents]
    rec = {'status':'passed','verified_at_utc':datetime.now(timezone.utc).isoformat(),
           'conjecture_status':'unresolved','kernel':build,'authenticated_inputs':parents,
           'finite_summary':summary,
           'written_unconditional':['Exponential correction moment on coefficient-record words',
                                    'Uniform fixed-total exponential density bound and logarithmic target transfer',
                                    'Polynomial all-total Lp bounds and an integer test for actual records'],
           'written_conditional':{
               'all_total_density':'All finite Lp limits, using Tao fine-scale mixing',
               'central_actual_records':'All finite Lp limits and every target exponent eta<1, additionally using written premise (J)'},
           'not_kernel_formalized':['Probability law and square-root envelope interpretation',
                                   'Exponential and moment series, infinite sums and fibre ordering',
                                   'Tao input, joint premise (J), interpolation and density limits',
                                   'Canonical integer-mark probability assembly'],
           'not_proved':['Uniform density bound at p=infinity','Occurrence of the next actual record',
                         'Transport over arbitrarily late passage times','Exclusion of all cycles or divergent orbits'],
           'commands':[f'python3 verify_record_correction_tail.py --threads {args.threads} --max-total {args.max_total} --moment-depth {args.moment_depth}'],
           'sha256':{file:sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps({'status':'passed','kernel_roots':build['roots'],'finite_summary':summary,
                      'manifest_entries':len(files),'conjecture_status':'unresolved'},indent=2))


if __name__ == '__main__':
    main()
