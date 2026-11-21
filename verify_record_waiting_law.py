#!/usr/bin/env python3
"""Exact finite checks for record continuation and censored waiting laws.

Mixing and asymptotic probability claims remain written. Finite nonentry
is censored and is never classified as an infinite actual waiting time.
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

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results/record-waiting-law'
COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
SOURCE = ROOT / 'lean/RecordWaitingLaw.lean'
CENSORED = -1


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    result = {}
    for name in ('record-correction-tail','horizon-transfer','coefficient-stopping'):
        path = ROOT/'results'/name/'verification.json'
        rec = json.loads(path.read_text())
        assert rec['status'] == 'passed'
        for file,digest in rec['sha256'].items():
            assert sha(ROOT/file) == digest,(name,file)
        result[name] = {'manifest_entries':len(rec['sha256']), 'record_sha256':sha(path)}
    return result


def kernel(lean,threads):
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.33.1,' in version and COMMIT in version
    roots = re.findall(r'^theorem (\w+)',SOURCE.read_text(),re.M)
    assert len(roots) == 12
    for file in (ROOT/'CollatzAffine.lean',SOURCE):
        source=file.read_text()
        for token in ('sorry','native_decide','axiom ','unsafe '):
            assert token not in source,(file,token)
    started=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='record-waiting-law-') as tmp:
        folder=Path(tmp)
        env=dict(os.environ,LEAN_PATH=tmp)
        for source,name in ((ROOT/'CollatzAffine.lean','CollatzAffine'),(SOURCE,'RecordWaitingLaw')):
            p=subprocess.run([lean,'-j',str(threads),'-o',str(folder/(name+'.olean')),str(source)],
                             cwd=ROOT,env=env,capture_output=True,text=True)
            assert p.returncode == 0 and not p.stderr,p.stdout+p.stderr
            if name == 'RecordWaitingLaw':
                assert not p.stdout.strip(),p.stdout
        audit=folder/'Audit.lean'
        audit.write_text('import RecordWaitingLaw\n'+''.join(
            f'#print axioms RecordWaitingLaw.{name}\n' for name in roots))
        p=subprocess.run([lean,str(audit)],cwd=folder,env=env,capture_output=True,text=True)
        assert p.returncode == 0 and not p.stderr,p.stdout+p.stderr
    found=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",p.stdout,re.M)
    axioms={name.split('.')[-1]:sorted(a.strip() for a in raw.replace('\n',' ').split(',') if a.strip())
            for name,raw in found}
    assert set(axioms)==set(roots)
    assert all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in axioms.values())
    (OUT/'axioms.txt').write_text(p.stdout)
    return {'version':version,'roots':len(roots),'fresh_modules':['CollatzAffine','RecordWaitingLaw'],
            'axioms':axioms,'native_evaluation':False,'elapsed_seconds':round(time.monotonic()-started,3)}


def T(x):
    return (3*x+1)//2 if x & 1 else x//2


def coefficient_model(H=1024):
    alive={1:1}
    powers=[3**j for j in range(H+2)]
    masses={}
    survival={0:F(1),1:F(1)}
    stopped=F(0)
    mean=F(2)
    checks=0
    rows=[]
    for t in range(2,H+1):
        nxt=Counter()
        dead=0
        for j,count in alive.items():
            for k in (j,j+1):
                if powers[k] < 2**t:
                    dead+=count
                else:
                    nxt[k]+=count
        alive=nxt
        masses[t]=F(dead,2**(t-1))
        survival[t]=F(sum(alive.values()),2**(t-1))
        stopped+=masses[t]
        assert stopped+survival[t]==1
        if t<H:
            mean+=survival[t]
        if t%8==0:
            b=t//8
            binomial=sum(comb(t-1,k) for k in range(5*b,t))
            assert sum(alive.values()) <= binomial
            assert F(binomial,2**(t-1)) <= F(3,4)*F(4**8,3**3*5**5)**b
            assert survival[t] <= F(3,4)*F(7,9)**b
            checks+=1
        if t<=32 or t%64==0:
            rows.append({'clock':t,'first_drop_mass':str(masses[t]),'survival_mass':str(survival[t])})
    assert masses[2]==F(1,2) and masses[4]==masses[5]==F(1,8)
    # Independent complete binary-word replay through clock 16.
    enum=Counter()
    for bits in range(2**15):
        j=1
        hit=CENSORED
        for t in range(2,17):
            j+=(bits>>(t-2)) & 1
            if 3**j < 2**t:
                hit=t
                break
        enum[hit]+=1
    for t in range(2,17):
        assert F(enum[t],2**15)==masses[t]
    assert F(enum[CENSORED],2**15)==survival[16]
    remainder=27*F(7,9)**(H//8)
    lower,upper=F(598530370437,10**11),F(598530370438,10**11)
    assert lower < mean and mean+remainder < upper
    result={'clock':H,'normalization_checks':H-1,'rational_tail_checks':checks,
            'independent_binary_words':2**15,'truncated_mean':str(mean),
            'mean_remainder_bound':str(remainder),
            'mean_lower_decimal':'5.98530370437','mean_upper_decimal':'5.98530370438',
            'mean_scope':'Infinite comparison mean enclosure uses the written geometric tail argument',
            'rows':rows}
    return result,masses,survival


def large_prefix_checks():
    starts=prefixes=0
    for H in (4,8,16,32,64):
        for offset in range(1024):
            y=3**H+2+2*offset
            z=y
            j=B=0
            actual=coefficient=CENSORED
            for t in range(1,H+1):
                bit=z & 1
                B=3**bit*B+bit*2**(t-1)
                j+=bit
                z=T(z)
                assert 2**t*z==3**j*y+B
                assert B+2**t<=3**t
                assert (z<y)==(3**j<2**t)
                if actual==CENSORED and z<y:
                    actual=t
                if coefficient==CENSORED and 3**j<2**t:
                    coefficient=t
                prefixes+=1
            assert actual==coefficient
            starts+=1
    return {'actual_sources':starts,'actual_prefixes':prefixes,'max_clock':64,
            'max_source_exceeds_three_to_64':True,'uncensored_convergence_claim':False}


def central_records(n):
    total=2*n
    q=3**n
    modulus=2**(total+1)
    inv=pow(q,-1,modulus)
    counts=Counter()
    words=steps=0
    def walk(word,s,G):
        nonlocal words,steps
        if len(word)==n:
            assert s==total
            x=((2**total-G)*inv)%modulus
            assert 0<x<modulus and x&1
            y=(q*x+G)//2**total
            assert y&1 and 0<y<2*q and q*x+G==2**total*y
            z=x
            strict=True
            for a in word:
                strict=strict and y<z
                v=3*z+1
                assert v%2**a==0 and (v//2**a)&1
                z=v//2**a
                steps+=a
            assert z==y
            if strict:
                counts[y]+=1
            words+=1
            return
        remaining=n-len(word)-1
        if remaining==0:
            a=total-s
            walk(word+(a,),total,3*G+2**s)
        else:
            for a in range(1,total-s-remaining+1):
                walk(word+(a,),s+a,3*G+2**s)
    walk((),0,0)
    assert words==comb(total-1,n-1)
    return counts,words,steps


def finite_law_tv(actual,total,model):
    keys=set(actual)|set(model)
    return sum(abs(F(actual.get(k,0),total)-model.get(k,F(0))) for k in keys)/2


def central_checks(max_n,masses,survival):
    rows=[]
    words=records=steps=joint_checks=waiting_checks=margin_checks=0
    for n in range(2,max_n+1):
        counts,nwords,nsteps=central_records(n)
        count=sum(counts.values())
        assert count>0
        words+=nwords
        records+=count
        steps+=nsteps
        future={}
        waits={}
        observed=Counter()
        for y,c in counts.items():
            z=y
            pattern=0
            stop=0 if y==1 else CENSORED
            for t in range(1,129):
                z=T(z)
                if t<=16:
                    pattern|=(z&1)<<(t-1)
                if stop==CENSORED and z<y:
                    stop=t
                if t>=16 and stop!=CENSORED:
                    break
            future[y]=pattern
            waits[y]=stop
            observed[stop]+=c
            for H in (4,8,16):
                if y>3**H:
                    j=1
                    hit=CENSORED
                    for t in range(2,H+1):
                        j+=(pattern>>(t-2))&1
                        if 3**j<2**t:
                            hit=t
                            break
                    actual=stop if 0<=stop<=H else CENSORED
                    assert actual==hit
                    margin_checks+=1
        model={t:p for t,p in masses.items() if t<=128 and p}
        model[CENSORED]=survival[128]
        wait_tv=finite_law_tv(observed,count,model)
        transfer_rows=[]
        for m in sorted({1,n//2}):
            u,N=3**m,3**(n-m)
            coarse=Counter()
            occupied=Counter()
            for y,c in counts.items():
                coarse[y%u]+=c
                occupied[y%u]+=1
            fine_num=sum(abs(N*c-coarse[y%u]) for y,c in counts.items())
            fine_num+=sum((N-occupied[a])*c for a,c in coarse.items())
            kappa=F(fine_num,2*N*count)
            for L in (1,2,4,7,8,12,15,16):
                M=2**L
                joint=Counter()
                pattern_counts=Counter()
                for y,c in counts.items():
                    joint[y%u,future[y]&(M-1)]+=c
                for a,pattern in joint:
                    pattern_counts[a]+=1
                num=sum(abs(M*c-coarse[a]) for (a,pattern),c in joint.items())
                num+=sum((M-pattern_counts[a])*c for a,c in coarse.items())
                tv=F(num,2*M*count)
                remainder=N%M
                delta=F(remainder*(M-remainder),M*N)
                assert tv<=kappa+delta
                joint_checks+=1
                transfer_rows.append({'coarse_depth':m,'future_bits':L,'joint_tv':str(tv),
                                      'fine_tv':str(kappa),'progression_tv':str(delta)})
                if L in (7,15):
                    H=L+1
                    actual=Counter()
                    for y,c in counts.items():
                        wait=waits[y]
                        actual[wait if 0<=wait<=H else CENSORED]+=c
                    cmp={t:p for t,p in masses.items() if t<=H and p}
                    cmp[CENSORED]=survival[H]
                    small=F(sum(c for y,c in counts.items() if y<=3**H),count)
                    d=finite_law_tv(actual,count,cmp)
                    assert d<=kappa+delta+small
                    waiting_checks+=1
        rows.append({'n':n,'central_words':nwords,'strict_record_words':count,
                     'distinct_record_endpoints':len(counts),'waiting_cutoff':128,
                     'censored_count':observed[CENSORED],
                     'censored_wait_tv':str(wait_tv),'censored_wait_tv_decimal_illustration':float(wait_tv),
                     'waiting_counts':{str(k):v for k,v in sorted(observed.items())},
                     'transfer_checks':transfer_rows})
    return {'max_depth':max_n,'central_words':words,'strict_record_words':records,
            'canonical_shortcut_steps':steps,'joint_transfer_checks':joint_checks,
            'censored_wait_transfer_checks':waiting_checks,
            'nonvacuous_large_endpoint_comparisons':margin_checks,
            'censoring_label':CENSORED,'rows':rows}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads',type=int,default=16)
    parser.add_argument('--max-depth',type=int,default=12)
    parser.add_argument('--lean',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'))
    args=parser.parse_args()
    assert 3<=args.max_depth<=14
    OUT.mkdir(parents=True,exist_ok=True)
    parents=authenticate()
    build=kernel(args.lean,args.threads)
    model,masses,survival=coefficient_model()
    prefixes=large_prefix_checks()
    print('Kernel, comparison waiting law and large-source prefix checks passed.',flush=True)
    central=central_checks(args.max_depth,masses,survival)
    finite={'comparison_model':model,'large_prefixes':prefixes,'central_records':central}
    (OUT/'finite-checks.json').write_text(json.dumps(finite,indent=2)+'\n')
    summary={k:central[k] for k in ('central_words','strict_record_words','canonical_shortcut_steps',
             'joint_transfer_checks','censored_wait_transfer_checks','nonvacuous_large_endpoint_comparisons')}
    summary.update({'kernel_roots':build['roots'],'comparison_clock':model['clock'],
                    'comparison_tail_checks':model['rational_tail_checks'],
                    'independent_binary_words':model['independent_binary_words'],
                    'large_sources':prefixes['actual_sources'],'large_source_prefixes':prefixes['actual_prefixes']})
    files=['docs/RECORD-WAITING-LAW.md','lean/RecordWaitingLaw.lean','CollatzAffine.lean',
           'verify_record_waiting_law.py','results/record-waiting-law/axioms.txt',
           'results/record-waiting-law/finite-checks.json','docs/RECORD-CORRECTION-TAIL.md',
           'docs/PROFINITE-ERGODICITY.md','docs/INTEGER-HORIZON-TRANSITION.md']
    files += [f'results/{name}/verification.json' for name in parents]
    rec={'status':'passed','verified_at_utc':datetime.now(timezone.utc).isoformat(),
         'conjecture_status':'unresolved','kernel':build,'authenticated_inputs':parents,
         'finite_summary':summary,
         'written_conditional_claim':'The next-record waiting distribution in the specified record populations converges in TV to the fair-parity first-descent law with all inverse-power rates',
         'analytic_dependencies':{'independent_gap_population':['Tao fine-scale mixing','written record-density analysis'],
                                  'central_population':['Tao fine-scale mixing','written joint fixed-total premise (J)','written record-density analysis']},
         'comparison_mean_enclosure':['5.98530370437','5.98530370438'],
         'not_kernel_formalized':['Probability pushforwards and TV assembly','Mixing inputs and density limits',
                                 'Bernoulli exponential Markov bound and infinite tail sum','Asymptotic waiting law and truncated moments'],
         'not_proved':['Every record has a successor','Vanishing of each actual infinity atom',
                       'Finiteness of untruncated actual waiting moments','Independence from the full history',
                       'Exclusion of all positive cycles or divergent orbits'],
         'censoring':'Finite nonentry is censored, never labeled infinite',
         'commands':[f'python3 verify_record_waiting_law.py --threads {args.threads} --max-depth {args.max_depth}'],
         'sha256':{file:sha(ROOT/file) for file in files}}
    (OUT/'verification.json').write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps({'status':'passed','finite_summary':summary,'manifest_entries':len(files),
                      'conjecture_status':'unresolved'},indent=2))


if __name__=='__main__':
    main()
