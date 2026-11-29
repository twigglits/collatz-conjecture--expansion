#!/usr/bin/env python3
"""Exact finite support for docs/RECORD-RESIDUE-SECOND-ORDER.md.

Paired Rust binary: src/bin/verify-record-residue-second-order.rs (CLAUDE.md
hard rule). Both use only integer arithmetic: exact rationals and 256-bit
fixed-point intervals with directed rounding. Their JSON output must be
byte-identical apart from the timestamp, command and self-hash fields.

Checks, all independent of the written proofs:
  1. Lemma 1 (product form) against exact binomial ratios.
  2. Lemma 2 (pointwise logarithmic bound) at every admissible D, with
     rigorous interval logarithms.
  3. Moment identities, E h^2 = (m^2+m)/2, and the curvature constant f''(1/4).
  4. Mean absolute base-likelihood remainders: the preceding note's table
     and large-n rows, with rigorous bounds on the omitted tails.
  5. A rigorous interval sweep of n^2 E|R-1-h/n|/(m^2+1) up to m=n^0.7.
The probability theorem itself remains written. No Collatz proof.
"""
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib
import json
from math import comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results/record-residue-second-order'
PARENT = 'record-residue-response'
SELF = 'verify_record_residue_second_order.py'
PREC = 256
ONE = 1 << PREC
LOG_TERMS = 90
# Preceding note's table: (m, n, mean in units of 1e-13, as printed to 9 digits).
PREVIOUS_TABLE = [(1, 100, 719884572), (2, 100, 2109126630), (4, 100, 7004701830),
                  (8, 256, 3899394460), (16, 1024, 909591613)]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def authenticate():
    path = ROOT / 'results' / PARENT / 'verification.json'
    rec = json.loads(path.read_text())
    assert rec['status'] == 'passed'
    for file, digest in rec['sha256'].items():
        assert sha(ROOT / file) == digest, (PARENT, file)
    return {PARENT: {'files': len(rec['sha256']), 'record_sha256': sha(path)}}


# ---------- fixed-point intervals: a pair (lo, hi) of integers bracketing value * 2^PREC ----------

def fdiv(a, b):
    return a // b


def cdiv(a, b):
    return -((-a) // b)


def q(a, b):
    """Interval for the rational a/b, b > 0."""
    return (fdiv(a * ONE, b), cdiv(a * ONE, b))


def iadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def isub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def imul(x, y):
    c = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    return (fdiv(min(c), ONE), cdiv(max(c), ONE))


def iabs(x):
    if x[0] >= 0:
        return x
    if x[1] <= 0:
        return (-x[1], -x[0])
    return (0, max(-x[0], x[1]))


def log1m(a, b):
    """Interval for log(1 - a/b), requiring b > 0 and |a/b| <= 1/2.

    -log(1-x) = sum_{k>=1} x^k/k; after K terms the tail is at most
    2|x|^(K+1)/(K+1) in absolute value when |x| <= 1/2.
    """
    assert b > 0 and 2 * abs(a) <= b
    lo = hi = 0
    ak, bk = 1, 1
    for k in range(1, LOG_TERMS + 1):
        ak *= a
        bk *= b
        lo += fdiv(ak * ONE, k * bk)
        hi += cdiv(ak * ONE, k * bk)
    tail = cdiv(2 * abs(ak * a) * ONE, (LOG_TERMS + 1) * bk * b)
    return (-hi - tail, -lo + tail)


def fixed_str(x, digits):
    """Decimal string of floor(x * 10^digits / 2^PREC) / 10^digits, for x >= 0."""
    assert x >= 0
    s = str(fdiv(x * 10 ** digits, ONE)).rjust(digits + 1, '0')
    return s[:-digits] + '.' + s[-digits:]


def sci_str(x, digits=9):
    """Scientific string of x / 2^PREC > 0, truncated to `digits` significant digits."""
    assert x > 0
    if x >= ONE:
        e = len(str(x // ONE)) - 1
    else:
        e = 0
        while x * 10 ** (-e) < ONE:
            e -= 1
    shift = digits - 1 - e
    v = fdiv(x * 10 ** shift, ONE) if shift >= 0 else fdiv(x, ONE * 10 ** (-shift))
    s = str(v)
    assert len(s) == digits
    return f'{s[0]}.{s[1:]}e{e:+03d}'


def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


# ---------- likelihoods ----------

def p_total(N, t):
    return F(comb(t - 1, N - 1), 2 ** t) if t >= N >= 1 else F(0)


def R_binomial(n, m, D):
    N = n - m
    return p_total(N, 2 * N - D) / p_total(n, 2 * n)


def R_product(n, m, D):
    N = n - m
    if D > N:
        return F(0)
    r = F(1)
    for k in range(N + 1, n + 1):
        r *= F(2 * k, 2 * k - 1)
    if D >= 0:
        for i in range(D):
            r *= 1 - F(i - 1, 2 * N - 1 - i)
    else:
        for i in range(1, -D + 1):
            r *= 1 - F(i + 1, 2 * N + 2 * i)
    return r


def h4(m, D):
    """4h = 2m + 3D - D^2."""
    return 2 * m + 3 * D - D * D


def eps_frac(m, n, D):
    N, a = n - m, abs(D)
    return F(m * m, 4 * N * N) + F((2 * m + a) * (D * D + 2), 4 * n * N) + F((a + 2) ** 3, 3 * N * N)


# ---------- checks ----------

def check_product_form():
    count = 0
    for n, m in [(6, 1), (9, 2), (20, 5), (40, 13), (75, 30), (120, 1)]:
        N = n - m
        for D in range(-m, N + 4):
            assert R_product(n, m, D) == R_binomial(n, m, D), (n, m, D)
            count += 1
    return {'exact_product_identities': count}


def check_pointwise():
    count, worst = 0, 0
    for m, n in [(1, 50), (3, 80), (5, 200), (10, 400), (20, 1600)]:
        N = n - m
        neg_log_lambda = (0, 0)
        for k in range(N + 1, n + 1):
            neg_log_lambda = iadd(neg_log_lambda, log1m(1, 2 * k))
        log_lambda = (-neg_log_lambda[1], -neg_log_lambda[0])
        logs = {0: log_lambda}
        acc = log_lambda
        for i in range(0, N // 2):
            acc = iadd(acc, log1m(i - 1, 2 * N - 1 - i))
            logs[i + 1] = acc
        acc = log_lambda
        for i in range(1, m + 1):
            acc = iadd(acc, log1m(i + 1, 2 * N + 2 * i))
            logs[-i] = acc
        for D in range(-m, N // 2 + 1):
            diff = iabs(isub(logs[D], q(h4(m, D), 4 * n)))
            e = eps_frac(m, n, D)
            assert diff[1] * e.denominator <= e.numerator * ONE, (m, n, D)
            worst = max(worst, cdiv(diff[1] * e.denominator * 10 ** 6, e.numerator * ONE))
            count += 1
    return {'pointwise_checks': count, 'max_ratio_to_bound_ppm_upper': worst,
            'scope': 'Rigorous 256-bit interval logarithms; every check is an exact integer comparison'}


def check_moments():
    S = [F(1)]
    for j in range(1, 7):
        S.append(1 + sum(comb(j, i) * S[i] for i in range(j)))
    assert S[1:5] == [2, 6, 26, 150]
    central = [sum(comb(r, i) * S[i] * (-2) ** (r - i) for i in range(r + 1)) for r in range(7)]
    assert central[1:5] == [0, 2, 6, 38]
    mom = [F(1)] + [F(0)] * 6
    for m in range(1, 13):
        mom = [sum(comb(r, i) * mom[i] * central[r - i] for i in range(r + 1)) for r in range(7)]
        assert mom[2] == 2 * m and mom[3] == 6 * m and mom[4] == 12 * m * m + 26 * m
        Eh2 = (4 * m * m + 9 * mom[2] + mom[4] + 12 * m * mom[1] - 4 * m * mom[2] - 6 * mom[3]) / 16
        assert Eh2 == F(m * m + m, 2)
        assert 100 * mom[2] * mom[4] <= 88 * 88 * m ** 3
    # e^(1/4) <= S_12(1/4) + 2 (1/4)^13/13!; g(y) = 2y/(2-y)^2 increases on (0,2).
    y = sum(F(1, 4 ** k * fact(k)) for k in range(13)) + F(2, 4 ** 13 * fact(13))
    g = 2 * y / (2 - y) ** 2
    assert g < F(501, 100)
    return {'power_sums': [int(x) for x in S[1:7]], 'central_moments_X': [int(x) for x in central[1:7]],
            'moment_identities_checked_m_max': 12,
            'f_second_derivative_at_quarter_upper': fixed_str(q(g.numerator, g.denominator)[1], 9)}


def tail_upper(n, m, t0):
    """Exact bound on sum_{s>=t0} P(A_m=s)|R-1-h/n|, t0 >= 2m.

    P(A_m=s) <= 2^m (3/4)^s, R <= 2, |h| <= (2m+3D+D^2)/4. With D=d0+j,
    sum_j (3/4)^j (a+bj+cj^2) = 4a+12b+84c.
    """
    d0 = t0 - 2 * m
    assert d0 >= 0
    a = 3 + F(2 * m + 3 * d0 + d0 * d0, 4 * n)
    b = F(3 + 2 * d0, 4 * n)
    c = F(1, 4 * n)
    return F(2 ** m * 3 ** t0, 4 ** t0) * (4 * a + 12 * b + 84 * c)


def lower_tail_upper(n, m, t1):
    """Exact bound on the part s <= t1 < 2m.

    P(A_m <= t1) <= (3/2)^t1 2^-m (generating function at 2/3); there
    |R-1-h/n| <= 3 + (5m+m^2)/(4n) because |D| <= m.
    """
    if t1 < m:
        return F(0)
    return F(3 ** t1, 2 ** (t1 + m)) * (3 + F(5 * m + m * m, 4 * n))


def mean_interval(n, m, lo_s, hi_s):
    """Interval for sum_{lo_s<=s<=hi_s} P(A_m=s)|R(n;m,s)-1-h/n|.

    P and R start from seeds at s0=2m (D=0) and are propagated both ways with
    P(s+1)/P(s) = s/(2(s-m+1)) and the factors of Lemma 1.
    """
    N = n - m
    s0 = 2 * m
    lam = q(1, 1)
    for k in range(N + 1, n + 1):
        lam = imul(lam, q(2 * k, 2 * k - 1))
    P0 = q(comb(s0 - 1, m - 1), 2 ** s0)
    total = (0, 0)

    def term(P, R, D):
        return imul(P, iabs(isub(R, q(4 * n + h4(m, D), 4 * n))))

    P, R = P0, lam
    for s in range(s0, hi_s + 1):
        D = s - 2 * m
        if s >= lo_s:
            total = iadd(total, term(P, R, D))
        P = imul(P, q(s, 2 * (s - m + 1)))
        R = imul(R, q(2 * N - 2 * D, 2 * N - 1 - D)) if D + 1 <= N else (0, 0)
    P, R = P0, lam
    for s in range(s0 - 1, max(lo_s, m) - 1, -1):
        d = 2 * m - s
        P = imul(P, q(2 * (s - m + 1), s))
        R = imul(R, q(2 * N + d - 1, 2 * N + 2 * d))
        total = iadd(total, term(P, R, -d))
    return total


def check_means():
    rows = []
    for m, n, old in PREVIOUS_TABLE:
        hi_s = 2 * m + 2 * n
        mean = mean_interval(n, m, m, hi_s)
        tail = tail_upper(n, m, hi_s + 1)
        tail_hi = q(tail.numerator, tail.denominator)[1]
        for x in mean:
            assert abs(x * 10 ** 13 - old * ONE) * 10 ** 8 <= old * ONE, (m, n)
        rows.append({'m': m, 'n': n, 'mean_lower': sci_str(mean[0]), 'tail_upper': sci_str(max(tail_hi, 1)),
                     'n2_mean_over_m2p1_lower': fixed_str(fdiv(mean[0] * n * n, m * m + 1), 4),
                     'matches_previous_table': True})
    for n in (10 ** 5, 10 ** 6):
        for m in (1, 4, 16):
            hi_s = 2 * m + 260
            mean = mean_interval(n, m, m, hi_s)
            tail = tail_upper(n, m, hi_s + 1)
            tail_hi = q(tail.numerator, tail.denominator)[1]
            assert tail_hi * 10 ** 6 < mean[0]
            assert (mean[1] + tail_hi) * n * n <= 189 * (m * m + 1) * ONE
            rows.append({'m': m, 'n': n, 'mean_lower': sci_str(mean[0]), 'tail_upper': sci_str(max(tail_hi, 1)),
                         'n2_mean_lower': fixed_str(mean[0] * n * n, 4),
                         'n2_mean_over_m2p1_lower': fixed_str(fdiv(mean[0] * n * n, m * m + 1), 4)})
    return rows


def root_floor(x, a, b):
    """floor(x^(a/b)) for positive integers, by exact binary search."""
    lo, hi = 0, x + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** b <= x ** a:
            lo = mid
        else:
            hi = mid
    return lo


def interval_sweep():
    rows = []
    for n in (10 ** 4, 10 ** 5, 10 ** 6):
        for m in sorted({1, 4, 16, 64, 256, isqrt(n), root_floor(n, 7, 10)}):
            W = 60 * isqrt(2 * m) + 200
            lo_s, hi_s = max(m, 2 * m - W), 2 * m + W
            mean = mean_interval(n, m, lo_s, hi_s)
            tail = tail_upper(n, m, hi_s + 1) + lower_tail_upper(n, m, lo_s - 1)
            tail_hi = q(tail.numerator, tail.denominator)[1]
            lo = fdiv(mean[0] * n * n, m * m + 1)
            hi = cdiv((mean[1] + tail_hi) * n * n, m * m + 1)
            assert 3 * ONE < 10 * lo and 100 * hi < 45 * ONE, (n, m)
            assert (hi - lo) * 10 ** 6 < ONE, (n, m)
            rows.append({'n': n, 'm': m, 'window': W, 'n2_mean_over_m2p1_lower': fixed_str(lo, 6),
                         'n2_mean_over_m2p1_upper_with_tails': fixed_str(hi, 6)})
    return {'rows': rows, 'scope': 'Rigorous 256-bit intervals; omitted tails bounded exactly'}


def all_checks():
    return {'product_form': check_product_form(), 'pointwise': check_pointwise(),
            'moments': check_moments(), 'means': check_means(), 'sweep': interval_sweep()}


def main():
    import sys
    if len(sys.argv) == 3 and sys.argv[1] == '--checks-only':
        # Parity mode: write only the finite checks to the given path; no manifest.
        Path(sys.argv[2]).write_text(json.dumps(all_checks(), indent=2, sort_keys=True) + '\n')
        return
    OUT.mkdir(parents=True, exist_ok=True)
    parents = authenticate()
    checks = all_checks()
    (OUT / 'finite-checks.json').write_text(json.dumps(checks, indent=2, sort_keys=True) + '\n')
    files = ['docs/RECORD-RESIDUE-SECOND-ORDER.md', SELF, 'docs/RECORD-RESIDUE-RESPONSE.md',
             'results/record-residue-second-order/finite-checks.json', f'results/{PARENT}/verification.json']
    summary = {'exact_product_identities': checks['product_form']['exact_product_identities'],
               'pointwise_checks': checks['pointwise']['pointwise_checks'],
               'pointwise_max_ratio_ppm_upper': checks['pointwise']['max_ratio_to_bound_ppm_upper'],
               'mean_rows': len(checks['means']), 'sweep_rows': len(checks['sweep']['rows'])}
    rec = {'status': 'passed', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
           'conjecture_status': 'unresolved', 'kernel': None, 'authenticated_inputs': parents,
           'finite_summary': summary,
           'written_claims': ['Exact product form of the central prefix likelihood (Lemma 1)',
                              'Pointwise bound |log R - h/n| <= eps(D) for -m <= D <= N/2 (Lemma 2)',
                              'Averaged base remainder E|R-1-h/n| <= 189(m^2+1)/n^2 + 7exp(-n^(delta/4)/24) for m <= n^(1-delta) (Proposition 4)',
                              'Uniform O((m^2+1)/n^2) L1 remainder for the signed first-order expansion, m <= n^(1-delta)',
                              'Hence o(1/n) remainder for every m=o(n^(1/2))'],
           'external_mixing_used': False,
           'not_kernel_formalized': ['All of the above'],
           'not_proved': ['Control at integer-scale depth m comparable to n',
                          'A lower bound on ||Gamma_m||_1 or a relative-error expansion',
                          'Control of every exceptional deterministic trajectory',
                          'Exclusion of all cycles or divergence'],
           'commands': ['python3 ' + SELF],
           'sha256': {file: sha(ROOT / file) for file in files}}
    (OUT / 'verification.json').write_text(json.dumps(rec, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'finite_summary': summary,
                      'conjecture_status': 'unresolved'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
