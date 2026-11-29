//! Exact finite support for docs/RECORD-RESIDUE-SECOND-ORDER.md.
//!
//! Rust pair of verify_record_residue_second_order.py (CLAUDE.md hard rule).
//! Mirrors the Python algorithm operation for operation: exact rationals and
//! 256-bit fixed-point intervals with directed rounding, so the JSON output is
//! byte-identical apart from the timestamp, command and self-hash fields.
//! The probability theorem itself remains written. No Collatz proof.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const PARENT: &str = "record-residue-response";
const SELF: &str = "src/bin/verify-record-residue-second-order.rs";
const PREC: u64 = 256;
const LOG_TERMS: u32 = 90;
const PREVIOUS_TABLE: [(i64, i64, i64); 5] = [
    (1, 100, 719884572),
    (2, 100, 2109126630),
    (4, 100, 7004701830),
    (8, 256, 3899394460),
    (16, 1024, 909591613),
];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sha(path: &Path) -> String {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn bi(x: i64) -> BigInt {
    BigInt::from(x)
}

fn one_fp() -> BigInt {
    BigInt::one() << PREC
}

fn pow(b: i64, e: u64) -> BigInt {
    bi(b).pow(e as u32)
}

// ---------- integer helpers ----------

fn fdiv(a: &BigInt, b: &BigInt) -> BigInt {
    assert!(b.is_positive());
    let q = a / b;
    if (a % b).is_negative() { q - 1 } else { q }
}

fn cdiv(a: &BigInt, b: &BigInt) -> BigInt {
    -fdiv(&(-a), b)
}

fn comb(n: i64, k: i64) -> BigInt {
    if k < 0 || k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut r = BigInt::one();
    for i in 1..=k {
        r = r * bi(n - k + i) / bi(i);
    }
    r
}

fn fact(k: i64) -> BigInt {
    let mut r = BigInt::one();
    for i in 2..=k {
        r *= bi(i);
    }
    r
}

fn isqrt(x: u64) -> u64 {
    x.isqrt()
}

// ---------- unreduced rationals (denominator > 0) ----------

#[derive(Clone)]
struct Rat {
    n: BigInt,
    d: BigInt,
}

impl Rat {
    fn new(n: BigInt, d: BigInt) -> Rat {
        assert!(!d.is_zero());
        if d.is_negative() { Rat { n: -n, d: -d } } else { Rat { n, d } }
    }
    fn int(x: BigInt) -> Rat {
        Rat { n: x, d: BigInt::one() }
    }
    fn add(&self, o: &Rat) -> Rat {
        Rat::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Rat) -> Rat {
        Rat::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Rat) -> Rat {
        Rat::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn div(&self, o: &Rat) -> Rat {
        Rat::new(&self.n * &o.d, &self.d * &o.n)
    }
    fn eq(&self, o: &Rat) -> bool {
        &self.n * &o.d == &o.n * &self.d
    }
}

// ---------- fixed-point intervals (lo, hi) bracketing value * 2^PREC ----------

type Iv = (BigInt, BigInt);

fn q(a: &BigInt, b: &BigInt) -> Iv {
    let one = one_fp();
    (fdiv(&(a * &one), b), cdiv(&(a * &one), b))
}

fn qi(a: i64, b: i64) -> Iv {
    q(&bi(a), &bi(b))
}

fn iadd(x: &Iv, y: &Iv) -> Iv {
    (&x.0 + &y.0, &x.1 + &y.1)
}

fn isub(x: &Iv, y: &Iv) -> Iv {
    (&x.0 - &y.1, &x.1 - &y.0)
}

fn imul(x: &Iv, y: &Iv) -> Iv {
    let one = one_fp();
    let c = [&x.0 * &y.0, &x.0 * &y.1, &x.1 * &y.0, &x.1 * &y.1];
    let mn = c.iter().min().unwrap();
    let mx = c.iter().max().unwrap();
    (fdiv(mn, &one), cdiv(mx, &one))
}

fn iabs(x: &Iv) -> Iv {
    if !x.0.is_negative() {
        return x.clone();
    }
    if !x.1.is_positive() {
        return (-&x.1, -&x.0);
    }
    let a = -&x.0;
    (BigInt::zero(), if a > x.1 { a } else { x.1.clone() })
}

fn zero_iv() -> Iv {
    (BigInt::zero(), BigInt::zero())
}

/// Interval for log(1 - a/b), b > 0, |a/b| <= 1/2.
fn log1m(a: i64, b: i64) -> Iv {
    assert!(b > 0 && 2 * a.abs() <= b);
    let one = one_fp();
    let (a, b) = (bi(a), bi(b));
    let (mut lo, mut hi) = (BigInt::zero(), BigInt::zero());
    let (mut ak, mut bk) = (BigInt::one(), BigInt::one());
    for k in 1..=LOG_TERMS {
        ak *= &a;
        bk *= &b;
        let den = bi(k as i64) * &bk;
        lo += fdiv(&(&ak * &one), &den);
        hi += cdiv(&(&ak * &one), &den);
    }
    let tail = cdiv(
        &(bi(2) * (&ak * &a).abs() * &one),
        &(bi(LOG_TERMS as i64 + 1) * &bk * &b),
    );
    (-hi - &tail, -lo + &tail)
}

fn fixed_str(x: &BigInt, digits: usize) -> String {
    assert!(!x.is_negative());
    let v = fdiv(&(x * pow(10, digits as u64)), &one_fp()).to_string();
    let s = format!("{v:0>width$}", width = digits + 1);
    let (a, b) = s.split_at(s.len() - digits);
    format!("{a}.{b}")
}

fn sci_str(x: &BigInt) -> String {
    let digits: i64 = 9;
    let one = one_fp();
    assert!(x.is_positive());
    let e: i64 = if *x >= one {
        (x / &one).to_string().len() as i64 - 1
    } else {
        let mut e = 0i64;
        while x * pow(10, (-e) as u64) < one {
            e -= 1;
        }
        e
    };
    let shift = digits - 1 - e;
    let v = if shift >= 0 {
        fdiv(&(x * pow(10, shift as u64)), &one)
    } else {
        fdiv(x, &(&one * pow(10, (-shift) as u64)))
    };
    let s = v.to_string();
    assert_eq!(s.len() as i64, digits);
    let sign = if e < 0 { '-' } else { '+' };
    format!("{}.{}e{}{:02}", &s[..1], &s[1..], sign, e.abs())
}

// ---------- likelihoods ----------

fn p_total(n_gaps: i64, t: i64) -> Rat {
    if t >= n_gaps && n_gaps >= 1 {
        Rat::new(comb(t - 1, n_gaps - 1), BigInt::one() << (t as u64))
    } else {
        Rat::int(BigInt::zero())
    }
}

fn r_binomial(n: i64, m: i64, d: i64) -> Rat {
    let big_n = n - m;
    p_total(big_n, 2 * big_n - d).div(&p_total(n, 2 * n))
}

fn r_product(n: i64, m: i64, d: i64) -> Rat {
    let big_n = n - m;
    if d > big_n {
        return Rat::int(BigInt::zero());
    }
    let mut r = Rat::int(BigInt::one());
    for k in big_n + 1..=n {
        r = r.mul(&Rat::new(bi(2 * k), bi(2 * k - 1)));
    }
    let one = Rat::int(BigInt::one());
    if d >= 0 {
        for i in 0..d {
            r = r.mul(&one.sub(&Rat::new(bi(i - 1), bi(2 * big_n - 1 - i))));
        }
    } else {
        for i in 1..=-d {
            r = r.mul(&one.sub(&Rat::new(bi(i + 1), bi(2 * big_n + 2 * i))));
        }
    }
    r
}

fn h4(m: i64, d: i64) -> i64 {
    2 * m + 3 * d - d * d
}

fn eps_frac(m: i64, n: i64, d: i64) -> Rat {
    let big_n = n - m;
    let a = d.abs();
    Rat::new(bi(m * m), bi(4 * big_n * big_n))
        .add(&Rat::new(bi((2 * m + a) * (d * d + 2)), bi(4 * n * big_n)))
        .add(&Rat::new(pow(a + 2, 3), bi(3 * big_n * big_n)))
}

// ---------- checks ----------

fn check_product_form() -> Value {
    let mut count = 0i64;
    for (n, m) in [(6, 1), (9, 2), (20, 5), (40, 13), (75, 30), (120, 1)] {
        let big_n = n - m;
        for d in -m..big_n + 4 {
            assert!(r_product(n, m, d).eq(&r_binomial(n, m, d)), "{n} {m} {d}");
            count += 1;
        }
    }
    json!({"exact_product_identities": count})
}

fn check_pointwise() -> Value {
    let one = one_fp();
    let mut count = 0i64;
    let mut worst = BigInt::zero();
    for (m, n) in [(1i64, 50i64), (3, 80), (5, 200), (10, 400), (20, 1600)] {
        let big_n = n - m;
        let mut neg = zero_iv();
        for k in big_n + 1..=n {
            neg = iadd(&neg, &log1m(1, 2 * k));
        }
        let log_lambda: Iv = (-&neg.1, -&neg.0);
        let mut logs = std::collections::HashMap::new();
        logs.insert(0i64, log_lambda.clone());
        let mut acc = log_lambda.clone();
        for i in 0..big_n / 2 {
            acc = iadd(&acc, &log1m(i - 1, 2 * big_n - 1 - i));
            logs.insert(i + 1, acc.clone());
        }
        let mut acc = log_lambda.clone();
        for i in 1..=m {
            acc = iadd(&acc, &log1m(i + 1, 2 * big_n + 2 * i));
            logs.insert(-i, acc.clone());
        }
        for d in -m..=big_n / 2 {
            let diff = iabs(&isub(&logs[&d], &qi(h4(m, d), 4 * n)));
            let e = eps_frac(m, n, d);
            assert!(&diff.1 * &e.d <= &e.n * &one, "{m} {n} {d}");
            let r = cdiv(&(&diff.1 * &e.d * pow(10, 6)), &(&e.n * &one));
            if r > worst {
                worst = r;
            }
            count += 1;
        }
    }
    json!({"pointwise_checks": count,
           "max_ratio_to_bound_ppm_upper": Value::from(worst.to_string().parse::<u64>().unwrap()),
           "scope": "Rigorous 256-bit interval logarithms; every check is an exact integer comparison"})
}

fn check_moments() -> Value {
    let mut s: Vec<BigInt> = vec![BigInt::one()];
    for j in 1..7i64 {
        let mut v = BigInt::one();
        for i in 0..j {
            v += comb(j, i) * &s[i as usize];
        }
        s.push(v);
    }
    assert!(s[1..5] == [bi(2), bi(6), bi(26), bi(150)]);
    let central: Vec<BigInt> = (0..7i64)
        .map(|r| (0..=r).map(|i| comb(r, i) * &s[i as usize] * pow(-2, (r - i) as u64)).sum())
        .collect();
    assert!(central[1..5] == [bi(0), bi(2), bi(6), bi(38)]);
    let mut mom: Vec<BigInt> = vec![BigInt::one(), bi(0), bi(0), bi(0), bi(0), bi(0), bi(0)];
    for m in 1..13i64 {
        mom = (0..7i64)
            .map(|r| (0..=r).map(|i| comb(r, i) * &mom[i as usize] * &central[(r - i) as usize]).sum())
            .collect();
        let bm = bi(m);
        assert!(mom[2] == bi(2 * m) && mom[3] == bi(6 * m) && mom[4] == bi(12 * m * m + 26 * m));
        let eh2_16 = bi(4 * m * m) + bi(9) * &mom[2] + &mom[4] + bi(12) * &bm * &mom[1]
            - bi(4) * &bm * &mom[2]
            - bi(6) * &mom[3];
        assert!(eh2_16 == bi(8 * (m * m + m)));
        assert!(bi(100) * &mom[2] * &mom[4] <= bi(88 * 88) * pow(m, 3));
    }
    let mut y = Rat::int(BigInt::zero());
    for k in 0..13i64 {
        y = y.add(&Rat::new(BigInt::one(), pow(4, k as u64) * fact(k)));
    }
    y = y.add(&Rat::new(bi(2), pow(4, 13) * fact(13)));
    let two = Rat::int(bi(2));
    let t = two.sub(&y);
    let g = two.mul(&y).div(&t.mul(&t));
    assert!(&g.n * bi(100) < bi(501) * &g.d);
    let power_sums: Vec<Value> = s[1..7].iter().map(|x| Value::from(x.to_string().parse::<i64>().unwrap())).collect();
    let central_v: Vec<Value> = central[1..7].iter().map(|x| Value::from(x.to_string().parse::<i64>().unwrap())).collect();
    json!({"power_sums": power_sums, "central_moments_X": central_v,
           "moment_identities_checked_m_max": 12,
           "f_second_derivative_at_quarter_upper": fixed_str(&q(&g.n, &g.d).1, 9)})
}

fn tail_upper(n: i64, m: i64, t0: i64) -> Rat {
    let d0 = t0 - 2 * m;
    assert!(d0 >= 0);
    let a = Rat::int(bi(3)).add(&Rat::new(bi(2 * m + 3 * d0 + d0 * d0), bi(4 * n)));
    let b = Rat::new(bi(3 + 2 * d0), bi(4 * n));
    let c = Rat::new(bi(1), bi(4 * n));
    let poly = Rat::int(bi(4)).mul(&a).add(&Rat::int(bi(12)).mul(&b)).add(&Rat::int(bi(84)).mul(&c));
    Rat::new(pow(2, m as u64) * pow(3, t0 as u64), pow(4, t0 as u64)).mul(&poly)
}

fn lower_tail_upper(n: i64, m: i64, t1: i64) -> Rat {
    if t1 < m {
        return Rat::int(BigInt::zero());
    }
    Rat::new(pow(3, t1 as u64), pow(2, (t1 + m) as u64))
        .mul(&Rat::int(bi(3)).add(&Rat::new(bi(5 * m + m * m), bi(4 * n))))
}

fn mean_interval(n: i64, m: i64, lo_s: i64, hi_s: i64) -> Iv {
    let big_n = n - m;
    let s0 = 2 * m;
    let mut lam = qi(1, 1);
    for k in big_n + 1..=n {
        lam = imul(&lam, &qi(2 * k, 2 * k - 1));
    }
    let p0 = q(&comb(s0 - 1, m - 1), &(BigInt::one() << (s0 as u64)));
    let mut total = zero_iv();
    let term = |p: &Iv, r: &Iv, d: i64| imul(p, &iabs(&isub(r, &qi(4 * n + h4(m, d), 4 * n))));
    let (mut p, mut r) = (p0.clone(), lam.clone());
    for s in s0..=hi_s {
        let d = s - 2 * m;
        if s >= lo_s {
            total = iadd(&total, &term(&p, &r, d));
        }
        p = imul(&p, &qi(s, 2 * (s - m + 1)));
        r = if d + 1 <= big_n { imul(&r, &qi(2 * big_n - 2 * d, 2 * big_n - 1 - d)) } else { zero_iv() };
    }
    let (mut p, mut r) = (p0, lam);
    let stop = lo_s.max(m);
    let mut s = s0 - 1;
    while s >= stop {
        let d = 2 * m - s;
        p = imul(&p, &qi(2 * (s - m + 1), s));
        r = imul(&r, &qi(2 * big_n + d - 1, 2 * big_n + 2 * d));
        total = iadd(&total, &term(&p, &r, -d));
        s -= 1;
    }
    total
}

fn check_means() -> Value {
    let one = one_fp();
    let mut rows = Vec::new();
    for (m, n, old) in PREVIOUS_TABLE {
        let hi_s = 2 * m + 2 * n;
        let mean = mean_interval(n, m, m, hi_s);
        let tail = tail_upper(n, m, hi_s + 1);
        let tail_hi = q(&tail.n, &tail.d).1;
        for x in [&mean.0, &mean.1] {
            let lhs = (x * pow(10, 13) - bi(old) * &one).abs() * pow(10, 8);
            assert!(lhs <= bi(old) * &one, "{m} {n}");
        }
        let th = if tail_hi < BigInt::one() { BigInt::one() } else { tail_hi };
        rows.push(json!({"m": m, "n": n, "mean_lower": sci_str(&mean.0), "tail_upper": sci_str(&th),
            "n2_mean_over_m2p1_lower": fixed_str(&fdiv(&(&mean.0 * bi(n * n)), &bi(m * m + 1)), 4),
            "matches_previous_table": true}));
    }
    for n in [100_000i64, 1_000_000] {
        for m in [1i64, 4, 16] {
            let hi_s = 2 * m + 260;
            let mean = mean_interval(n, m, m, hi_s);
            let tail = tail_upper(n, m, hi_s + 1);
            let tail_hi = q(&tail.n, &tail.d).1;
            assert!(&tail_hi * pow(10, 6) < mean.0);
            assert!((&mean.1 + &tail_hi) * bi(n) * bi(n) <= bi(189 * (m * m + 1)) * &one);
            let th = if tail_hi < BigInt::one() { BigInt::one() } else { tail_hi };
            rows.push(json!({"m": m, "n": n, "mean_lower": sci_str(&mean.0), "tail_upper": sci_str(&th),
                "n2_mean_lower": fixed_str(&(&mean.0 * bi(n) * bi(n)), 4),
                "n2_mean_over_m2p1_lower": fixed_str(&fdiv(&(&mean.0 * bi(n) * bi(n)), &bi(m * m + 1)), 4)}));
        }
    }
    Value::Array(rows)
}

fn root_floor(x: i64, a: u64, b: u64) -> i64 {
    let (mut lo, mut hi) = (0i64, x + 1);
    let target = pow(x, a);
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if pow(mid, b) <= target { lo = mid } else { hi = mid }
    }
    lo
}

fn interval_sweep() -> Value {
    let one = one_fp();
    let mut rows = Vec::new();
    for n in [10_000i64, 100_000, 1_000_000] {
        let mut ms: Vec<i64> = vec![1, 4, 16, 64, 256, isqrt(n as u64) as i64, root_floor(n, 7, 10)];
        ms.sort();
        ms.dedup();
        for m in ms {
            let w = 60 * isqrt(2 * m as u64) as i64 + 200;
            let (lo_s, hi_s) = (m.max(2 * m - w), 2 * m + w);
            let mean = mean_interval(n, m, lo_s, hi_s);
            let tail = tail_upper(n, m, hi_s + 1).add(&lower_tail_upper(n, m, lo_s - 1));
            let tail_hi = q(&tail.n, &tail.d).1;
            let n2 = bi(n) * bi(n);
            let lo = fdiv(&(&mean.0 * &n2), &bi(m * m + 1));
            let hi = cdiv(&((&mean.1 + &tail_hi) * &n2), &bi(m * m + 1));
            assert!(bi(3) * &one < bi(10) * &lo && bi(100) * &hi < bi(45) * &one, "{n} {m}");
            assert!((&hi - &lo) * pow(10, 6) < one, "{n} {m}");
            rows.push(json!({"n": n, "m": m, "window": w,
                "n2_mean_over_m2p1_lower": fixed_str(&lo, 6),
                "n2_mean_over_m2p1_upper_with_tails": fixed_str(&hi, 6)}));
        }
    }
    json!({"rows": rows, "scope": "Rigorous 256-bit intervals; omitted tails bounded exactly"})
}

fn authenticate(root: &Path) -> Value {
    let path = root.join("results").join(PARENT).join("verification.json");
    let rec: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    assert_eq!(rec["status"], "passed");
    let pins = rec["sha256"].as_object().unwrap();
    for (file, digest) in pins {
        assert_eq!(sha(&root.join(file)), digest.as_str().unwrap(), "{PARENT} {file}");
    }
    json!({PARENT: {"files": pins.len(), "record_sha256": sha(&path)}})
}

fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = t.as_secs() as i64;
    let micros = t.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    // Civil-from-days (Howard Hinnant).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}.{micros:06}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

fn pretty(v: &Value) -> String {
    serde_json::to_string_pretty(v).unwrap() + "\n"
}

fn all_checks() -> Value {
    json!({"product_form": check_product_form(), "pointwise": check_pointwise(),
           "moments": check_moments(), "means": check_means(), "sweep": interval_sweep()})
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--checks-only" {
        // Parity mode: write only the finite checks to the given path; no manifest.
        std::fs::write(&args[2], pretty(&all_checks())).unwrap();
        return;
    }
    let root = root();
    let out = root.join("results/record-residue-second-order");
    std::fs::create_dir_all(&out).unwrap();
    let parents = authenticate(&root);
    let checks = all_checks();
    std::fs::write(out.join("finite-checks.json"), pretty(&checks)).unwrap();
    let files = [
        "docs/RECORD-RESIDUE-SECOND-ORDER.md",
        SELF,
        "docs/RECORD-RESIDUE-RESPONSE.md",
        "results/record-residue-second-order/finite-checks.json",
        &format!("results/{PARENT}/verification.json"),
    ];
    let mut hashes = Map::new();
    for f in files {
        hashes.insert(f.to_string(), Value::from(sha(&root.join(f))));
    }
    let summary = json!({
        "exact_product_identities": checks["product_form"]["exact_product_identities"],
        "pointwise_checks": checks["pointwise"]["pointwise_checks"],
        "pointwise_max_ratio_ppm_upper": checks["pointwise"]["max_ratio_to_bound_ppm_upper"],
        "mean_rows": checks["means"].as_array().unwrap().len(),
        "sweep_rows": checks["sweep"]["rows"].as_array().unwrap().len()});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": null, "authenticated_inputs": parents,
        "finite_summary": summary,
        "written_claims": ["Exact product form of the central prefix likelihood (Lemma 1)",
            "Pointwise bound |log R - h/n| <= eps(D) for -m <= D <= N/2 (Lemma 2)",
            "Averaged base remainder E|R-1-h/n| <= 189(m^2+1)/n^2 + 7exp(-n^(delta/4)/24) for m <= n^(1-delta) (Proposition 4)",
            "Uniform O((m^2+1)/n^2) L1 remainder for the signed first-order expansion, m <= n^(1-delta)",
            "Hence o(1/n) remainder for every m=o(n^(1/2))"],
        "external_mixing_used": false,
        "not_kernel_formalized": ["All of the above"],
        "not_proved": ["Control at integer-scale depth m comparable to n",
            "A lower bound on ||Gamma_m||_1 or a relative-error expansion",
            "Control of every exceptional deterministic trajectory",
            "Exclusion of all cycles or divergence"],
        "commands": ["cargo run --release --locked --bin verify-record-residue-second-order"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "conjecture_status": "unresolved"})));
}
