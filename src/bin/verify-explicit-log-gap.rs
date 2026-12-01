//! Exact checks for docs/EXPLICIT-LOG-GAP.md, and with `--cover` the extended Farey replay up
//! to 10^4000.
//!
//! Integers and exact rationals only. The integral argument, its all-index denominator proof
//! and the external prime estimate remain written proofs. This program prints its results and
//! never writes to the repository. It replaced a Python script with the same output; the
//! comparison is recorded in results/explicit-log-gap/rust-parity.json. No Collatz proof.

#[path = "../mask_replay.rs"]
mod mask_replay;

use mask_replay::{catalog, gcd_big, json_integer, pow2, print_report, require};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde::Serialize;
use serde_json::Number;
use std::time::Instant;

const POLYNOMIAL: [i64; 7] = [72, -450, 1153, -1550, 1153, -450, 72];
const CENTERED: [i64; 7] = [4900, -14700, 18301, -12102, 4483, -882, 72];

fn ints(values: &[i64]) -> Vec<BigInt> {
    values.iter().map(|&x| BigInt::from(x)).collect()
}

/// An exact rational number in lowest terms with a positive denominator.
#[derive(Clone, PartialEq, Eq)]
struct Q {
    n: BigInt,
    d: BigInt,
}

impl Q {
    fn new(n: BigInt, d: BigInt) -> Q {
        assert!(!d.is_zero(), "zero denominator");
        let (n, d) = if d.is_negative() { (-n, -d) } else { (n, d) };
        let g = BigInt::from(gcd_big(n.magnitude().clone(), d.magnitude().clone()));
        Q { n: n / &g, d: d / g }
    }

    fn int(value: i64) -> Q {
        Q { n: BigInt::from(value), d: BigInt::one() }
    }

    fn frac(n: i64, d: i64) -> Q {
        Q::new(BigInt::from(n), BigInt::from(d))
    }

    fn add(&self, other: &Q) -> Q {
        Q::new(&self.n * &other.d + &other.n * &self.d, &self.d * &other.d)
    }

    fn sub(&self, other: &Q) -> Q {
        Q::new(&self.n * &other.d - &other.n * &self.d, &self.d * &other.d)
    }

    fn mul(&self, other: &Q) -> Q {
        Q::new(&self.n * &other.n, &self.d * &other.d)
    }

    fn div(&self, other: &Q) -> Q {
        Q::new(&self.n * &other.d, &self.d * &other.n)
    }

    /// The power with an integer exponent of either sign.
    fn powi(&self, exponent: i64) -> Q {
        let e = u32::try_from(exponent.unsigned_abs()).expect("exponent fits u32");
        if exponent >= 0 {
            Q { n: self.n.pow(e), d: self.d.pow(e) }
        } else {
            Q::new(self.d.pow(e), self.n.pow(e))
        }
    }

    fn less_than(&self, other: &Q) -> bool {
        &self.n * &other.d < &other.n * &self.d
    }

    fn is_positive(&self) -> bool {
        self.n.is_positive()
    }
}

fn comb(n: u64, k: u64) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut value = BigUint::one();
    for i in 0..k {
        value = value * (n - i) / (i + 1);
    }
    BigInt::from(value)
}

fn multiply(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    let mut out = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

fn power(p: &[BigInt], n: usize) -> Vec<BigInt> {
    let mut out = vec![BigInt::one()];
    for _ in 0..n {
        out = multiply(&out, p);
    }
    out
}

/// The Bernstein coefficients on `[a, b]` of the cubic with coefficients `p`.
fn bernstein(p: &[BigInt], a: &Q, b: &Q) -> Vec<Q> {
    let width = b.sub(a);
    let coefficients: Vec<Q> = (0..4_u64)
        .map(|k| {
            let mut sum = Q::int(0);
            for j in k..4 {
                let term = Q { n: &p[j as usize] * comb(j, k), d: BigInt::one() }
                    .mul(&a.powi((j - k) as i64))
                    .mul(&width.powi(k as i64));
                sum = sum.add(&term);
            }
            sum
        })
        .collect();
    (0..4_u64)
        .map(|i| {
            let mut sum = Q::int(0);
            for k in 0..=i {
                sum = sum.add(&coefficients[k as usize].mul(&Q::new(comb(i, k), comb(3, k))));
            }
            sum
        })
        .collect()
}

/// Floors each term of the series for `log((q+p)/(q-p))`, scaled by `2^bits`, and checks that
/// the scaled tail is below one.
fn dyadic_log(p: u64, q: u64, bits: usize, terms: usize) -> BigUint {
    require(0 < p && p < q, "valid logarithm series argument");
    let scaled_two = pow2(bits + 1);
    let (mut pn, mut qn) = (BigUint::from(p), BigUint::from(q));
    let mut total = BigUint::zero();
    for j in 0..terms {
        total += &scaled_two * &pn / (&qn * (2 * j + 1));
        pn *= p * p;
        qn *= q * q;
    }
    let exponent = |e: usize| u32::try_from(e).expect("exponent fits u32");
    require(
        scaled_two * BigUint::from(p).pow(exponent(2 * terms + 1))
            < BigUint::from(q).pow(exponent(2 * terms - 1)) * (q * q - p * p) * (2 * terms + 1),
        "scaled logarithm tail below one",
    );
    total
}

fn dyadic_log_default(p: u64, q: u64) -> BigInt {
    BigInt::from(dyadic_log(p, q, 128, 64))
}

#[derive(Serialize)]
struct Constants {
    bernstein_intervals: usize,
    logarithm_bits: usize,
    logarithm_terms: usize,
    seed_divisibilities: usize,
    coefficient_bound: &'static str,
}

fn divisible(value: &BigInt, modulus: &BigInt) -> bool {
    (value % modulus).is_zero()
}

fn big(value: i64) -> BigInt {
    BigInt::from(value)
}

fn check_constants() -> Constants {
    let square = ints(&[1500625, -2450, 1, 0]);
    let numerator = ints(&[0, 1225, -74, 1]);
    let combine = |f: &dyn Fn(&BigInt, &BigInt) -> BigInt| -> Vec<BigInt> {
        square.iter().zip(&numerator).map(|(x, y)| f(x, y)).collect()
    };
    let inputs: Vec<(Vec<BigInt>, Vec<Q>)> = vec![
        (
            combine(&|x, y| x * 159 - y * 40000),
            [0, 400, 600, 650, 675, 700, 800, 1600].iter().map(|&x| Q::frac(x, 64)).collect(),
        ),
        (
            combine(&|x, y| x * 389 + y * 100000),
            [50, 74, 77, 80, 86, 98].iter().map(|&x| Q::frac(x, 2)).collect(),
        ),
        (combine(&|x, y| y * 100000 - x * 397), vec![Q::frac(4225, 400), Q::frac(4356, 400)]),
    ];
    let mut intervals = 0;
    for (p, endpoints) in &inputs {
        for pair in endpoints.windows(2) {
            let (a, b) = (&pair[0], &pair[1]);
            require(
                a.less_than(b) && bernstein(p, a, b).iter().all(Q::is_positive),
                "strictly positive cubic Bernstein coefficients",
            );
            intervals += 1;
        }
    }
    require(
        big(6 * 24500) * big(389).pow(300) < big(588) * big(397).pow(300),
        "tail integral is less than one sixth of the first",
    );

    let mut p = vec![BigInt::one()];
    for factor in [[-1, 1], [-1, 1], [-3, 2], [-2, 3], [-4, 3], [-3, 4]] {
        p = multiply(&p, &ints(&factor));
    }
    let reversed: Vec<BigInt> = p.iter().rev().cloned().collect();
    require(p == ints(&POLYNOMIAL) && p == reversed, "reciprocal numerator");
    let mut c = vec![BigInt::one()];
    for factor in [[-2, 1], [-2, 1], [-5, 2], [-5, 3], [-7, 3], [-7, 4]] {
        c = multiply(&c, &ints(&factor));
    }
    require(c == ints(&CENTERED), "numerator at the other pole");
    let mut seed_divisibilities = 0;
    for (prime, e, v) in [(2_i64, 2_u32, 3_u32), (2, 1, 2), (3, 1, 2)] {
        require(
            p.iter().enumerate().all(|(j, a)| divisible(&(big(prime).pow(e * j as u32) * a), &big(prime).pow(v))),
            "origin seed divisibility",
        );
        seed_divisibilities += 1;
    }
    for prime in [2_i64, 5, 7] {
        require(
            c.iter().enumerate().all(|(j, a)| divisible(&(big(prime).pow(j as u32) * a), &big(prime).pow(2))),
            "other-pole seed divisibility",
        );
        seed_divisibilities += 1;
    }
    let g2: BigInt = (0..3_i64).map(|j| &p[j as usize] * (if j % 2 == 0 { 1 } else { -1 }) * (3 - j)).sum();
    require(g2 == big(2269), "positive-series coefficient of degree two");
    let r = Q::frac(5, 19);
    let one = Q::int(1);
    let rr = r.mul(&r);
    let first = Q::int(6).add(&Q::int(13).mul(&r)).add(&Q::int(6).mul(&rr));
    let second = Q::int(12).add(&Q::int(25).mul(&r)).add(&Q::int(12).mul(&rr));
    let coefficient_bound = one.add(&r).powi(2).mul(&first).mul(&second).div(&one.sub(&r).powi(2)).div(&rr);
    let expected = Q::frac(73122192, 9025);
    require(coefficient_bound == expected && expected.less_than(&Q::int(8103)), "uniform logarithm-coefficient bound");

    let scale = BigInt::one() << 128;
    let two = dyadic_log_default(1, 3);
    let a = dyadic_log_default(4007, 12199); // log(8103/4096)
    let b = dyadic_log_default(307, 943); // log(625/318)
    let c = dyadic_log_default(1, 9); // log(5/4)
    let two_upper: BigInt = &two + big(65);
    let sigma_upper: BigInt = (&two_upper * big(13) + &a + big(65)) * big(250) + &scale * big(509);
    let tau_lower: BigInt = (&two * big(6) + &b) * big(250) - &scale * big(509);
    let tau_upper: BigInt = (&two_upper * big(6) + &b + big(65)) * big(250) - &scale * big(509);
    require(tau_lower.is_positive() && tau_upper < &scale * big(700), "zero < tau < 14/5");
    require(sigma_upper < &scale * big(3000), "sigma < twelve");
    require(&sigma_upper * big(125) < &tau_lower * big(524), "sigma/tau < 524/125");
    require(two_upper < scale, "log two < one");
    require(scale < &two * big(2), "log two > one half");
    require((&two * big(3) + &c) * big(4) > &scale * big(9), "log ten > 9/4");
    require(14262 < 180 * 80 && 101624000 + 14262 < 101800000, "prime-estimate constants");
    require(
        80_i64.pow(2) == 6400 && 4000 * 9 == 4 * 9000 && 14 * 3200 < 5 * 9000,
        "least even approximation index is above 3200",
    );
    require(6524 < 9000, "N^(-21/5) absorbs the fixed constant");
    require(19 * 26 == 500 - 6, "strict catalog exponent gap");
    require(
        big(2304 * 12000) < (BigInt::one() << 121) && 121 * 250 < 3 * 12000 && 500 < 3 * 12000,
        "catalog cutoff and positive logarithmic derivative",
    );
    require(big(10).pow(4000) < (BigInt::one() << 16384), "explicit height cutoff precedes density cutoff");
    require(intervals == 13 && seed_divisibilities == 6, "the counts that the report names");
    Constants {
        bernstein_intervals: 13,
        logarithm_bits: 128,
        logarithm_terms: 64,
        seed_divisibilities: 6,
        coefficient_bound: "73122192/9025 < 8103",
    }
}

#[derive(Serialize)]
struct SmallIndices {
    first_index: usize,
    last_index: usize,
    scope: &'static str,
}

fn sign(exponent: usize) -> i64 {
    if exponent % 2 == 0 { 1 } else { -1 }
}

/// Sanity checks only; the all-index proof is in the written note.
fn check_small_indices() -> SmallIndices {
    for n in 1..=16_usize {
        let (p, c) = (power(&ints(&POLYNOMIAL), n), power(&ints(&CENTERED), n));
        let a: Vec<BigInt> = (0..=2 * n)
            .map(|j| (0..=j).map(|i| &p[i] * sign(j - i) * comb((2 * n + j - i - 1) as u64, (j - i) as u64)).sum())
            .collect();
        let b: Vec<BigInt> = (0..2 * n)
            .map(|j| -(0..=j).map(|i| &c[i] * comb((2 * n + j - i) as u64, (j - i) as u64)).sum::<BigInt>())
            .collect();
        require(b[b.len() - 1].is_zero(), "zero logarithmic residue at minus one");
        let common: Vec<BigInt> = (0..=2 * n).map(|i| comb(2 * n as u64, i as u64)).collect();
        let mut reconstructed = multiply(&a, &common);
        let mut shifted = vec![BigInt::zero(); 2 * n + 1];
        shifted.extend(common.iter().cloned());
        let reversed: Vec<BigInt> = a[..a.len() - 1].iter().rev().cloned().collect();
        let polynomial_part = multiply(&shifted, &reversed);
        require(polynomial_part.len() >= reconstructed.len(), "length of the polynomial part");
        reconstructed.resize(polynomial_part.len(), BigInt::zero());
        for (x, y) in reconstructed.iter_mut().zip(&polynomial_part) {
            *x += y;
        }
        for (j, bj) in b.iter().enumerate() {
            for i in 0..=j {
                reconstructed[2 * n + 1 + i] += bj * comb(j as u64, i as u64);
            }
        }
        require(reconstructed == p, "complete partial-fraction identity");
        for (prime, e, v) in [(2_i64, 2_usize, 3_usize), (2, 1, 2), (3, 1, 2)] {
            require(
                a.iter().enumerate().all(|(j, x)| divisible(&(big(prime).pow((e * j) as u32) * x), &big(prime).pow((n * v) as u32))),
                "weighted origin coefficients",
            );
        }
        for prime in [2_i64, 5, 7] {
            require(
                b.iter().enumerate().all(|(j, x)| divisible(&(big(prime).pow(j as u32) * x), &big(prime).pow((2 * n) as u32))),
                "weighted other-pole coefficients",
            );
        }
        let m = 2 * n as i64;
        let rational_part = |z: &Q| -> Q {
            let mut total = Q::int(0);
            for j in 0..m {
                let factor = Q::new(a[j as usize].clone(), big(m - j));
                total = total.add(&factor.mul(&z.powi(m - j).sub(&z.powi(j - m))));
            }
            let z1 = z.add(&Q::int(1));
            for j in 0..m - 1 {
                let factor = Q::new(b[j as usize].clone(), big(j - m + 1));
                total = total.add(&factor.mul(&z1.powi(j - m + 1).sub(&Q::int(2).powi(j - m + 1))));
            }
            total
        };
        let mut lcm = BigUint::one();
        for i in 1..=2 * n {
            let i = BigUint::from(i);
            let g = gcd_big(lcm.clone(), i.clone());
            lcm = lcm * i / g;
        }
        let q = Q { n: BigInt::from(pow2(n) * lcm), d: BigInt::one() };
        require(
            [Q::frac(4, 3), Q::frac(3, 2)].iter().all(|z| q.mul(&rational_part(z)).d.is_one()),
            "endpoint denominator clearance",
        );
    }
    SmallIndices { first_index: 1, last_index: 16, scope: "Finite sanity checks; not the all-index integrality proof." }
}

/// Repairs a logarithmic estimate; acceptance never trusts the estimate.
fn candidate_window(start: &BigUint) -> usize {
    let bits = start.bits();
    let bits_of_bits = u64::from(u64::BITS - bits.leading_zeros());
    let estimate = bits as i64 - bits_of_bits as i64 - 5;
    let mut m = if estimate > 0 { (80 * estimate / 21) as usize } else { 0 };
    while m > 0 && &catalog(m) >= start {
        m -= 1;
    }
    while &catalog(m + 1) < start {
        m += 1;
    }
    m
}

#[derive(Serialize)]
struct ExtendedCover {
    first: &'static str,
    last_inclusive: &'static str,
    dyadic_bits: usize,
    series_terms: usize,
    common_cf_terms: usize,
    terms_consumed: usize,
    accepted_rows: usize,
    skipped: usize,
    first_window: Option<usize>,
    last_window: Option<usize>,
    minimum_gap_margin_floor: Number,
}

fn reduced(n: BigUint, d: BigUint) -> (BigUint, BigUint) {
    let g = gcd_big(n.clone(), d.clone());
    (n / &g, d / g)
}

fn extended_cover() -> ExtendedCover {
    let (bits, terms) = (32768_usize, 16384_usize);
    let first = BigUint::one() << 21;
    let stop = BigUint::from(10_u8).pow(4000) + 1_u8;
    let (two, three) = (dyadic_log(1, 3, bits, terms), dyadic_log(1, 2, bits, terms));
    let (lower_n, lower_d) = reduced(two.clone(), &three + (terms + 1));
    let (upper_n, upper_d) = reduced(two + (terms + 1), three);
    require(!lower_n.is_zero() && &lower_n * &upper_d < &upper_n * &lower_d, "positive ordered ratio enclosure");
    // Reciprocal subtraction keeps the fractions reduced, so the repeated normalisation of the
    // fractions is unnecessary. The proposed brackets are still checked independently below.
    let (mut ln, mut ld, mut un, mut ud) = (lower_n.clone(), lower_d.clone(), upper_n.clone(), upper_d.clone());
    let mut coefficients: Vec<BigUint> = Vec::new();
    loop {
        let q = &ln / &ld;
        if q != &un / &ud {
            break;
        }
        require(ln > &q * &ld && un > &q * &ud, "positive continued-fraction remainders");
        let lower_remainder = &ln - &q * &ld;
        let upper_remainder = &un - &q * &ud;
        coefficients.push(q);
        (ln, ld, un, ud) = (ud, upper_remainder, ld, lower_remainder);
        require(coefficients.len() <= 20000, "continued-fraction work bound");
    }
    require(coefficients[0].is_zero(), "first continued-fraction coefficient");
    let (mut a, mut b, mut c, mut d) = (BigUint::zero(), BigUint::one(), BigUint::one(), BigUint::zero());
    let mut start = first;
    let (mut rows, mut skipped, mut last_index) = (0, 0, 0);
    let mut minimum_margin: Option<(BigUint, BigUint)> = None;
    let (mut first_window, mut last_window) = (None, None);
    for (index, q) in coefficients[1..].iter().enumerate() {
        last_index = index;
        if index % 2 == 0 {
            c += q * &a;
            d += q * &b;
        } else {
            a += q * &c;
            b += q * &d;
        }
        let sum = &b + &d;
        let end = (&stop).min(&sum).clone();
        if end <= start {
            skipped += 1;
            continue;
        }
        let m = candidate_window(&start);
        require(catalog(m) < start && !b.is_zero() && !d.is_zero(), "admissible catalog");
        require(&b * &c == &a * &d + 1_u8, "Farey determinant");
        require(&upper_n * &d < &c * &upper_d, "upper enclosure");
        let (left, right) = (&lower_n * &b, &a * &lower_d);
        require(left > right, "positive lower separation");
        let margin = ((left - right) << m, &lower_d * &b * 4_u8);
        require(margin.0 > margin.1 && start < end && end <= sum, "excluded denominator interval");
        first_window.get_or_insert(m);
        last_window = Some(m);
        if minimum_margin.as_ref().is_none_or(|least| &margin.0 * &least.1 < &least.0 * &margin.1) {
            minimum_margin = Some(margin);
        }
        rows += 1;
        start = end;
        if start == stop {
            break;
        }
    }
    require(start == stop, "complete extended cover");
    let (least_n, least_d) = minimum_margin.expect("nonempty cover");
    ExtendedCover {
        first: "2^21",
        last_inclusive: "10^4000",
        dyadic_bits: bits,
        series_terms: terms,
        common_cf_terms: coefficients.len(),
        terms_consumed: last_index + 2,
        accepted_rows: rows,
        skipped,
        first_window,
        last_window,
        minimum_gap_margin_floor: json_integer(&(least_n / least_d)),
    }
}

#[derive(Serialize)]
struct Report {
    constants: Constants,
    small_index_sanity: SmallIndices,
    #[serde(skip_serializing_if = "Option::is_none")]
    extended_cover: Option<ExtendedCover>,
    all_exact_checks_passed: bool,
    seconds: f64,
    scope: &'static str,
}

fn main() {
    let mut cover = false;
    for argument in std::env::args().skip(1) {
        match argument.as_str() {
            "--cover" => cover = true,
            "-h" | "--help" => {
                println!("usage: verify-explicit-log-gap [-h] [--cover]\n\nExact checks for docs/EXPLICIT-LOG-GAP.md; optional extended Farey replay.\n\noptions:\n  -h, --help  show this help message and exit\n  --cover     also replay the cover to 10^4000");
                return;
            }
            other => {
                eprintln!("usage: verify-explicit-log-gap [-h] [--cover]\nverify-explicit-log-gap: error: unrecognized arguments: {other}");
                std::process::exit(2);
            }
        }
    }
    let tick = Instant::now();
    let constants = check_constants();
    let small_index_sanity = check_small_indices();
    let extended_cover = cover.then(extended_cover);
    print_report(&Report {
        constants,
        small_index_sanity,
        extended_cover,
        all_exact_checks_passed: true,
        seconds: tick.elapsed().as_secs_f64(),
        scope: "Finite exact arithmetic; the all-index integral and cycle arguments are written.",
    });
}
