//! Integer replay of the gap catalog and Farey cover in
//! docs/STRICT-FOLDED-CONVEXITY.md. The real bounds are written.
//! This binary writes no files and makes no use of floating point.
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

const BITS: usize = 32768;
const TERMS: usize = BITS / 2;
const LAST_BIT: usize = 16000;

fn bit(n: usize) -> BigUint {
    BigUint::one() << n
}

// Compute the same floor sum as in Lean, by division of each
// preceding truncated power. For positive integral a,b,
// floor(floor(x/a)/b) = floor(x/(ab)).
fn floor_log(q: u32) -> BigUint {
    assert!(q == 2 || q == 3);
    let mut power = bit(BITS + 1) / q;
    let mut total = BigUint::zero();
    for j in 0..TERMS {
        total += &power / (2 * j + 1);
        power /= q * q;
    }
    assert!(
        bit(BITS + 1)
            < BigUint::from(q).pow((2 * TERMS - 1) as u32) * (q * q - 1) * (2 * TERMS + 1)
    );
    total
}

struct Logs {
    two: BigUint,
    three: BigUint,
    two_hi: BigUint,
    three_hi: BigUint,
}
impl Logs {
    fn new() -> Self {
        let two = floor_log(3);
        let three = floor_log(2);
        Self {
            two_hi: &two + (TERMS + 1),
            three_hi: &three + (TERMS + 1),
            two,
            three,
        }
    }
}

// From one length-L stretch of the past. Pair a clock 1 with the
// following position. Its possible differences omit the two reversals.
fn catalog(l: usize) -> BigUint {
    assert!(l > 0);
    let pairs = 127 * (l - 1) / 306;
    BigUint::from(7u32).pow(pairs as u32) * BigUint::from(3u32).pow((l - 2 * pairs) as u32)
}

struct Row {
    a: BigUint,
    b: BigUint,
    c: BigUint,
    d: BigUint,
}

impl Row {
    fn first() -> Self {
        Self {
            a: BigUint::one(),
            b: BigUint::from(2u32),
            c: BigUint::one(),
            d: BigUint::one(),
        }
    }
    fn margins(&self, z: &Logs) -> (BigUint, BigUint) {
        let Self { a, b, c, d } = self;
        assert!(
            a > &BigUint::zero()
                && b > &BigUint::zero()
                && c > &BigUint::zero()
                && d > &BigUint::zero()
        );
        assert_eq!(b * c, a * d + 1u32);
        let left = b * &z.two - a * &z.three_hi;
        let right = c * &z.three - d * &z.two_hi;
        assert!(!left.is_zero() && !right.is_zero());
        (left, right)
    }

    fn advance(&mut self, z: &Logs, left: &BigUint, right: &BigUint) {
        // Tighten the upper endpoint fully. On the other side avoid
        // proposing a much larger numerator than the interval start.
        let Self { a, b, c, d } = self;
        if left > right {
            let q = left / (&*c * &z.three_hi - &*d * &z.two);
            let cap = if a.bits() <= 256 {
                BigUint::one()
            } else {
                (&*a / &*c).max(BigUint::one())
            };
            let u = q.min(cap);
            assert!(!u.is_zero());
            *a += &u * &*c;
            *b += &u * &*d;
        } else {
            let u = right / (&*b * &z.two_hi - &*a * &z.three);
            assert!(!u.is_zero());
            *c += &u * &*a;
            *d += &u * &*b;
        }
    }
}

/// An integer upper bound in parts per million for the ratio of the
/// allowed gap count to the first odd period covered by a row.
fn cost_ppm(s: &BigUint, n: &BigUint, h: &BigUint, l: usize) -> u64 {
    let r = h * s * BigUint::from(3u32).pow(l as u32);
    let a = &r * (l + 1);
    let numerator = (&a + catalog(l) * (&a + 2u32 * n)) * 1_000_000u32;
    let den = r * s;
    ((numerator + &den - 1u32) / &den)
        .to_u64()
        .unwrap_or(u64::MAX)
}

fn choose(s: &BigUint, n: &BigUint, h: &BigUint) -> (usize, u64) {
    let t = s.bits() as usize - 1;
    if t >= 256 {
        let l = 2 * t / 3;
        (l, cost_ppm(s, n, h, l))
    } else {
        (1..=t)
            .map(|l| (l, cost_ppm(s, n, h, l)))
            .min_by_key(|v| v.1)
            .unwrap()
    }
}

#[derive(Debug)]
struct Report {
    floor_rows: usize,
    gap_rows: usize,
    tightest_ppm: u64,
    tightest_start: BigUint,
    tightest_length: usize,
    max_l: usize,
    last_bits: u64,
}

fn verify(last: usize) -> Report {
    let logs = Logs::new();
    let stop = bit(last);
    let mut s = BigUint::one();
    let mut row = Row::first();
    let mut rep = Report {
        floor_rows: 0,
        gap_rows: 0,
        tightest_ppm: 0,
        tightest_start: BigUint::zero(),
        tightest_length: 0,
        max_l: 0,
        last_bits: 0,
    };
    loop {
        let (left, right) = row.margins(&logs);
        let n = &row.a << BITS;
        let h = 3u32 * &left;
        let end = &row.a + &row.c;
        assert!(s < end);
        if n <= &h << 71 {
            rep.floor_rows += 1;
        } else {
            let (l, ppm) = choose(&s, &n, &h);
            assert!(
                ppm < 1_000_000,
                "failed at start {s}, a={}, L={l}, ppm={ppm}",
                row.a
            );
            rep.gap_rows += 1;
            rep.max_l = rep.max_l.max(l);
            if ppm > rep.tightest_ppm {
                rep.tightest_ppm = ppm;
                rep.tightest_length = l;
                rep.tightest_start = s;
            }
        }
        if end > stop {
            rep.last_bits = (&end - 1u32).bits();
            return rep;
        }
        s = end;
        row.advance(&logs, &left, &right);
    }
}

fn main() {
    let r = verify(LAST_BIT);
    println!("All 1 <= k <= 2^{LAST_BIT} covered");
    println!("{r:#?}");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn difference_pairs() {
        let pairs = [(1, 1), (1, 2), (2, 2)];
        let mut marks = BTreeSet::new();
        for (a, b) in pairs {
            for (c, d) in pairs {
                marks.insert((a - c, b - d));
            }
        }
        assert_eq!(marks.len(), 7);
        assert!(!marks.contains(&(1, -1)) && !marks.contains(&(-1, 1)));
    }

    #[test]
    fn clock_partitions() {
        for (k, n) in [(12usize, 19usize), (306, 485), (665, 1054), (971, 1539)] {
            assert!(306 * n <= 485 * k && 2 * n > 3 * k);
            for l in 1..=40 {
                let mut distinct = BTreeSet::new();
                let mut transitions = 0;
                let mut last = Vec::new();
                for j in 0..k {
                    let mut r = j;
                    let past: Vec<_> = (0..l)
                        .map(|_| {
                            r = (r + 2 * k - n) % k;
                            (r + n) / k
                        })
                        .collect();
                    assert!(past.windows(2).all(|v| v != [1, 1]));
                    let count = past[1..].iter().filter(|&&b| b == 1).count();
                    assert!(count >= 127 * (l - 1) / 306);
                    transitions += usize::from(past != last);
                    distinct.insert(past.clone());
                    last = past;
                }
                assert_eq!(distinct.len(), transitions);
                assert!(transitions <= l + 1);
            }
        }
    }
    #[test]
    fn tight_catalog() {
        assert_eq!(catalog(18), BigUint::from(7u32).pow(7) * 81u32);
        assert_eq!(catalog(1), BigUint::from(3u32));
    }
    #[test]
    fn complete_cover() {
        let r = verify(LAST_BIT);
        assert!(r.last_bits > LAST_BIT as u64);
        assert_eq!((r.floor_rows, r.gap_rows), (54, 16925));
        assert_eq!((r.tightest_ppm, r.tightest_length), (937997, 18));
        assert_eq!(r.tightest_start, BigUint::from(137528045312u64));
        assert_eq!(r.max_l, 10666);
    }
}
