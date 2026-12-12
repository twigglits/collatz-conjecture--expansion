//! Exact checks for docs/THREE-BLOCK-SURVIVORS.md.
//! No sampling, floating point or claims of an effective subspace theorem.
use num_bigint::BigUint;
use std::collections::BTreeMap;

const MAX_L: u32 = 12;
fn big(x: u64) -> BigUint {
    BigUint::from(x)
}

// Clear the powers of the denominators in the exponent comparison.
fn constants() {
    let m = big(1_000_000);
    assert!(big(3).pow(3937) < big(2).pow(6240));
    assert!(big(4).pow(8) * m.pow(7) < big(3).pow(7) * big(1_625_352).pow(7));
    assert!(big(4).pow(8) * m.pow(7) < big(3).pow(6) * big(1_901_549).pow(7));
    assert!(big(1_041_788).pow(260) * big(3).pow(37) < m.pow(260) * big(4).pow(37));
    let lhs = big(2_625_352).pow(7) * big(2_901_549).pow(7) * big(7).pow(8) * big(3).pow(7);
    let rhs = big(2).pow(24) * big(4).pow(15) * big(1_041_788) * m.pow(13);
    assert!(big(10_001) * lhs < big(10_000) * rhs);
    assert!(big(2) * big(10_000).pow(8192) < big(10_001).pow(8192));
    assert!(big(4).pow(100) < big(3).pow(127));
    let (mut u, mut v) = (0u128, 1u128);
    for _ in 0..9 {
        assert!(
            937493 * v * 80000 + 520000 * (140000 * u + v)
                < 937500 * v * 80000 + 937493 * u * 80000
        );
        (u, v) = (220000 * u + v, 80000 * v);
        // The recurrence has a denominator of just 4 at each later step.
        if v > 80000 {
            u /= 20000;
            v /= 20000;
        }
    }
    assert!(16 * u > v);
}

// Independent ordinary trajectory, bits in increasing time order.
fn orbit(mut x: u64, n: u32) -> (u64, u64) {
    let mut word = 0;
    for i in 0..n {
        if x & 1 == 1 {
            word |= 1 << i;
            x = 3 * x + 1;
        }
        x >>= 1;
    }
    (word, x)
}

fn survives(mut w: u64, n: u32, mut pow: u64, mut den: u64) -> bool {
    for _ in 0..n {
        if w & 1 == 1 {
            pow *= 3;
        }
        den *= 2;
        if pow <= den {
            return false;
        }
        w >>= 1;
    }
    true
}

fn offset(word: u64, l: u32) -> u64 {
    let mut c = 0;
    for i in 0..l {
        if (word >> i) & 1 == 1 {
            c = 3 * c + (1 << i);
        }
    }
    c
}

// Solve c + p*x == 0 mod 2^bits by lifting, choosing the low representative.
fn lift(c: u64, p: u64, bits: u32) -> u64 {
    assert_eq!(p & 1, 1);
    let mut x = 0u64;
    for i in 0..bits {
        if c.wrapping_add(p.wrapping_mul(x)) & (1 << i) != 0 {
            x |= 1 << i;
        }
    }
    assert_eq!((c as u128 + p as u128 * x as u128) % (1u128 << bits), 0);
    x
}

#[derive(Debug)]
struct Entry {
    word: u64,
    chunk: u64,
    lower: u64,
    c: u64,
}

// Group the first or second block at fixed earlier weight.
fn blocks(l: u32, first: bool, a: u32) -> BTreeMap<u32, Vec<Entry>> {
    let m = 1 << l;
    let past = if first { 1 } else { m };
    let mut groups: BTreeMap<u32, Vec<Entry>> = BTreeMap::new();
    for word in 0..m {
        if !survives(word, l, 3u64.pow(a), past) {
            continue;
        }
        let k = word.count_ones();
        let c = offset(word, l);
        let p = 3u64.pow(a + k);
        assert!(c * 3 * past <= k as u64 * p);
        let x = lift(c, p, if first { 3 * l } else { 2 * l }) * past;
        groups.entry(k).or_default().push(Entry {
            word,
            chunk: x / (m * m),
            lower: x % (m * m),
            c,
        });
    }
    groups
}

#[derive(Debug, Default)]
struct Stats {
    pairs: u64,
    survivors: u64,
    carry: u64,
    weights: u64,
    same_chunk: u64,
    min_gap: Option<u64>,
}

fn max_fibre(g: &[Entry], s: &mut Stats) -> u64 {
    let mut bins: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for e in g {
        bins.entry(e.chunk).or_default().push(e.c);
    }
    let mut max = 0;
    for v in bins.values_mut() {
        max = max.max(v.len());
        v.sort_unstable();
        for z in v.windows(2) {
            let diff = z[1] - z[0];
            assert!(diff > 0);
            s.min_gap = Some(s.min_gap.map_or(diff, |d| d.min(diff)));
            s.same_chunk += 1;
        }
    }
    max as u64
}

// The integer form of the tensor inequality, including the maximum
// multiplicities used when bounding the two l^(8/7) norms.
fn check_matrix(l: u32, sum: u64, pairs: u64, fibres: u64) {
    let lhs = big(sum).pow(8) << (6 * l);
    let rhs = big(7).pow(8 * l) * big(pairs).pow(7) * fibres;
    assert!(lhs <= rhs);
}

fn replay(l: u32, h: u64) -> Stats {
    assert!((1..=MAX_L).contains(&l));
    let m = 1u64 << l;
    assert!(h < m);
    let m2 = m * m;
    let mut seen = vec![false; m2 as usize];
    let mut s = Stats::default();
    for (a, aa) in blocks(l, true, 0) {
        let fa = max_fibre(&aa, &mut s);
        for (b, bb) in blocks(l, false, a) {
            let fb = max_fibre(&bb, &mut s);
            let p = 3u64.pow(a + b);
            let mut sums = [0u64; 2];
            for x in &aa {
                for y in &bb {
                    s.pairs += 1;
                    let low = x.lower + y.lower;
                    let src = low % m2;
                    let n = h * m2 + src;
                    assert!(!seen[src as usize]);
                    seen[src as usize] = true;
                    let carry = low / m2;
                    s.carry += carry;
                    let (actual, z) = orbit(n, 2 * l);
                    assert_eq!(actual, x.word | (y.word << l));
                    for i in 0..=1 {
                        let rem = (h + 3 * m - x.chunk - y.chunk - i) % m;
                        let state = p * rem % m;
                        let d = orbit(state, l).0;
                        let j = d.count_ones();
                        sums[i as usize] += 4u64.pow(j) * 3u64.pow(l - j);
                        if i == carry {
                            assert_eq!(state, z % m);
                            assert_eq!(lift(offset(d, l), p * 3u64.pow(j), l), rem);
                            if survives(d, l, p, m2) {
                                s.survivors += 1;
                            }
                        }
                    }
                }
            }
            for sum in sums {
                check_matrix(l, sum, (aa.len() * bb.len()) as u64, fa * fb);
                s.weights += 1;
            }
        }
    }
    // Check completeness and the full survivor count without block inverses.
    let mut direct = 0;
    for (src, hit) in seen.into_iter().enumerate() {
        let word = orbit(h * m2 + src as u64, 3 * l).0;
        assert_eq!(survives(word, 2 * l, 1, 1), hit);
        if survives(word, 3 * l, 1, 1) {
            direct += 1;
        }
    }
    assert_eq!(direct, s.survivors);
    s
}

fn main() {
    constants();
    println!("L high first_two all_three carry_one norm_tests min_gap");
    for l in 1..=MAX_L {
        let m = 1 << l;
        let mut levels = vec![0, m / 3, m - 1];
        levels.dedup();
        for h in levels {
            let s = replay(l, h);
            println!(
                "{l} {h} {} {} {} {} {:?}",
                s.pairs, s.survivors, s.carry, s.weights, s.min_gap
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn margin() {
        constants();
    }
    #[test]
    fn merged_records() {
        // Use every pair of words, dropping all prefix tests. Check
        // that the record and the carry retain the actual first image.
        let mut merged = 0;
        for l in 1..=9 {
            let m = 1u64 << l;
            let mut table = BTreeMap::new();
            for n in 0..m * m {
                let (a, im) = orbit(n, l);
                let b = orbit(im, l).0;
                let p = 3u64.pow(a.count_ones());
                let c = offset(a, l);
                let u = lift(c, p, 3 * l);
                let v = lift(offset(b, l), p * 3u64.pow(b.count_ones()), 2 * l);
                let carry = (u % (m * m) + m * (v % m)) / (m * m);
                let key = (p, u / (m * m), (p * u + c) / (m * m * m), b, carry);
                if let Some(old) = table.insert(key, im) {
                    assert_eq!(old, im);
                    merged += 1;
                }
            }
        }
        assert!(merged > 0);
    }
    #[test]
    fn all_translations() {
        for l in 1..=6 {
            let mut n = 0;
            for h in 0..1u64 << l {
                n += replay(l, h).survivors;
            }
            let total = (0..1u64 << (3 * l))
                .filter(|&w| survives(w, 3 * l, 1, 1))
                .count();
            assert_eq!(n, total as u64);
        }
    }
    #[test]
    fn complete_words() {
        for l in 1..=15 {
            for w in 0..1u64 << l {
                let c = offset(w, l);
                let p = 3u64.pow(w.count_ones());
                let n = lift(c, p, l);
                let (word, y) = orbit(n, l);
                assert_eq!(word, w);
                assert_eq!(y << l, p * n + c);
            }
        }
    }
}
