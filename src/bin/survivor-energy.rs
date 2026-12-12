//! Finite checks for docs/SURVIVOR-ENERGY.md.  No asymptotic threshold
//! from the subspace theorem is assumed in the replay.
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn b(n: u64) -> BigUint {
    BigUint::from(n)
}
fn certificate(q: u32, z: u64, u: u64, c: u64, r: u64, loss: u32) {
    let m = 1_000_000;
    assert!(m < z && 100 * z < 170 * m);
    assert!(3u64 * b(z).pow(q) <= b(u).pow(q));
    for (s, d) in [(z, 2), (u, 4)] {
        assert!(b(m + s).pow(q) + b(s - m).pow(q) <= b(d * c) * b(m).pow(q - 1));
    }
    let lhs = b(2 * c).pow(569) * (b(359).pow(359) * b(210).pow(210) * b(m).pow(359)).pow(q);
    let rhs = b(r).pow(569) * (b(569).pow(569) * b(z).pow(359)).pow(q);
    assert!(lhs < rhs);
    assert!(b(r).pow(1000) < b(m).pow(1000) * b(2).pow(loss));
}

fn constants() {
    certificate(4, 1444600, 1901201, 17876300, 1014630, 21);
    certificate(6, 1556500, 1869259, 139603000, 1006600, 10);
    assert!(b(2).pow(569) < b(3).pow(359));
    assert!(b(3).pow(170) < b(2).pow(270));
    assert!(b(2).pow(271) < b(3).pow(171));
    assert!(b(3).pow(200) < b(2).pow(317));
    assert!(b(3) * b(171 * 7).pow(16) < b(100 * 13).pow(16));
    assert!(
        18u128
            * (694 * 1585u128.pow(2) * 69 * 10u128.pow(8)
                + 8 * 3u128.pow(8) * 100 * 32 * 1000u128.pow(3))
            < 32 * 1000u128.pow(3) * 69 * 10u128.pow(8)
    );
}

// All circular arrays have power-of-two length.
fn conv(a: &[u128], c: &[u128]) -> Vec<u128> {
    let m = a.len();
    assert_eq!(m, c.len());
    let mut out = vec![0; m];
    for (i, &x) in a.iter().enumerate().filter(|&(_, x)| *x > 0) {
        for (j, &y) in c.iter().enumerate() {
            out[(i + j) & (m - 1)] += x * y;
        }
    }
    out
}

fn square(a: &[u128]) -> u128 {
    a.iter().map(|x| x * x).sum()
}
fn energy(a: &[u128], q: u32) -> u128 {
    assert!(q >= 2 && q.is_multiple_of(2));
    let mut f = a.to_vec();
    for _ in 1..(q / 2) {
        f = conv(&f, a);
    }
    square(&f)
}

// Solve u=-c/p modulo a power of two. All arithmetic below is
// restricted to at most 32 bits of precision in this residue.
fn inverse(p: u64, bits: u32) -> u64 {
    assert!(bits <= 32 && p & 1 == 1);
    let mut inv = 1u64;
    for _ in 0..5 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv)));
    }
    let m = 1 << bits;
    assert_eq!(p.wrapping_mul(inv) % m, 1);
    m - inv % m
}

fn digit(c: u64, inv: u64, bits: u32, l: u32) -> usize {
    ((c * inv % (1 << bits)) >> (bits - l)) as usize
}

// Fixed weight and a fixed split at a lowest prefix height.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Cut {
    ones: u32,
    len: u32,
    before: u32,
}
fn data(word: u64, l: u32) -> (u64, Cut) {
    let mut c = 0;
    let mut k = 0;
    let (mut len, mut before) = (0, 0);
    for i in 0..l {
        if word >> i & 1 == 1 {
            c = 3 * c + (1 << i);
            k += 1;
        }
        if (3u64.pow(k) << len) < (3u64.pow(before) << (i + 1)) {
            len = i + 1;
            before = k;
        }
    }
    assert!(3u64.pow(k - before) >= (1 << (l - len)));
    assert!(c <= l as u64 * (1 << len) * 3u64.pow(k - before));
    (
        c,
        Cut {
            ones: k,
            len,
            before,
        },
    )
}

fn bit(q: u32, z: u64) -> BigUint {
    (b(1_000_000 + z).pow(q) + b(z - 1_000_000).pow(q)) / 2u64
}

// Exact signed offset energy through one high bin. Count admissible
// differences directly, then test the biased bit bound at each residue.
fn block_energy(l: u32, q: u32, z: u64, u: u64) -> u64 {
    assert!((1..=9).contains(&l) && q * l <= 54);
    let m = 1usize << l;
    let mut sets: BTreeMap<Cut, Vec<u64>> = BTreeMap::new();
    for w in 0..m as u64 {
        let (c, cut) = data(w, l);
        sets.entry(cut).or_default().push(c);
    }
    let mut tests = 0;
    for (cut, cs) in sets {
        let mut raw = vec![0; m];
        for &c in &cs {
            raw[c as usize % m] += 1;
        }
        let pair_count = energy(&raw, q);
        let mut total = raw.clone();
        for _ in 1..(q / 2) {
            total = conv(&total, &raw);
        }
        let reflected: Vec<_> = (0..m).map(|i| total[(m - i) % m]).collect();
        let raw_hist = conv(&total, &reflected);
        assert_eq!(raw_hist[0], pair_count);
        assert_eq!(*raw_hist.iter().max().unwrap(), pair_count);
        let lhs = BigUint::from(pair_count)
            * b(z).pow(q * cut.before)
            * b(u).pow(q * (cut.ones - cut.before))
            * b(1_000_000).pow(q * (l - cut.ones));
        let rhs = bit(q, z).pow(cut.len) * bit(q, u).pow(l - cut.len);
        assert!(lhs <= rhs);
        // Vary both the preceding weight and the target window.
        for past in [0, l, 2 * l] {
            let r = 3u64.pow(past + cut.ones);
            if r < m as u64 {
                continue;
            }
            for bits in [l, 2 * l, 3 * l] {
                let inv = inverse(r, bits);
                let mut high = vec![0; m];
                for &c in &cs {
                    high[digit(c, inv, bits, l)] += 1;
                }
                let bound =
                    (*cs.iter().max().unwrap() - *cs.iter().min().unwrap()) * u64::from(q / 2);
                let modulus = 1 << bits;
                let mut admissible = 1;
                for d in 1..=bound {
                    let v = d * inv % modulus;
                    if v.min(modulus - v) < u64::from(q / 2) * (modulus >> l) {
                        admissible += 2;
                    }
                }
                assert!(energy(&high, q) <= admissible * pair_count);
                tests += 1;
            }
        }
    }
    tests
}

// Each histogram has indices modulo m, for one weight per block.
// Reconstruct it first from an enumeration of the entire source interval,
// then bound it using the convolution of independent truncated blocks.
fn replay(n: u32, l: u32, extra: u32) -> (u64, u128, u128) {
    let t = n * l;
    assert!(n >= 2 && l <= 9 && t <= 22 && t + extra <= 32);
    let m = 1usize << l;
    let mut actual: BTreeMap<Vec<u32>, Vec<u128>> = BTreeMap::new();
    for x in 0..1u64 << t {
        let mut y = x;
        let mut p = 1u64;
        let mut k = 0;
        let mut weights = Vec::new();
        for i in 1..=t {
            if y & 1 == 1 {
                y = 3 * y + 1;
                p *= 3;
                k += 1;
            }
            y /= 2;
            if p <= 1 << i {
                break;
            }
            if i % l == 0 {
                weights.push(k);
            }
        }
        if weights.len() != n as usize {
            continue;
        }
        let mark = if extra == 0 {
            x >> (t - l)
        } else {
            assert_eq!(extra, l);
            (y * inverse(p, l)) % m as u64
        };
        actual.entry(weights).or_insert_with(|| vec![0; m])[mark as usize] += 1;
    }
    let mut by_k: BTreeMap<u32, Vec<u128>> = BTreeMap::new();
    let mut cache = BTreeMap::new();
    for (weights, hist) in &actual {
        let mut past = 0;
        let mut f = vec![0; m];
        f[0] = 1;
        let (mut second, mut atom) = (1u128, 1u128);
        for (i, &k) in weights.iter().enumerate() {
            let i = i as u32;
            let (g, e2, e1) = cache.entry((i, past, k)).or_insert_with(|| {
                let mut g = vec![0; m];
                let bits = t + extra - i * l;
                let inv = inverse(3u64.pow(k), bits);
                for w in 0..m as u64 {
                    if w.count_ones() != k - past {
                        continue;
                    }
                    let (c, cut) = data(w, l);
                    if 3u64.pow(past + cut.before) <= 1u64 << (i * l + cut.len)
                        && (i != 0 || cut.len != 0)
                    {
                        continue;
                    }
                    g[digit(c, inv, bits, l)] += 1;
                }
                let e2 = energy(&g, 2 * n);
                let e1 = if n % 2 == 0 { energy(&g, n) } else { 1 };
                (g, e2, e1)
            });
            f = conv(&f, g);
            second = second.checked_mul(*e2).unwrap();
            atom = atom.checked_mul(*e1).unwrap();
            past = k;
        }
        assert_eq!(f.iter().sum::<u128>(), hist.iter().sum::<u128>());
        assert!(square(&f).checked_pow(n).unwrap() <= second);
        if n % 2 == 0 {
            assert!(f.iter().max().unwrap().checked_pow(n).unwrap() <= atom);
        }
        let total = by_k.entry(past).or_insert_with(|| vec![0; m]);
        for (r, &count) in hist.iter().enumerate() {
            assert!(count <= (0..n as usize).map(|i| f[(m + r - i) % m]).sum());
            total[r] += count;
        }
    }
    let least = by_k.first_key_value().unwrap().1;
    (
        actual.len() as u64,
        square(least),
        *least.iter().max().unwrap(),
    )
}

fn main() {
    constants();
    let mut tested = 0;
    for l in 1..=9 {
        tested += block_energy(l, 4, 1444600, 1901201);
        tested += block_energy(l, 6, 1556500, 1869259);
    }
    println!("block tests {tested}");
    println!("blocks L extra weight_groups least_weight_collisions least_weight_max");
    for n in [2, 3, 4, 6] {
        for l in 1..=(20 / n).min(9) {
            for extra in [0, l] {
                let (groups, energy, peak) = replay(n, l, extra);
                println!("{n} {l} {extra} {groups} {energy} {peak}");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dimensions() {
        constants();
    }
    #[test]
    fn parity_tree() {
        for l in 1..=6 {
            assert!(block_energy(l, 4, 1444600, 1901201) > 0);
        }
    }
    #[test]
    fn lifts_and_carries() {
        for n in [2, 3, 4] {
            for l in 1..=4 {
                let (a, _, _) = replay(n, l, 0);
                let (b, _, _) = replay(n, l, l);
                assert_eq!(a, b);
            }
        }
    }
}
