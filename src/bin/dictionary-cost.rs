//! Finite checks for docs/DICTIONARY-COST.md. Time increases from left to
//! right. The subspace theorem and the asymptotic conclusions are external.
use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

fn offset(w: &[u8]) -> (usize, BigUint) {
    let mut a = 0;
    let mut f = BigUint::ZERO;
    for (j, &bit) in w.iter().enumerate() {
        assert!(bit <= 1);
        if bit != 0 {
            a += 1;
            f = 3u32 * f + (BigUint::from(1u32) << j);
        }
    }
    (a, f)
}

fn last(w: &[u8], l: usize) -> BTreeMap<&[u8], usize> {
    let mut positions = BTreeMap::new();
    for (i, part) in w.windows(l).enumerate() {
        positions.insert(part, i);
    }
    positions
}

#[derive(Debug)]
struct Cover {
    p: usize,
    used: usize,
    phrases: Vec<(usize, usize)>,
}

fn cover(w: &[u8], n: usize) -> Cover {
    let size = w.len();
    assert!((1..=size).contains(&n));
    let l = n.div_ceil(2);
    let long = last(w, n);
    let short = last(w, l);
    let mut marked = vec![false; size];
    for &i in short.values() {
        marked[i..i + l].fill(true);
    }
    for (q, &used) in marked.iter().enumerate() {
        if used && q >= l - 1 && q < size - n + l {
            let s = q + 1 - l;
            assert_eq!(long[&w[s..s + n]], s);
        }
    }
    let covered = marked.iter().filter(|&&u| u).count();
    assert!(covered < long.len() + n);

    let mut cuts = BTreeSet::new();
    let mut images = Vec::new();
    for j in (0..size).step_by(l) {
        // A final fragment is a suffix of the last full window.
        let end = (j + l).min(size);
        let len = end - j;
        let b = short[&w[end - l..end]] + l;
        let a = b - len;
        cuts.insert(a);
        cuts.insert(b);
        images.push((a, b));
    }

    let mut phrases = Vec::new();
    let mut distinct = BTreeSet::new();
    let mut cursor = 0;
    for (a, b) in images {
        let mut i = a;
        for &j in cuts.range(a + 1..=b) {
            assert!(i < j);
            assert_eq!(w[i..j], w[cursor..cursor + j - i]);
            phrases.push((i, j));
            distinct.insert((i, j));
            cursor += j - i;
            i = j;
        }
        assert_eq!(i, b);
    }
    assert_eq!(cursor, size);
    let mut prev = 0;
    let mut used = 0;
    for (a, b) in distinct {
        assert!(prev <= a && marked[a..b].iter().all(|u| *u));
        prev = b;
        used += b - a;
    }
    let s = size.div_ceil(l);
    assert!(phrases.len() <= 2 * s * s && used <= covered);
    Cover {
        p: long.len(),
        used,
        phrases,
    }
}

fn orbit(mut x: BigUint, n: usize) -> (Vec<u8>, BigUint) {
    let mut w = Vec::with_capacity(n);
    for _ in 0..n {
        let bit = x.bit(0);
        if bit {
            x = 3u32 * x + 1u32;
        }
        w.push(u8::from(bit));
        x >>= 1;
    }
    (w, x)
}

fn without_six(mut v: BigUint) -> BigUint {
    assert!(!v.is_zero());
    v >>= v.trailing_zeros().unwrap();
    while (&v % 3u32).is_zero() {
        v /= 3u32;
    }
    v
}

// Check concatenation and the integral identity for an actual orbit.
// There is no assertion of an effective bound on individual examples.
fn check_orbit(x: BigUint, size: usize, n: usize) -> Cover {
    let (w, y) = orbit(x.clone(), size);
    let c = cover(&w, n);
    let pow3 = |a: usize| BigUint::from(3u32).pow(a.try_into().unwrap());
    let mut keys = BTreeSet::new();
    let mut sum = BigUint::ZERO;
    let mut length = 0;
    let mut weight = 0;
    for &(a, b) in &c.phrases {
        let (k, f) = offset(&w[a..b]);
        assert!(&f + (BigUint::from(1u32) << (b - a)) <= pow3(b - a));
        if !f.is_zero() {
            keys.insert(without_six(f.clone()));
        }
        sum = pow3(k) * sum + (f << length);
        length += b - a;
        weight += k;
    }
    let (k, f) = offset(&w);
    assert_eq!((weight, length), (k, size));
    assert_eq!(sum, f);
    assert_eq!(pow3(k) * x + f, y << size);
    assert!(keys.into_iter().product::<BigUint>() <= pow3(c.used));
    assert!(c.used < c.p + n);
    c
}

fn exhaustive(max: usize) -> (usize, usize) {
    let mut cases = 0;
    let mut tight = 0;
    for size in 1..=max {
        for v in 0..1usize << size {
            let w: Vec<_> = (0..size).map(|i| ((v >> i) & 1) as u8).collect();
            for n in 1..=size {
                let c = cover(&w, n);
                cases += 1;
                tight += usize::from(c.used + 1 == c.p + n);
            }
        }
    }
    (cases, tight)
}

fn main() {
    let (cases, tight) = exhaustive(15);
    println!("binary words through length 15, all scales: {cases} cases, {tight} tight covers");
    for b in 1..=2048 {
        check_orbit(BigUint::from(b as u32), 128, 13);
    }
    println!("2048 actual orbits, 128 steps, factor length 13");
    for t in [127, 521, 1279, 4096] {
        let x = (BigUint::from(1u32) << t) - 1u32;
        let c = check_orbit(x, 2 * t, t / 2);
        println!(
            "2^{t}-1, {} steps, p({})={}, {} positions, {} phrases",
            2 * t,
            t / 2,
            c.p,
            c.used,
            c.phrases.len()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_short_words() {
        let (cases, tight) = exhaustive(10);
        assert_eq!(cases, 18434);
        assert!(tight > 0);
    }

    #[test]
    fn long_repetition() {
        let c = cover(&[1; 500], 39);
        assert_eq!((c.p, c.used, c.phrases.len()), (1, 20, 25));
    }

    #[test]
    fn products_and_edges() {
        for x in 1u32..=100 {
            for n in [1, 2, 3, 9, 16, 31, 33] {
                check_orbit(x.into(), 33, n);
            }
        }
        assert_eq!(without_six(6_480u32.into()), BigUint::from(5u32));
    }
}
