//! Finite arithmetic for docs/GROWING-DICTIONARIES.md.
//! Small examples check the construction, not the subspace estimates.
use num_bigint::BigUint;
use std::collections::{BTreeSet, HashMap};

fn last(w: &[u8], width: usize) -> HashMap<&[u8], usize> {
    let mut starts = HashMap::new();
    for (i, v) in w.windows(width).enumerate() {
        starts.insert(v, i);
    }
    starts
}

#[derive(Debug, PartialEq)]
struct Grid {
    factors: usize,
    marked: usize,
    used: usize,
    pieces: usize,
}

// g is free so that we can exhaust short words at different grid alignments.
fn grid(w: &[u8], n: usize, g: usize) -> Grid {
    assert!(g > 0 && (1..=w.len()).contains(&n));
    let h = n.div_ceil(2);
    let short = last(w, h);
    let long = last(w, n);
    let mut marked = vec![false; w.len()];
    for &i in short.values() {
        marked[i..i + h].fill(true);
    }
    for (s, v) in w.windows(n).enumerate() {
        if marked[s + h - 1] {
            assert_eq!(long[v], s);
        }
    }
    let marked_count = marked.iter().filter(|&&b| b).count();
    assert!(marked_count < long.len() + n);

    let mut cells = BTreeSet::new();
    let mut fragments = 0;
    let mut pieces = 0;
    let mut rebuilt = Vec::with_capacity(w.len());
    for block in w.chunks(h) {
        let mut i = if block.len() == h {
            short[block]
        } else {
            w.len() - block.len()
        };
        let end = i + block.len();
        let before = fragments;
        while i < end {
            let next = end.min((i / g + 1) * g);
            assert!(marked[i..next].iter().all(|&b| b));
            if next - i == g {
                assert_eq!(i % g, 0);
                cells.insert(i / g);
            } else {
                fragments += next - i;
            }
            rebuilt.extend_from_slice(&w[i..next]);
            i = next;
            pieces += 1;
        }
        assert!(fragments - before < 2 * g);
    }
    let used = cells.len() * g + fragments;
    assert_eq!(rebuilt, w);
    assert!(cells.len() * g <= marked_count);
    let blocks = w.len().div_ceil(h);
    assert!(pieces <= blocks * (h / g + 2));
    assert!(used < long.len() + n + 2 * blocks * g);
    if n >= 4096 && w.len().is_multiple_of(n) && g == n / 512 {
        let k = w.len() / n;
        assert!(pieces <= 1024 * k);
        assert!(128 * used <= 128 * (long.len() + n) + w.len());
    }
    Grid {
        factors: long.len(),
        marked: marked_count,
        used,
        pieces,
    }
}

fn exhaustive(limit: usize) -> usize {
    let mut cases = 0;
    for size in 1..=limit {
        for mask in 0..1usize << size {
            let w: Vec<_> = (0..size).map(|i| ((mask >> i) & 1) as u8).collect();
            for n in 1..=size {
                for g in 1..=n.div_ceil(2) {
                    grid(&w, n, g);
                    cases += 1;
                }
            }
        }
    }
    cases
}

fn offset(w: &[u8]) -> (usize, BigUint) {
    let mut count = 0;
    let mut f = BigUint::ZERO;
    for (i, &b) in w.iter().enumerate() {
        if b == 1 {
            count += 1;
            f *= 3u32;
            f += BigUint::from(1u32) << i;
        }
    }
    (count, f)
}

// Lift the start one bit at a time, then check by direct iteration.
fn lift(w: &[u8]) -> BigUint {
    let mut x = BigUint::ZERO;
    let mut y = BigUint::ZERO;
    let mut m = BigUint::from(1u32);
    for (i, &b) in w.iter().enumerate() {
        if y.bit(0) != (b == 1) {
            x.set_bit(i as u64, true);
            y += &m;
        }
        if b == 1 {
            m *= 3u32;
            y = 3u32 * y + 1u32;
        }
        y >>= 1;
    }
    let mut z = x.clone();
    for &b in w {
        assert_eq!(z.bit(0), b == 1);
        if b == 1 {
            z = 3u32 * z + 1u32;
        }
        z >>= 1;
    }
    assert_eq!(y, z);
    let (weight, f) = offset(w);
    assert_eq!(m, BigUint::from(3u32).pow(weight.try_into().unwrap()));
    assert_eq!(m * &x + f, y << w.len());
    x
}

fn example(n: usize, k: usize, cells: usize) -> Vec<u8> {
    assert!(k.is_power_of_two() && cells.is_power_of_two() && cells >= 2);
    assert!(n.is_multiple_of(4 * cells));
    let a = k.ilog2() as usize;
    let b = cells.ilog2() as usize;
    let slots = n / (4 * cells) - 2;
    assert!(slots >= a + b);
    let mut w = Vec::with_capacity(k * n);
    for row in 0..k {
        for cell in 0..cells {
            w.extend_from_slice(&[1, 1, 1, 1, 0, 0, 1, 1]);
            for j in 0..slots {
                let bit = match j {
                    j if j < b => (cell >> j) & 1,
                    j if j < a + b => (row >> (j - b)) & 1,
                    _ => (j + cell).count_ones() as usize & 1,
                };
                w.extend_from_slice(&[1, bit as u8, 1 - bit as u8, 1]);
            }
        }
    }
    w
}

fn check_example(n: usize, k: usize, cells: usize) -> Grid {
    let w = example(n, k, cells);
    let width = 2 * (n / cells);
    assert_eq!(last(&w, width).len(), w.len() - width + 1);
    let result = grid(&w, n, (n / 512).max(1));
    assert_eq!(result.factors, w.len() - n + 1);
    let mut offsets = Vec::new();
    for row in w.chunks_exact(n) {
        let (weight, f) = offset(row);
        assert_eq!(4 * weight, 3 * n);
        offsets.push(f);
        // 3^2 > 2^3 is enough after a direct check of the header.
        let mut ones = 0;
        for (i, &b) in row.iter().enumerate() {
            ones += b as usize;
            if i < 8 {
                assert!(3usize.pow(ones as u32) > (1 << (i + 1)));
            } else {
                assert!(3 * ones >= 2 * (i + 1));
            }
        }
    }
    // For a nonempty index set, F(row) + (popcount(row)-1) F(0)
    // equals the sum of the single-bit offsets.
    for i in 1..k {
        let sum: BigUint = (0..k.ilog2())
            .filter(|j| (i >> j) & 1 == 1)
            .map(|j| &offsets[1 << j])
            .sum();
        assert_eq!(sum, &offsets[i] + (i.count_ones() - 1) * &offsets[0]);
    }
    result
}

fn main() {
    println!(
        "binary word, factor and grid triples through length 12: {}",
        exhaustive(12)
    );
    for (n, cells) in [(128, 2), (4096, 64), (4104, 2)] {
        let k = 128;
        let result = check_example(n, k, cells);
        println!(
            "coded rows n={n}, K={k}, all factors unique at length {}, {result:?}",
            2 * n / cells
        );
        if n == 128 {
            let x = lift(&example(n, k, cells));
            println!(
                "least representative has {} bits for {} inputs",
                x.bits(),
                n * k
            );
        }
    }
    let repeated = example(4104, 2, 2).repeat(64);
    println!(
        "repeated pair n=4104, K=128, {:?}",
        grid(&repeated, 4104, 8)
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_short_grid() {
        assert_eq!(exhaustive(6), 2 + 8 + 32 + 96 + 288 + 768);
    }

    #[test]
    fn aligned_and_partial_cells() {
        for n in [4096, 4104, 5119] {
            let grid = grid(&vec![1; n * 3], n, n / 512);
            assert_eq!(grid.factors, 1);
            assert_eq!(grid.marked, n.div_ceil(2));
            assert!(grid.used < n);
        }
    }

    #[test]
    fn distinct_factors_and_affine_columns() {
        for k in [2, 4, 16, 128] {
            for (n, cells) in [(96, 2), (384, 8), (2048, 32)] {
                let result = check_example(n, k, cells);
                assert_eq!(result.factors, (k - 1) * n + 1);
            }
        }
    }

    #[test]
    fn unique_lifts() {
        for n in 1..=8 {
            let mut starts = BTreeSet::new();
            for i in 0..1usize << n {
                let word: Vec<_> = (0..n).map(|j| ((i >> j) & 1) as u8).collect();
                starts.insert(lift(&word));
            }
            assert_eq!(starts.len(), 1 << n);
        }
    }
}
