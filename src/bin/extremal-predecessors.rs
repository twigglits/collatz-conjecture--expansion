//! Exact finite comparisons for docs/EXTREMAL-PREDECESSORS.md.
//! Each row has one entry per terminal residue modulo 3^(n+1).
//! Only the preceding and current rows are stored. No files are written.
use std::collections::BTreeMap;

const MAX_DEPTH: u32 = 14;

// A competing exponent must have h-q even, 2^(h-q) <= 3*(3/2)^(n-1)-2.
fn extra_bits(n: u32) -> u32 {
    assert!((1..=MAX_DEPTH).contains(&n));
    let numerator = 3u64.pow(n) - 2u64.pow(n);
    2 * ((numerator.ilog2() - (n - 1)) / 2)
}

#[derive(Debug)]
struct Row {
    depth: u32,
    bits: u32,
    // The optimum at y is stored multiplied by 2^bits.
    value: Vec<u128>,
}

impl Row {
    fn initial() -> Self {
        Self {
            depth: 0,
            bits: 0,
            value: vec![0; 3],
        }
    }

    fn score(&self, y: usize) -> u128 {
        self.value[y % self.value.len()]
    }

    // The numerator over the full path denominator is odd at positive depth.
    fn cost(&self, y: usize) -> u32 {
        if self.depth == 0 {
            return 0;
        }
        self.bits - self.score(y).trailing_zeros()
    }

    fn next(&self) -> Self {
        let depth = self.depth + 1;
        let extra = extra_bits(depth);
        let bits = self.bits + 4 + extra;
        // Every stored score is < (3/2)^depth * 2^bits.
        assert!(bits + 3u64.pow(depth).ilog2() - depth < u128::BITS);
        let mut value = vec![0; 3 * self.value.len()];
        for (y, best) in value.iter_mut().enumerate() {
            if y % 3 == 0 {
                continue;
            }
            let mut first = None;
            for h in (if y % 3 == 1 { 2 } else { 1 }..=4 + extra).step_by(2) {
                let x = (((y as u64) << h) - 1) / 3;
                if x % 3 == 0 {
                    continue;
                }
                let q = *first.get_or_insert(h);
                if h > q + extra {
                    break;
                }
                let tail = self.value[(x % self.value.len() as u64) as usize];
                let candidate = ((1u128 << self.bits) + 3 * tail) << (4 + extra - h);
                assert_ne!(candidate, *best, "tie at depth {depth}, residue {y}");
                *best = (*best).max(candidate);
            }
            assert_ne!(*best, 0);
        }
        Self { depth, bits, value }
    }

    // Compare the winning ancestors at adjacent depths, with the same terminal.
    // Return (signed change of clock, integer c). For an ordinary edge c=1.
    fn transition(&self, prev: &Row, y: usize) -> (i32, u128) {
        assert_eq!(self.depth, prev.depth + 1);
        let h = self.cost(y);
        let p = prev.cost(y);
        let earlier = prev.score(y) << (self.bits - prev.bits);
        let difference = self.score(y).checked_sub(earlier).unwrap();
        let divisor = 3u128.pow(prev.depth) << (self.bits - h.max(p));
        assert_eq!(difference % divisor, 0);
        let c = difference / divisor;
        let step = h as i32 - p as i32;
        if step > 0 {
            assert!(step <= 4);
            assert_eq!(c, 1);
        } else {
            assert!(step < 0 && c % 2 == 1 && c % 3 != 0 && c < 1u128 << -step);
        }
        (step, c)
    }
}

fn main() {
    let mut prev = Row::initial();
    println!("depth bits units switches distinct_switches max_d");
    for n in 1..=MAX_DEPTH {
        let current = prev.next();
        let mut jumps = BTreeMap::new();
        let mut counts = [0usize; 4];
        for y in 1..current.value.len() {
            if y % 3 == 0 {
                continue;
            }
            let (step, c) = current.transition(&prev, y);
            if step < 0 {
                *jumps.entry((-step, c)).or_insert(0usize) += 1;
            } else {
                counts[step as usize - 1] += 1;
            }
        }
        let switches: usize = jumps.values().sum();
        let units = 2 * 3usize.pow(n);
        assert_eq!(counts.iter().sum::<usize>() + switches, units);
        let largest = jumps.keys().map(|k| k.0).max().unwrap_or(0);
        println!(
            "{n} {} {units} {switches} {} {largest}",
            current.bits,
            jumps.len()
        );
        if n == 4 {
            assert_eq!(jumps, BTreeMap::from([((2, 1), 8)]));
            assert_eq!(current.transition(&prev, 19), (-2, 1));
        }
        prev = current;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent enumeration of unit paths at the indicated small depths.
    // Compare 3^n*x/2^H at the leaves, without using the row recurrence.
    fn best_leaf(y: u64, n: u32, h: u32) -> (u64, u32) {
        if n == 0 {
            return (y, h);
        }
        let mut best = None;
        for k in 1..=8 {
            let t = (y << k) - 1;
            if t % 3 != 0 || t % 9 == 0 {
                continue;
            }
            let (x, b) = best_leaf(t / 3, n - 1, h + k);
            if best.is_none_or(|(z, d): (u64, u32)| (x as u128) << d < (z as u128) << b) {
                best = Some((x, b));
            }
        }
        best.unwrap()
    }

    #[test]
    fn small_rows_by_leaf_comparison() {
        let mut row = Row::initial();
        for n in 1..=5 {
            row = row.next();
            let modulus = row.value.len() as u64;
            for y in (1..2 * modulus).step_by(2).filter(|a| a % 3 != 0) {
                let (x, h) = best_leaf(y, n, 0);
                assert_eq!(row.cost(y as usize), h);
                assert_eq!(
                    (y as u128) << row.bits,
                    row.score(y as usize) + ((3u128.pow(n) * x as u128) << (row.bits - h))
                );
            }
        }
    }

    #[test]
    fn first_switch_for_nineteen() {
        assert_eq!(best_leaf(19, 3, 0), (709, 10));
        assert_eq!(best_leaf(19, 4, 0), (59, 8));
        assert_eq!((3 * 59 + 1) / 2, 89);
        assert_eq!(12 * 59 + 1, 709);
    }

    #[test]
    fn precision_budget() {
        let b: u32 = (1..=MAX_DEPTH).map(|n| 4 + extra_bits(n)).sum();
        assert_eq!(b, 116);
        for n in 1..=MAX_DEPTH {
            let a = 3u64.pow(n) - 2u64.pow(n);
            let e = extra_bits(n);
            assert!((1u64 << (n - 1 + e)) <= a && a < (1u64 << (n + 1 + e)));
        }
    }
}
