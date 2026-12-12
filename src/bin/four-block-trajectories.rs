//! Integer replay for docs/FOUR-BLOCK-TRAJECTORIES.md.
//! Compute a full five- or seven-position group before advancing the
//! carry. The Lean implementation splits off the last ordinary pair.
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

const WINDOW: usize = 48;

#[derive(Clone, Debug)]
struct Group {
    b: i64,
    m: i64,
    words: Vec<i64>,
    // Indexed by the residue of the signed four-word offset.
    transfer: Vec<Vec<(i64, u64)>>,
}

fn offsets(extended: bool) -> (i64, i64, Vec<i64>) {
    let clocks = [2, 1, 2, 1, 2, 1, 2];
    let n = if extended { 7 } else { 5 };
    let mut ans = Vec::new();
    for mut code in 0..3usize.pow(n as u32) {
        let mut off = 0;
        let mut scale = 1;
        let mut prev = 0;
        let mut legal = true;
        for i in 0..n {
            let digit = 1i64 << (code % 3);
            code /= 3;
            if (digit == 1 && i != 1 && i != 3)
                || (i > 0 && 2 * prev > digit * (1 << clocks[i - 1]))
            {
                legal = false;
                break;
            }
            off = 3 * off + scale * digit;
            scale <<= clocks[i];
            prev = digit;
        }
        if legal {
            ans.push(off);
        }
    }
    (
        1 << clocks[..n].iter().sum::<usize>(),
        3i64.pow(n as u32),
        ans,
    )
}

impl Group {
    fn new(extended: bool) -> Self {
        let (b, m, words) = offsets(extended);
        assert_eq!(words.len(), if extended { 90 } else { 30 });
        // First count all sums of two words. Then subtract two sums.
        let mut sums = BTreeMap::new();
        for &i in &words {
            for &j in &words {
                *sums.entry(i + j).or_insert(0u64) += 1;
            }
        }
        let mut diff = BTreeMap::new();
        for (&i, &a) in &sums {
            for (&j, &b) in &sums {
                *diff.entry(i - j).or_insert(0u64) += a * b;
            }
        }
        let mut transfer = vec![Vec::new(); m as usize];
        for (i, a) in diff {
            transfer[i.rem_euclid(m) as usize].push((i, a));
        }
        Self {
            b,
            m,
            words,
            transfer,
        }
    }
    fn apply(&self, input: BTreeMap<i64, BigUint>) -> BTreeMap<i64, BigUint> {
        let mut out = BTreeMap::new();
        for (u, w) in input {
            let index = (-u * self.b).rem_euclid(self.m) as usize;
            for &(d, v) in &self.transfer[index] {
                let z = u * self.b + d;
                assert_eq!(z % self.m, 0);
                *out.entry(z / self.m).or_insert_with(BigUint::zero) += &w * v;
            }
        }
        out
    }
}

fn energy(groups: &[&Group]) -> BigUint {
    let mut hist = BTreeMap::from([(0, BigUint::one())]);
    for g in groups.iter().rev() {
        hist = g.apply(hist);
    }
    hist.into_values().sum()
}

// The cut ordering is constant between the two rational bounds.
fn path(j: usize, a: usize, b: usize) -> Vec<usize> {
    let mut p = a * j % b;
    (0..WINDOW)
        .map(|_| {
            let longer = usize::from(p < a);
            p = (p + b - a) % b;
            longer
        })
        .collect()
}

fn fixed_fractions() {
    let b = |x: u32| BigUint::from(x);
    assert!(b(779).pow(4000) < (b(750).pow(4000) << 219usize));
    assert!(b(5).pow(500) < b(2).pow(1161));
    assert!(896 < 1 << 10 && 3333 * 30001 < 10000 * 10000);
    for (u, v, log_cost, budget, steps, a, d) in [
        (0u128, 1, 31, 896, 900, 333, 1000),
        (219, 4000, 51, 1 << 20, 1_050_000, 3333, 10000),
    ] {
        assert!(budget + 2 < steps);
        // Common denominator of the two terms in theta and 4 times
        // the entropy allowance. Use u128 throughout.
        let den = 306 * 306 * v * 500 * 2 * budget;
        let cost = (den / (306 * 306)) * 179 * 791
            + (den / (v * 500)) * u * 661
            + (den / (2 * budget)) * 4 * log_cost;
        assert!(cost * d * 665 < 3 * 1054 * a * den);
    }
}

fn verify() -> (usize, u64, usize) {
    fixed_fractions();
    let two = BigUint::from(2u32);
    let three = BigUint::from(3u32);
    assert!(two.pow(1054) < three.pow(665) && three.pow(306) < two.pow(485));
    assert!(BigUint::from(15u32).pow(100) < two.pow(391));
    assert!(BigUint::from(15u32).pow(1000) < two.pow(3907));
    assert!(
        2000u64
            * ((2 * 665 - 1054) * 3907 * 306 * 306
                + (2 * 485 - 3 * 306) * (485 + 306) * 665 * 1000)
            < 867u64 * 3 * 1054 * 306 * 306 * 1000
    );
    assert!(
        5000u64 * (585 * (2 * 485 - 3 * 306) * 665 * 100 + (8 * 665 - 5 * 1054) * 391 * 306 * 48)
            < 2487u64 * 3 * 1054 * 306 * 100 * 48
    );
    let groups = [Group::new(false), Group::new(true)];
    assert_eq!(groups[1].words.len(), groups[0].words.len() * 3);
    let mut seen = std::collections::BTreeSet::new();
    let mut worst = (0, 0usize);
    for j in 0..=WINDOW {
        assert_eq!(23 * j / 52, 50 * j / 113);
        let seq = path(j, 73, 165);
        assert_eq!(seq, path(j, 50, 113));
        let extra = seq.iter().sum::<usize>();
        assert!(matches!(extra, 21 | 22));
        let selected: Vec<_> = seq.iter().map(|&i| &groups[i]).collect();
        let e = energy(&selected);
        let bound = two.pow(585) * BigUint::from(15u32).pow(extra as u32);
        assert!(e > BigUint::zero() && e < bound);
        let ppm = (&e * 1_000_000u32 + &bound - 1u32) / &bound;
        let p = u64::try_from(ppm).unwrap();
        if p > worst.0 {
            worst = (p, j);
        }
        assert!(seen.insert(seq));
    }
    (seen.len(), worst.0, worst.1)
}

fn main() {
    let (n, c, j) = verify();
    println!("{n} different {WINDOW}-group windows checked");
    println!("largest ratio rounded up to ppm = {c} at cut {j}");
}

#[cfg(test)]
mod tests {
    use super::*;
    // A direct histogram modulo the entire power of three.
    fn direct(words: &[i64], m: i64) -> BigUint {
        let mut sums = vec![0u64; m as usize];
        for &a in words {
            for &b in words {
                sums[((a + b) % m) as usize] += 1;
            }
        }
        BigUint::from(sums.into_iter().map(|v| v * v).sum::<u64>())
    }
    #[test]
    fn partial_eligibility() {
        fixed_fractions();
        for (m, w, n) in [
            (3, vec![2, 4], 6u32),
            (9, vec![14, 20], 6),
            (9, vec![10, 14, 20], 15),
        ] {
            assert_eq!(direct(&w, m), n.into());
        }
    }
    #[test]
    fn single_group() {
        for extra in [false, true] {
            let group = Group::new(extra);
            let v = energy(&[&group]);
            assert_eq!(v, direct(&group.words, group.m));
            assert_eq!(v, BigUint::from(if extra { 113310u64 } else { 7554u64 }));
        }
    }
    #[test]
    fn two_groups() {
        let b = Group::new(false);
        let a = Group::new(true);
        for (l, r) in [(&b, &b), (&a, &b), (&b, &a)] {
            let mut both = Vec::new();
            for &u in &l.words {
                for &v in &r.words {
                    both.push(r.m * u + l.b * v);
                }
            }
            assert_eq!(energy(&[l, r]), direct(&both, l.m * r.m));
        }
    }
    #[test]
    fn rotation_and_margins() {
        let (n, c, _) = verify();
        assert_eq!(n, 49);
        assert!(c < 1_000_000);
    }
}
