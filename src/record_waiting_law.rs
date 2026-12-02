//! Shared items of the Python script `verify_record_waiting_law.py`: the shortcut map `T`, the
//! commit constant `COMMIT`, the comparison waiting law `coefficient_model` and the enumeration of
//! the central strict-record words `central_records`. The Python scripts `verify_record_renewal.py`,
//! `verify_record_stationarity.py`, `verify_record_height_transport.py` and
//! `verify_record_scale_mixing.py` import these names from it. Python dicts that callers iterate
//! over are `BTreeMap`s (the keys are inserted in ascending order) or vectors in order of first use.
#![allow(dead_code)]

use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap};

/// The Lean commit that the kernel version string must contain.
pub const COMMIT: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
/// The label of a finite nonentry (censored, never infinite).
pub const CENSORED: i64 = -1;
/// The default clock horizon of `coefficient_model` (the Python default argument).
pub const DEFAULT_CLOCK: u64 = 1024;

/// The shortcut map: `(3x+1)/2` for odd `x`, else `x/2`.
#[allow(non_snake_case)]
pub fn T(x: &BigUint) -> BigUint {
    if x.bit(0) { (x * 3u8 + 1u8) >> 1u32 } else { x >> 1u32 }
}

/// The binomial coefficient `math.comb(n, k)` (zero for `k > n`).
pub fn comb(n: u64, k: u64) -> BigUint {
    if k > n {
        return BigUint::zero();
    }
    let k = k.min(n - k);
    let mut result = BigUint::one();
    for i in 0..k {
        result = result * (n - i) / (i + 1);
    }
    result
}

/// One row of the comparison model: a clock with its first-drop and survival masses.
#[derive(Serialize)]
pub struct ModelRow {
    pub clock: u64,
    pub first_drop_mass: String,
    pub survival_mass: String,
}

/// The record `coefficient_model` returns first (written to `finite-checks.json`).
#[derive(Serialize)]
pub struct ComparisonModel {
    pub clock: u64,
    pub normalization_checks: u64,
    pub rational_tail_checks: u64,
    pub independent_binary_words: u64,
    pub truncated_mean: String,
    pub mean_remainder_bound: String,
    pub mean_lower_decimal: &'static str,
    pub mean_upper_decimal: &'static str,
    pub mean_scope: &'static str,
    pub rows: Vec<ModelRow>,
}

fn fraction(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

/// The comparison model for clock `h` (Python default 1024): the record, the first-drop masses
/// `masses[t]` for `t = 2..=h` and the survival masses `survival[t]` for `t = 0..=h`.
pub fn coefficient_model(h: u64) -> (ComparisonModel, BTreeMap<u64, Fraction>, BTreeMap<u64, Fraction>) {
    assert!(h >= 16 && h % 8 == 0, "the clock must be at least 16 and a multiple of 8");
    let size = usize::try_from(h).expect("small clock");
    let mut alive: Vec<BigUint> = vec![BigUint::zero(); size + 3];
    alive[1] = BigUint::one();
    let mut powers: Vec<BigUint> = Vec::with_capacity(size + 2);
    powers.push(BigUint::one());
    for j in 1..size + 2 {
        let next = &powers[j - 1] * 3u8;
        powers.push(next);
    }
    let mut masses: BTreeMap<u64, Fraction> = BTreeMap::new();
    let mut survival: BTreeMap<u64, Fraction> = BTreeMap::new();
    survival.insert(0, Fraction::one());
    survival.insert(1, Fraction::one());
    let mut stopped = Fraction::zero();
    let mut mean = Fraction::from(2i64);
    let mut checks = 0u64;
    let mut rows = Vec::new();
    let bound_base = fraction(3, 4);
    let ratio_a = fraction(BigUint::from(4u8).pow(8), BigUint::from(3u8).pow(3) * BigUint::from(5u8).pow(5));
    let ratio_b = fraction(7, 9);
    for t in 2..=h {
        let limit = BigUint::one() << t;
        let mut next: Vec<BigUint> = vec![BigUint::zero(); size + 3];
        let mut dead = BigUint::zero();
        for (j, count) in alive.iter().enumerate() {
            if count.is_zero() {
                continue;
            }
            for k in [j, j + 1] {
                if powers[k] < limit {
                    dead += count;
                } else {
                    next[k] += count;
                }
            }
        }
        alive = next;
        let denominator = BigUint::one() << (t - 1);
        let mass = fraction(dead, denominator.clone());
        let alive_total: BigUint = alive.iter().sum();
        let surviving = fraction(alive_total.clone(), denominator.clone());
        stopped += &mass;
        assert!(&stopped + &surviving == Fraction::one());
        masses.insert(t, mass);
        if t < h {
            mean += &surviving;
        }
        if t % 8 == 0 {
            let b = t / 8;
            let binomial: BigUint = (5 * b..t).map(|k| comb(t - 1, k)).sum();
            assert!(alive_total <= binomial);
            let power = i64::try_from(b).expect("small");
            assert!(fraction(binomial, denominator) <= &bound_base * ratio_a.pow(power));
            assert!(surviving <= &bound_base * ratio_b.pow(power));
            checks += 1;
        }
        if t <= 32 || t % 64 == 0 {
            rows.push(ModelRow {
                clock: t,
                first_drop_mass: masses[&t].to_string(),
                survival_mass: surviving.to_string(),
            });
        }
        survival.insert(t, surviving);
    }
    assert!(masses[&2] == fraction(1, 2) && masses[&4] == fraction(1, 8) && masses[&5] == fraction(1, 8));
    // Independent complete binary-word replay through clock 16.
    let mut counts = [0u64; 17];
    let mut censored = 0u64;
    for bits in 0u64..1 << 15 {
        let mut j = 1u32;
        let mut hit = None;
        for t in 2u32..=16 {
            j += u32::try_from((bits >> (t - 2)) & 1).expect("a bit");
            if 3u64.pow(j) < 1u64 << t {
                hit = Some(t);
                break;
            }
        }
        match hit {
            Some(t) => counts[usize::try_from(t).expect("small")] += 1,
            None => censored += 1,
        }
    }
    for t in 2..=16u64 {
        assert!(fraction(counts[usize::try_from(t).expect("small")], 1u64 << 15) == masses[&t]);
    }
    assert!(fraction(censored, 1u64 << 15) == survival[&16]);
    let remainder = Fraction::from(27i64) * ratio_b.pow(i64::try_from(h / 8).expect("small"));
    let lower = fraction(598530370437u64, 10u64.pow(11));
    let upper = fraction(598530370438u64, 10u64.pow(11));
    assert!(lower < mean && &mean + &remainder < upper);
    let model = ComparisonModel {
        clock: h,
        normalization_checks: h - 1,
        rational_tail_checks: checks,
        independent_binary_words: 1 << 15,
        truncated_mean: mean.to_string(),
        mean_remainder_bound: remainder.to_string(),
        mean_lower_decimal: "5.98530370437",
        mean_upper_decimal: "5.98530370438",
        mean_scope: "Infinite comparison mean enclosure uses the written geometric tail argument",
        rows,
    };
    (model, masses, survival)
}

struct Walk {
    n: u64,
    total: u64,
    q: u128,
    modulus: u128,
    inv: u128,
    counts: Vec<(u128, u64)>,
    index: HashMap<u128, usize>,
    words: u64,
    steps: u64,
}

impl Walk {
    fn leaf(&mut self, word: &[u64], g: u128) {
        let power = 1u128 << self.total;
        let diff = i128::try_from(power).expect("fits") - i128::try_from(g).expect("fits");
        let reduced = u128::try_from(diff.rem_euclid(i128::try_from(self.modulus).expect("fits"))).expect("non-negative");
        let x = reduced.checked_mul(self.inv).expect("no overflow") % self.modulus;
        assert!(0 < x && x < self.modulus && x & 1 == 1);
        let sum = self.q.checked_mul(x).and_then(|v| v.checked_add(g)).expect("no overflow");
        let y = sum >> self.total;
        assert!(y & 1 == 1 && 0 < y && y < 2 * self.q && sum == y << self.total);
        let mut z = x;
        let mut strict = true;
        for &a in word {
            strict = strict && y < z;
            let v = z.checked_mul(3).and_then(|v| v.checked_add(1)).expect("no overflow");
            assert!(v & ((1u128 << a) - 1) == 0 && (v >> a) & 1 == 1);
            z = v >> a;
            self.steps += a;
        }
        assert!(z == y);
        if strict {
            match self.index.get(&y) {
                Some(&i) => self.counts[i].1 += 1,
                None => {
                    self.index.insert(y, self.counts.len());
                    self.counts.push((y, 1));
                }
            }
        }
        self.words += 1;
    }

    fn walk(&mut self, word: &mut Vec<u64>, s: u64, g: u128) {
        if u64::try_from(word.len()).expect("small") == self.n {
            assert!(s == self.total);
            self.leaf(word, g);
            return;
        }
        let remaining = self.n - u64::try_from(word.len()).expect("small") - 1;
        let next = g.checked_mul(3).and_then(|v| v.checked_add(1u128 << s)).expect("no overflow");
        if remaining == 0 {
            word.push(self.total - s);
            self.walk(word, self.total, next);
            word.pop();
        } else {
            for a in 1..=self.total - s - remaining {
                word.push(a);
                self.walk(word, s + a, next);
                word.pop();
            }
        }
    }
}

/// The strict-record endpoints of the central words of depth `n`, with their multiplicities in
/// order of first use, then the number of central words and the number of shortcut steps replayed.
pub fn central_records(n: u64) -> (Vec<(BigUint, u64)>, u64, u64) {
    assert!((1..=30).contains(&n), "depth out of the range of the checked arithmetic");
    let total = 2 * n;
    let q = 3u128.pow(u32::try_from(n).expect("small"));
    let modulus = 1u128 << (total + 1);
    // The inverse of the odd number q modulo 2^128 by Newton's iteration, then reduced.
    let mut inv = q;
    for _ in 0..7 {
        inv = inv.wrapping_mul(2u128.wrapping_sub(q.wrapping_mul(inv)));
    }
    inv %= modulus;
    assert!(q.checked_mul(inv).expect("no overflow") % modulus == 1);
    let mut walk = Walk { n, total, q, modulus, inv, counts: Vec::new(), index: HashMap::new(), words: 0, steps: 0 };
    walk.walk(&mut Vec::new(), 0, 0);
    assert!(BigUint::from(walk.words) == comb(total - 1, n - 1));
    let counts = walk.counts.into_iter().map(|(y, c)| (BigUint::from(y), c)).collect();
    (counts, walk.words, walk.steps)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    fn hex(text: &str) -> String {
        Sha256::digest(text.as_bytes()).iter().map(|b| format!("{b:02x}")).collect()
    }

    /// Values recorded from the Python functions on 2026-12-02.
    #[test]
    fn shortcut_map_and_central_records_match_python() {
        assert_eq!((T(&BigUint::from(7u8)), T(&BigUint::from(10u8))), (BigUint::from(11u8), BigUint::from(5u8)));
        let (counts, words, steps) = central_records(2);
        assert_eq!((counts, words, steps), (vec![(BigUint::from(11u8), 1)], 3, 12));
        let (counts, words, steps) = central_records(3);
        let head: Vec<u64> = counts.iter().map(|(y, _)| u64::try_from(y).unwrap()).collect();
        assert_eq!((head, words, steps), (vec![37, 5, 49, 11], 10, 60));
        let (counts, words, steps) = central_records(4);
        let head: Vec<u64> = counts.iter().take(6).map(|(y, _)| u64::try_from(y).unwrap()).collect();
        assert_eq!((head, counts.len(), words, steps), (vec![5, 43, 119, 109, 19, 95], 15, 35, 280));
    }

    #[test]
    fn coefficient_model_matches_python() {
        let (model, masses, survival) = coefficient_model(DEFAULT_CLOCK);
        assert_eq!(masses[&2].to_string(), "1/2");
        assert_eq!(masses[&5].to_string(), "1/8");
        assert_eq!(survival[&16].to_string(), "1057/16384");
        assert_eq!((masses.len(), survival.len()), (1023, 1025));
        assert_eq!(model.truncated_mean.len(), 618);
        assert_eq!(hex(&model.truncated_mean), "1fd2a0f435aacb8f511a32ac874a51330c1e6824676a38c9ce64c1c5d05e3115");
        assert!(model.mean_remainder_bound.starts_with("14878156471976116959"));
        assert_eq!(hex(&model.mean_remainder_bound), "00df1032eee69d3e2e1944d4e0b8f93fc266453652021cc57a65cd3e21810463");
        assert_eq!((model.rational_tail_checks, model.rows.len()), (128, 47));
    }
}
