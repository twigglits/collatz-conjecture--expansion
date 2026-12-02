//! Items that other Python verifiers imported from `verify_minimum_inverse_locality.py`: `digest`,
//! `save`, `step`, `ordinary`, `paired` and `inverse_tree`. Exact integer arithmetic throughout.
#![allow(dead_code)]

use num_bigint::BigInt;
use num_traits::Zero;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fmt::Write;
use std::fs;
use std::path::Path;

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// The SHA-256 of the file's bytes, as lowercase hexadecimal text.
pub fn digest(path: impl AsRef<Path>) -> String {
    let bytes = fs::read(path).expect("file can be read");
    Sha256::digest(bytes).iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

/// Writes `json.dumps(value, indent=2) + "\n"` to the file (non-ASCII characters escaped as `\uXXXX`) and returns nothing.
pub fn save<T: Serialize + ?Sized>(path: impl AsRef<Path>, value: &T) {
    let text = serde_json::to_string_pretty(value).expect("value serializes") + "\n";
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if c.is_ascii() {
            out.push(c);
        } else {
            let mut units = [0u16; 2];
            for u in c.encode_utf16(&mut units) {
                write!(out, "\\u{u:04x}").unwrap();
            }
        }
    }
    fs::write(path, out).expect("file can be written");
}

/// One Collatz step: `3n+1` for odd `n`, otherwise `n//2` (floor division).
pub fn step(n: &BigInt) -> BigInt {
    if is_odd(n) { n * 3 + 1 } else { n >> 1usize }
}

/// The ordinary Collatz path `[n, step(n), ...]` with `t + 1` entries.
pub fn ordinary(n: &BigInt, t: u64) -> Vec<BigInt> {
    let mut path = vec![n.clone()];
    for _ in 0..t {
        let next = step(path.last().unwrap());
        path.push(next);
    }
    path
}

/// The shortcut path in which an odd step `3n+1` is followed by its halving, cut to `t + 1` entries.
pub fn paired(n: &BigInt, t: u64) -> Vec<BigInt> {
    let t = usize::try_from(t).expect("length fits");
    let mut path = vec![n.clone()];
    while path.len() <= t {
        let n = path.last().unwrap().clone();
        if is_odd(&n) {
            let y: BigInt = &n * 3 + 1;
            path.push(y.clone());
            if path.len() <= t {
                path.push(y >> 1usize);
            }
        } else {
            path.push(n >> 1usize);
        }
    }
    path
}

/// All distinct `(value, even count, odd count)` inverse states of `b` with at most `r` even inputs, with no depth cap.
pub fn inverse_tree(b: &BigInt, r: u64) -> HashSet<(BigInt, u64, u64)> {
    let mut seen = HashSet::new();
    let mut stack = vec![(b.clone(), 0u64, 0u64)];
    let two = BigInt::from(2);
    while let Some((p, e, o)) = stack.pop() {
        if seen.contains(&(p.clone(), e, o)) {
            continue;
        }
        assert!(p > BigInt::zero());
        if e < r {
            stack.push((&p * 2, e + 1, o));
        }
        if &p % 3 == two {
            let parent: BigInt = (&p * 2 - 1) / 3;
            assert!(parent > BigInt::zero() && parent < p);
            stack.push((parent, e, o + 1));
        }
        seen.insert((p, e, o));
    }
    seen
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The values that the functions of `verify_minimum_inverse_locality.py` return, recorded from
    /// Python 3.15.2 on 2026-12-02.
    #[test]
    fn the_functions_match_python() {
        let big = |x: i64| BigInt::from(x);
        let states = |b: BigInt, r: u64| {
            let mut all: Vec<(BigInt, u64, u64)> = inverse_tree(&b, r).into_iter().collect();
            all.sort();
            all
        };
        assert_eq!(ordinary(&big(7), 3), [7, 22, 11, 34].map(BigInt::from));
        assert_eq!(paired(&big(7), 3), [7, 22, 11, 34].map(BigInt::from));
        assert_eq!(paired(&big(7), 4), [7, 22, 11, 34, 17].map(BigInt::from));
        assert_eq!(paired(&big(6), 3), [6, 3, 10, 5].map(BigInt::from));
        assert_eq!([step(&big(-3)), step(&big(-4)), step(&big(-5))], [-8, -2, -14].map(BigInt::from));
        assert_eq!(states(big(1), 1), [(big(1), 0, 0), (big(1), 1, 1), (big(2), 1, 0)]);
        assert_eq!(states(big(8), 0), [(big(3), 0, 2), (big(5), 0, 1), (big(8), 0, 0)]);
        assert_eq!(states(big(1), 6).len(), 57);
        assert_eq!(states(big(1), 6).last(), Some(&(big(64), 6, 0)));
        assert_eq!(states(big(5), 4).len(), 24);
        assert_eq!(states((big(1) << 70usize) + 1, 3).len(), 20);
    }
}
