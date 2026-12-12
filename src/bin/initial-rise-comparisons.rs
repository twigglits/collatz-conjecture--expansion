//! Exact integer checks for docs/INITIAL-RISE-COMPARISONS.md.
//! The two computations of the offset counts use the binary word tree
//! and the actual progression 3^t modulo 2^D, respectively.
use std::collections::BTreeMap;

const MAX_DEPTH: u32 = 26;

// Sorted union of B and 3B + 2^depth. Both lists are increasing.
fn extend(b: &[i64], depth: u32) -> Vec<i64> {
    assert!(depth < MAX_DEPTH);
    let mut next = Vec::with_capacity(2 * b.len());
    let (mut i, mut j) = (0, 0);
    while i < b.len() || j < b.len() {
        let low = b.get(i).copied().unwrap_or(i64::MAX);
        let high = b.get(j).map_or(i64::MAX, |a| 3 * a + (1 << depth));
        let v = low.min(high);
        next.push(v);
        if low == v {
            i += 1;
        }
        if high == v {
            j += 1;
        }
    }
    next
}

// Evaluate a shortcut cylinder using its positive representative.
fn shortcut(mut x: u128, d: u32) -> (u128, u32) {
    let mut count = 0;
    for _ in 0..d {
        if x & 1 == 1 {
            x = 3 * x + 1;
            count += 1;
        }
        x /= 2;
    }
    (x, count)
}

// Return distinct offsets and the number of exponents whose two-step
// shorter rise merges with compensated odd counts by this clock.
fn powers(d: u32) -> (Vec<i64>, usize) {
    assert!((3..=18).contains(&d));
    let mut classes: BTreeMap<i64, Vec<u32>> = BTreeMap::new();
    let mask = (1u128 << (d + 1)) - 1;
    let mut v = 3u128;
    let mut pairs = 0;
    let mut tested = 0;
    for _ in 0..1usize << (d - 2) {
        let u = (9 * v) & mask;
        let (end, p) = shortcut(u - 1, d);
        let (other, q) = shortcut(v - 1, d);
        let b = ((end << d) as i128) - (3u128.pow(p) * u) as i128;
        let b2 = ((other << d) as i128) - (3u128.pow(q) * v) as i128;
        if end % 2 == 1 {
            tested += 1;
            let weights = classes.entry(i64::try_from(b).unwrap()).or_default();
            assert!(!weights.contains(&p));
            weights.push(p);
            if p + 2 == q && b == b2 {
                pairs += 1;
            }
        }
        v = u;
    }
    assert_eq!(v, 3);
    assert_eq!(tested, 1usize << (d - 3));
    assert!(classes.len() + pairs <= tested);
    (classes.into_keys().collect(), pairs)
}

fn power3(mut t: u64, mask: u128) -> u128 {
    let (mut base, mut val) = (3, 1);
    while t > 0 {
        if t & 1 == 1 {
            val = (val * base) & mask;
        }
        base = (base * base) & mask;
        t >>= 1;
    }
    val
}

// Least odd exponent giving 3^t = -5 modulo 2^(length+1).
fn long_example(length: u32) -> u64 {
    assert!((4..=48).contains(&length));
    let mut t = 1;
    for k in 3..=length {
        let mask = (1u128 << (k + 1)) - 1;
        if (power3(t, mask) + 5) & mask != 0 {
            t += 1u64 << (k - 2);
        }
        assert_eq!((power3(t, mask) + 5) & mask, 0);
    }
    assert!(t % 2 == 1 && t < 1u64 << (length - 1));
    let u = power3(t, (1u128 << (length + 1)) - 1);
    let (end, p) = shortcut(u - 1, length);
    assert_eq!(end % 2, 1);
    assert_eq!(p, length - 3);
    assert_eq!(
        (end + 1) << length,
        3u128.pow(p) * u + 15 * 3u128.pow(length - 4)
    );
    t
}

fn main() {
    let mut values = vec![-1];
    println!("D words distinct_offsets balanced_pairs_when_checked");
    for d in 3..=MAX_DEPTH {
        if d > 3 {
            values = extend(&values, d - 1);
        }
        let pairs = if d <= 18 {
            let (from_powers, pairs) = powers(d);
            assert_eq!(values, from_powers);
            pairs.to_string()
        } else {
            String::from("-")
        };
        println!("{d} {} {} {pairs}", 1u64 << (d - 3), values.len());
    }
    println!("post_climb_steps least_t");
    for length in [6, 8, 12, 16, 24, 32, 40, 48] {
        let t = long_example(length);
        assert!(t >= 7);
        println!("{length} {t}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_counts() {
        let mut b = vec![-1];
        for d in 3..=15 {
            if d > 3 {
                b = extend(&b, d - 1);
            }
            let (other, _) = powers(d);
            assert_eq!(b, other);
            assert!(b.windows(2).all(|p| p[0] < p[1]));
        }
    }

    #[test]
    fn power_lifts() {
        for length in 4..=48 {
            let t = long_example(length);
            if length <= 12 {
                let m = 1u128 << (length + 1);
                let mut a = 1;
                for _ in 1..t {
                    a = (3 * a) % m;
                    assert_ne!(a, m - 5);
                }
                assert_eq!((3 * a) % m, m - 5);
            }
        }
    }

    fn odd_path(mut x: u128, n: u32) -> (u128, u32) {
        let mut total = 0;
        for _ in 0..n {
            x = 3 * x + 1;
            let b = x.trailing_zeros();
            x >>= b;
            total += b;
        }
        (x, total)
    }

    // Compare against all actual unit paths of depth n through the given
    // terminal. For n<=8 formula (4) of EXTREMAL-PREDECESSORS caps h at 8.
    fn beaten(y: u128, n: u32, b: u32, x: u128, h: u32) -> bool {
        if n == 0 {
            return (y << h) < (x << b);
        }
        for e in 1..=8 {
            let p = (y << e) - 1;
            if p % 3 == 0 && p % 9 != 0 && beaten(p / 3, n - 1, b + e, x, h) {
                return true;
            }
        }
        false
    }

    #[test]
    fn smaller_rises_match_unit_search() {
        let mut wins = 0;
        let mut cases = 0;
        for t in 2..=8 {
            for m in (1..128u128).step_by(2) {
                let x = (m << t) - 1;
                for n in t..=8 {
                    let (y, h) = odd_path(x, n);
                    let e = h - n;
                    if t <= e || t + 2 < 3 * e {
                        continue;
                    }
                    let earlier = (1..e).any(|d| odd_path((m << (t - d)) - 1, n) == (y, h - d));
                    assert_eq!(earlier, beaten(y, n, 0, x, h), "x={x} n={n}");
                    wins += usize::from(earlier);
                    cases += 1;
                }
            }
        }
        assert!(wins > 0 && cases > 100);
    }

    #[test]
    fn outside_cutoff() {
        let x = 4223;
        let (y, h) = odd_path(x, 8);
        assert_eq!((y, h), (3383, 13));
        assert_eq!(odd_path(16891, 8), (y, 15));
        assert!(16891 < 4 * x);
        for d in 1..7 {
            assert_ne!(odd_path(((x + 1) >> d) - 1, 8), (y, h - d));
        }
    }
}
