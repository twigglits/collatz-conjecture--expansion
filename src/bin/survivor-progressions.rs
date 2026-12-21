//! Exact finite checks for docs/SURVIVOR-PROGRESSIONS.md and
//! docs/RATIONAL-CYCLE-DENOMINATORS.md.
//! Bit zero is the earliest step. The small fixed ranges keep all intermediate
//! values in i128. No floating point or asymptotic thresholds are used.

fn inverse(x: i128, m: i128) -> i128 {
    let (mut a, mut b) = (x.rem_euclid(m), m);
    let (mut u, mut v) = (1, 0);
    while b != 0 {
        let q = a / b;
        (a, b) = (b, a % b);
        (u, v) = (v, u - q * v);
    }
    assert_eq!(a, 1);
    u.rem_euclid(m)
}

fn centered(x: i128, m: i128) -> i128 {
    (x + m / 2).rem_euclid(m) - m / 2
}

fn iterate(mut n: i128, steps: u32) -> (u32, i128, bool) {
    let start = n;
    let mut word = 0;
    let mut survives = true;
    for i in 0..steps {
        if n % 2 == 1 {
            word |= 1 << i;
            n = 3 * n + 1;
        }
        n /= 2;
        survives &= n >= start;
    }
    (word, n, survives)
}

// 2^steps T^steps(n) = 3^weight n + offset on this word.
fn offset(mut word: u32) -> i128 {
    let mut c = 0;
    while word != 0 {
        c = 3 * c + (1_i128 << word.trailing_zeros());
        word &= word - 1;
    }
    c
}

fn source(word: u32, steps: u32) -> i128 {
    let m = 1_i128 << steps;
    (-offset(word) * inverse(3_i128.pow(word.count_ones()), m)).rem_euclid(m)
}

// Compare an entire period predicted from words with direct positive iterates.
// Also test the return filters using f(x)=x and f(x)=x^2+1.
fn progressions() -> (usize, usize) {
    let (mut starts, mut returns) = (0, 0);
    for (base, d, b) in [(0, 0, 1), (7, 3, 5), (27, 10, 1), ((1 << 30) - 1, 30, 625)] {
        let (prefix, endpoint, stays) = iterate(base, d);
        assert!(stays);
        assert_eq!(source(prefix, d), base);
        let scale = 3_i128.pow(prefix.count_ones());
        let a0 = 41;
        let a = endpoint + scale * a0;
        let q = scale * b;
        for steps in [12, 16] {
            let period = 1_i128 << steps;
            let inv_q = inverse(q, period);
            let s = steps / 2;
            let mut seen = vec![false; period as usize];
            for w in 0..period as u32 {
                let y = ((source(w, steps) - a) * inv_q).rem_euclid(period);
                assert!(!std::mem::replace(&mut seen[y as usize], true));
                let n = base + ((a0 + b * y) << d);
                let (u, mid, _) = iterate(n, d);
                assert_eq!(u, prefix);
                assert_eq!(mid, a + q * y);
                let (actual, end, _) = iterate(mid, steps);
                assert_eq!(actual, w);
                assert_eq!(end << steps, 3_i128.pow(w.count_ones()) * mid + offset(w));
                let suffix = w >> (steps - s);
                for j in 1..=suffix.count_ones().min(4) {
                    let m = 3_i128.pow(j);
                    let r = (offset(suffix) * inverse(1 << s, m)).rem_euclid(m);
                    assert_eq!(end % m, r);
                    let inv = inverse(b << d, m);
                    for target in [r, r * r + 1] {
                        let y0 = ((target - base - (a0 << d)) * inv).rem_euclid(m);
                        assert_eq!(y % m == y0, n % m == target % m);
                        if y % m == y0 {
                            let z = (y - y0) / m;
                            assert_eq!(mid, a + q * y0 + q * m * z);
                            returns += 1;
                        }
                    }
                }
                starts += 1;
            }
            assert!(seen.into_iter().all(|b| b));
        }
    }
    (starts, returns)
}

// Verify the decomposition of the endpoint displacement test in §7.2.
// Compare all three tests together with a single direct congruence.
fn displacements() -> (usize, usize) {
    let mut checked = 0;
    let mut drops = 0;
    for (base, d, t) in [(0_i128, 0, 16), (7, 3, 13), (27, 10, 12)] {
        let s = 5;
        for y in 0..1_i128 << t {
            let n = base + ((41 + y) << d);
            let (_, end, _) = iterate(n, d + t);
            let (_, _, survives) = iterate(n, d + t - 1);
            for (l, j, aux) in [(1, 1, 5_i128), (2, 2, 7), (3, 1, 35)] {
                let two = 1_i128 << l;
                let three = 3_i128.pow(j);
                let full = two * three * aux;
                let (_, start, _) = iterate(n, d + l);
                let length = t - l - s;
                let (middle, z, _) = iterate(start, length);
                let (suffix, _, _) = iterate(z, s);
                let h = suffix.count_ones();
                if h < j {
                    continue;
                }
                let end3 = offset(suffix) * inverse(1 << s, three);
                let factor = 3_i128.pow(h);
                let scaled = 3_i128.pow(middle.count_ones()) * start;
                let (extra, _, _) = iterate(end, l);
                for target in [0, -1, 4] {
                    let expected = n + target;
                    let binary_ok = extra == iterate(expected.rem_euclid(two), l).0;
                    let ternary_ok = (expected - end3) % three == 0;
                    let required = (((expected << (length + s)) - (offset(suffix) << length))
                        * inverse(factor, aux)
                        - scaled)
                        .rem_euclid(aux);
                    let other_ok = offset(middle) % aux == required;
                    assert_eq!(
                        (end - expected) % full == 0,
                        binary_ok && ternary_ok && other_ok
                    );
                    if target == 0 && survives && end < n && (end - expected) % full == 0 {
                        drops += 1;
                    }
                    checked += 1;
                }
            }
        }
    }
    (checked, drops)
}

// Reverse each eligible mixed pair. Compare its predicted phase increment
// with the change of source, and recheck every height of the new word.
fn pair_swaps() -> usize {
    let mut checks = 0;
    let t = 16;
    let period = 1_i128 << t;
    for w in 0..period as u32 {
        let height = |bits: u32, i: u32| 3_i128.pow((bits & ((1_u32 << i) - 1)).count_ones());
        if !(1..=t).all(|i| height(w, i) > 1 << i) {
            continue;
        }
        for (q, h, aux, g) in [
            (1, 1, 1, 0),
            (5 * 3_i128.pow(20), -11, 1, 0),
            (5 * 3_i128.pow(20), 7, 35, 3),
            (1, 0, 25, 10),
        ] {
            let freq = h * inverse(q, period);
            let mut i = 0;
            while i + 1 < t {
                let binary = period >> i;
                let m = aux * binary;
                let a = height(w, i);
                let r = centered(
                    aux * h * inverse(q * 3 * a, binary)
                        - g * period * 3_i128.pow(w.count_ones()) * inverse(3 * a, m),
                    m,
                );
                assert_ne!(r, 0);
                if 16 * r.abs() < m || a <= 2 << i {
                    i += 1;
                    continue;
                }
                let pair = (w >> i) & 3;
                if pair == 1 || pair == 2 {
                    let swapped = w ^ (3 << i);
                    assert!((1..=t).all(|j| height(swapped, j) > 1 << j));
                    let diff = aux * freq * (source(w, t) - source(swapped, t))
                        + g * period * (offset(w) - offset(swapped));
                    let sign = if pair == 1 { 1 } else { -1 };
                    assert_eq!((diff - sign * (r << i)).rem_euclid(aux * period), 0);
                    checks += 1;
                }
                i += 2;
            }
        }
    }
    checks
}

// Follow an original integer representative up to its count threshold,
// including paths on which it has already left the centered interval.
fn quiet_stretches() -> usize {
    let mut checks = 0;
    let depth = 18;
    for (cap, z, aux) in [
        (5, -17, 1),
        (6, 19, 1),
        (7, -5, 1),
        (9, 1, 1),
        (7, 47, 5),
        (8, -31, 7),
    ] {
        let h = 3_i128.pow(cap) * z;
        assert!(8 * h.abs() < aux << depth);
        for w in 0_u32..(1 << (depth - 2)) {
            let mut crossing = None;
            let mut run = None;
            for i in 0..=depth - 2 {
                let n = (w & ((1 << i) - 1)).count_ones();
                if n > cap {
                    break;
                }
                let m = aux << (depth - i);
                let q = centered(h * inverse(3_i128.pow(n), m), m);
                let original = 3_i128.pow(cap - n) * z;
                assert_eq!(q, centered(original, m));
                if original.abs() < m {
                    crossing = None;
                    run = None;
                    continue;
                }
                let first = *crossing.get_or_insert(i);
                assert!(original.abs() < m << (i - first + 1));
                if 8 * q.abs() >= m {
                    run = None;
                    continue;
                }
                let (j, nj, qj, delta, mj) = *run.get_or_insert((i, n, q, original - q, m));
                let factor = 3_i128.pow(n - nj);
                assert_eq!(qj, factor * q);
                assert_ne!(delta, 0);
                assert_eq!(delta % (mj * factor), 0);
                assert!(n - nj < 2 + j - first);
                if n > nj {
                    checks += 1;
                }
            }
        }
    }
    checks
}

// Check the signed lift in (12) directly for varied depths and units.
// Then sum the conditional moment over the entire comparison law on S.
fn ternary_digits() -> (usize, usize) {
    let (mut lifts, mut moments) = (0, 0);
    for u in 1..=7 {
        let modulus = 3_i128.pow(u);
        let mut x = 1;
        let mut order = 0;
        loop {
            x = 2 * x % modulus;
            order += 1;
            if x == 1 {
                break;
            }
        }
        assert_eq!(order, 2 * modulus / 3);
        for depth in (u + 12)..=(u + 30) {
            for aux in [1_i128, 5, 35] {
                let initial = aux << depth;
                for z in (-127_i128..=127).filter(|z| z % 2 != 0 && z % 3 != 0) {
                    let seed = (-z * inverse(initial, modulus)).rem_euclid(modulus);
                    for j in 0..u {
                        let m = initial >> j;
                        assert!(24 * z.abs() < m);
                        for d in 1..=j + 1 {
                            let denom = 3_i128.pow(d);
                            let q = centered(z * inverse(denom, m), m);
                            let lift = (denom * q - z) / m;
                            assert_eq!(denom * q, z + m * lift);
                            assert_eq!((lift - (seed << j)) % denom, 0);
                            if 8 * q.abs() < m {
                                assert!(6 * lift.abs() < denom);
                            }
                            lifts += 1;
                        }
                    }
                }
            }
        }
        for word in 0_u32..1 << u {
            let r = word.count_ones();
            let mut sum = 0_i128;
            for seed in 0..modulus {
                let mut denom = 1;
                let mut successes = 0;
                for j in 0..u {
                    if word & (1 << j) != 0 {
                        denom *= 3;
                        if 6 * centered(seed << j, denom).abs() >= denom {
                            successes += 1;
                        }
                    }
                }
                sum += 1 << (r - successes);
            }
            assert!(sum <= 3_i128.pow(u - r) * 4_i128.pow(r));
            moments += 1;
        }
    }
    (lifts, moments)
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a.rem_euclid(b));
    }
    a
}

// The earliest parity is the low bit. Check the rotation identity and the
// denominator with a direct orbit, taking representatives in the upper
// half of a binary period. Only eligible lengths have a first drop.
fn denominators() -> (usize, usize) {
    let (mut cycles, mut reduced) = (0, 0);
    for n in 2..=21 {
        let period = 1_i128 << n;
        let Some(k) = (1..n).find(|&r| {
            let power = 3_i128.pow(r);
            period / 2 < power && power < period
        }) else {
            continue;
        };
        let delta = period - 3_i128.pow(k);
        for w in 0_u32..1 << (n - 1) {
            if w.count_ones() != k
                || !(1..n).all(|i| 3_i128.pow((w & ((1 << i) - 1)).count_ones()) > 1 << i)
            {
                continue;
            }
            let start = source(w, n);
            if start < period / 2 {
                continue;
            }
            let (actual, end, _) = iterate(start, n);
            assert_eq!(actual, w);
            let c = offset(w);
            let common = gcd(c, delta);
            assert_eq!(gcd((end - start).abs(), delta), common);
            let mut word = w;
            let mut num = c;
            for i in 1..=n {
                let first = word & 1;
                word = (word >> 1) | (first << (n - 1));
                let next = offset(word);
                assert_eq!(
                    2 * next,
                    3_i128.pow(first) * num + i128::from(first) * delta
                );
                assert_eq!(gcd(next, delta), common);
                if i < n {
                    assert!(next > c);
                    assert_ne!(word, w);
                }
                num = next;
            }
            assert_eq!(word, w);
            assert_eq!(num, c);
            cycles += 1;
            if common > 1 {
                reduced += 1;
            }
        }
    }
    (cycles, reduced)
}

// Inclusion-exclusion for X divisible by b. "factors" are the distinct
// primes of Delta/b no larger than z. Return the signed truncated sum
// and the number of stopped terms supported on this individual X.
fn truncated_sieve(x: i128, z: i128, d: i128, factors: &[i128]) -> (i128, i128) {
    if x % d != 0 {
        return (0, 0);
    }
    if d > z {
        assert!(d <= z * z);
        return (0, 1);
    }
    let Some((&p, rest)) = factors.split_first() else {
        return (1, 0);
    };
    let (skip, left) = truncated_sieve(x, z, d, rest);
    let (take, right) = truncated_sieve(x, z, d * p, rest);
    (skip - take, left + right)
}

fn sieve_checks() -> usize {
    // Include repeated primes, and cases where a prime of b reappears
    // in Delta/b. All divisibility patterns occur among divisors of Delta.
    let primes = [5, 7, 11, 13, 17, 19];
    let mut divisors = vec![1_i128];
    for &p in &primes {
        for i in 0..divisors.len() {
            divisors.push(divisors[i] * p);
            if p <= 7 {
                divisors.push(divisors[i] * p * p);
            }
        }
    }
    let delta = *divisors.iter().max().unwrap();
    let mut stopped = 0;
    for &b in &divisors {
        for z in [11, 37, 79, 400, 10000] {
            let factors: Vec<_> = primes
                .iter()
                .copied()
                .filter(|p| *p <= z && (delta / b) % p == 0)
                .collect();
            for &x in &divisors {
                if x % b != 0 {
                    continue;
                }
                let (sum, error) = truncated_sieve(x / b, z, 1, &factors);
                let exact = i128::from(factors.iter().all(|p| x % (p * b) != 0));
                assert!((sum - exact).abs() <= error);
                if z >= 19 {
                    assert_eq!(exact, i128::from(gcd(x, delta) == b));
                }
                if error != 0 {
                    stopped += 1;
                }
            }
        }
    }
    stopped
}

fn main() {
    let (starts, returns) = progressions();
    println!("{starts} direct starts, {returns} matching return filters");
    let (checked, drops) = displacements();
    println!("{checked} displacement tests, {drops} return congruences at first descent");
    println!("{} mixed-pair swaps", pair_swaps());
    println!(
        "{} quiet extensions with positive count change",
        quiet_stretches()
    );
    let (cycles, reduced) = denominators();
    println!("{cycles} rational cycles, {reduced} with nontrivial cancellation");
    println!("{} sieve cases with a stopped term", sieve_checks());
    let (lifts, moments) = ternary_digits();
    println!("{lifts} signed lifts, {moments} exact conditional moments");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn progression_and_return() {
        let (starts, returns) = progressions();
        assert_eq!(starts, 4 * ((1 << 12) + (1 << 16)));
        assert!(returns > 0);
    }

    #[test]
    fn combined_modulus() {
        let (checked, drops) = displacements();
        assert!(checked > 0 && drops > 0);
    }

    #[test]
    fn swap_phase() {
        assert!(pair_swaps() > 0);
    }

    #[test]
    fn crossing() {
        assert!(quiet_stretches() > 0);
    }

    #[test]
    fn rational_cycles() {
        let (cycles, reduced) = denominators();
        assert!(cycles > reduced && reduced > 0);
        assert!(sieve_checks() > 0);
    }

    #[test]
    fn digit_comparison() {
        let (lifts, moments) = ternary_digits();
        assert!(lifts > 0);
        assert_eq!(moments, 254);
    }
}
