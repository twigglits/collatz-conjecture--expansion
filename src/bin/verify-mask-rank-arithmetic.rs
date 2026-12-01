//! Exact finite replay of the mechanical-rank congruence. The general modular
//! algebra is proved in Lean; this checks finite instances only. It replaced
//! `verify_mask_rank_arithmetic.py` and prints the same JSON.

#[path = "../mask_replay.rs"]
mod mask_replay;

use mask_replay::{gcd, gcd_big, json_integer, numerator, pow2, pow3, print_report, require};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::Serialize;
use serde_json::Number;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

struct Data {
    s: usize,
    d: BigUint,
    z: BigUint,
    base: Vec<usize>,
    entries: BTreeMap<usize, (usize, BigUint)>,
    powers: Vec<BigUint>,
    c: BigUint,
    kappa: BigUint,
    w: BigUint,
}

/// Inverse of `a` modulo `m` (a Python `pow(a, -1, m)`), in 0..m.
fn mod_inverse(a: &BigUint, m: &BigUint) -> BigUint {
    let (m_int, mut r0, mut r1) = (BigInt::from(m.clone()), BigInt::from(m.clone()), BigInt::from(a.clone()));
    let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
    while !r1.is_zero() {
        let q = &r0 / &r1;
        (r0, r1) = (r1.clone(), &r0 - &q * &r1);
        (t0, t1) = (t1.clone(), &t0 - &q * &t1);
    }
    require(r0.is_one(), "invertible");
    let t = ((t0 % &m_int) + &m_int) % &m_int;
    t.to_biguint().expect("nonnegative")
}

fn rank_data(k: usize, total: usize) -> Data {
    require(k > 1 && 3 * k <= 2 * total && 2 * total < 4 * k, "mechanical count range");
    require(gcd(k, total) == 1, "coprime count hypothesis");
    let (two_n, three_k) = (pow2(total), pow3(k));
    require(two_n > three_k.clone() + 1_u8, "positive nontrivial denominator");
    let denominator = two_n - three_k;
    let lower: Vec<usize> = (0..k).map(|i| (i + 1) * total / k - i * total / k).collect();
    let mut base = lower[1..].to_vec();
    base.push(lower[0]);
    require(base[0] == 2 && base[k - 1] == 1, "common cut after lower symbol zero");
    let count = 2 * k - total;
    let mut prefix = 0_usize;
    let mut entries = BTreeMap::new();
    let mut three = pow3(k - 1);
    for (i, &h) in base.iter().enumerate() {
        let rank = (i + 1) * total % k;
        require(k * prefix + rank + k == total * (i + 1), "exact floor phase");
        require((h == 1) == (rank < count), "eligible rank interval");
        if h == 1 {
            require(i > 0 && base[i - 1] == 2 && prefix > 0, "disjoint eligible pair");
            let coefficient = &three << (prefix - 1);
            require(total * (k - 1 - i) + k * (prefix - 1) + rank == k * (total - 2), "rank exponent identity");
            entries.insert(rank, (i, coefficient));
        }
        prefix += h;
        three /= 3_u8;
    }
    require(entries.keys().copied().eq(0..count), "rank permutation is complete");
    // q = total^-1 mod k, found by search.
    let q = (1..k).find(|q| q * total % k == 1).expect("inverse exists");
    let t = (q * total - 1) / k;
    require(q * total == k * t + 1, "Bezout determinant");
    let two = BigUint::from(2_u8);
    let inv3q = mod_inverse(&BigUint::from(3_u8).modpow(&BigUint::from(q), &denominator), &denominator);
    let z = two.modpow(&BigUint::from(t), &denominator) * inv3q % &denominator;
    let zpow = |e: usize| z.modpow(&BigUint::from(e), &denominator);
    require(2_u8 * zpow(k) % &denominator == BigUint::one(), "first count root");
    require(3_u8 * zpow(total) % &denominator == BigUint::one(), "second count root");
    require(4_u8 * zpow(count) % &denominator == BigUint::from(3_u8) % &denominator, "interval root");
    let kappa = pow2(total - 2);
    require(entries[&0].1 == kappa, "explicit rank-zero coefficient");
    let mut powers = Vec::new();
    let mut power = BigUint::one();
    for rank in 0..count {
        powers.push(power.clone());
        require(&entries[&rank].1 % &denominator == &kappa * &power % &denominator, "rank coefficient");
        power = power * &z % &denominator;
    }
    let geometric = powers.iter().sum::<BigUint>() % &denominator;
    // 4 (1 - z) is congruent to 4 (D + 1 - z).
    let one_minus_z = &denominator + 1_u8 - &z;
    require(4_u8 * &one_minus_z * &geometric % &denominator == BigUint::one(), "geometric inverse");
    let coefficients: BigUint = entries.values().map(|(_, c)| c).sum();
    require(&coefficients % &denominator == &kappa * &geometric % &denominator, "coefficient sum");
    require(gcd_big(coefficients.clone(), denominator.clone()).is_one(), "total coefficient is a unit");
    let weight = numerator(&base);
    require(weight == &denominator + 4_u8 * &coefficients, "old normal form agrees");
    Data { s: count, d: denominator, z, base, entries, powers, c: coefficients, kappa, w: weight }
}

fn edited_word(data: &Data, bits: &[bool]) -> Vec<usize> {
    let mut word = data.base.clone();
    for (rank, &chosen) in bits.iter().enumerate() {
        if chosen {
            let i = data.entries[&rank].0;
            (word[i - 1], word[i]) = (1, 2);
        }
    }
    word
}

fn check_mask(data: &Data, bits: &[bool]) -> bool {
    require(bits.len() == data.s, "mask length");
    let word = edited_word(data, bits);
    let (mut selected, mut polynomial, mut digit_polynomial) = (BigUint::zero(), BigUint::zero(), BigUint::zero());
    for (rank, &chosen) in bits.iter().enumerate() {
        digit_polynomial += (if chosen { 3_u8 } else { 4_u8 }) * &data.powers[rank];
        if chosen {
            selected += &data.entries[&rank].1;
            polynomial += &data.powers[rank];
        }
    }
    let d = &data.d;
    let weight = numerator(&word);
    require(&weight + &selected == data.w, "independent edited numerator");
    require(&weight + &selected == d + 4_u8 * &data.c, "integer mask equation");
    require(&selected % d == &data.kappa * &polynomial % d, "selected rank sum");
    let integral = (&weight % d).is_zero();
    require(integral == (&digit_polynomial % d).is_zero(), "digit equation equivalence");
    let normalized = (d + 1_u8 - &data.z) * &polynomial % d == BigUint::one();
    require(integral == normalized, "normalized target-one equivalence");
    integral
}

#[derive(Serialize)]
struct Coverage {
    moduli: [usize; 2],
    unit_sequences: usize,
    growth_stages: usize,
}

fn bounded_modulus_checks() -> Coverage {
    let (mut sequences, mut stages) = (0, 0);
    for modulus in 2..=80 {
        let units: Vec<usize> = (1..modulus).filter(|&a| gcd(a, modulus) == 1).collect();
        for mode in 0..3 {
            let mut reachable = BTreeSet::from([0_usize]);
            for index in 0..modulus - 1 {
                let a = units[(index * index + 7 * mode * index + mode) % units.len()];
                let mut next: BTreeSet<usize> = reachable.clone();
                next.extend(reachable.iter().map(|x| (x + a) % modulus));
                require(next.len() >= modulus.min(reachable.len() + 1), "unit translation grows every proper subset");
                reachable = next;
                stages += 1;
            }
            require(reachable.len() == modulus, "M-1 unit coefficients cover Z/M");
            sequences += 1;
        }
    }
    Coverage { moduli: [2, 80], unit_sequences: sequences, growth_stages: stages }
}

#[derive(Serialize)]
struct Larger {
    k: usize,
    #[serde(rename = "N")]
    n: usize,
    s: usize,
    selected_masks_checked: usize,
}

#[derive(Serialize)]
struct SmallPrime {
    k: usize,
    #[serde(rename = "N")]
    n: usize,
    #[serde(rename = "D")]
    d: Number,
    modulus: usize,
    z_mod_11: usize,
    order_mod_11: usize,
    rank_selection: Vec<bool>,
    word: Vec<usize>,
    #[serde(rename = "W")]
    w: Number,
    #[serde(rename = "W_mod_11")]
    w_mod_11: Number,
    #[serde(rename = "W_mod_D")]
    w_mod_d: Number,
    digit_polynomial_at_6: usize,
    polynomial_degree: usize,
}

#[derive(Serialize)]
struct Report {
    all_exact_checks_passed: bool,
    noncritical_and_critical_count_pairs_k_through_80: usize,
    critical_count_pairs_k_through_512: usize,
    individual_rank_coefficients_checked_in_those_ranges: usize,
    exhaustive_critical_pairs_k_through_36: Vec<[usize; 2]>,
    exhaustive_masks_rejected: usize,
    additional_selected_masks_rejected: usize,
    mechanical_gcd_checks_k_through_200: usize,
    larger_counts: Vec<Larger>,
    small_prime_limitation: SmallPrime,
    bounded_modulus_coverage: Coverage,
    seconds: f64,
    scope: &'static str,
}

fn replay() -> Report {
    let started = Instant::now();
    let (mut all_pairs, mut critical_pairs, mut rank_coefficients, mut mask_checks) = (0, 0, 0, 0);
    for k in 2..=80_usize {
        for total in (3 * k + 1) / 2..2 * k {
            if gcd(k, total) != 1 || pow2(total) <= pow3(k) {
                continue;
            }
            let data = rank_data(k, total);
            all_pairs += 1;
            rank_coefficients += data.s;
            for mode in 0..4 {
                let bits: Vec<bool> = (0..data.s).map(|j| match mode {
                    0 => false,
                    1 => true,
                    2 => j % 2 == 0,
                    _ => (j * j + 3 * j + k) % 7 < 3,
                }).collect();
                require(!check_mask(&data, &bits), "finite selected mask is nonintegral");
                mask_checks += 1;
            }
        }
    }

    let mut exhaustive_masks = 0;
    let mut exhaustive_pairs = Vec::new();
    for k in 2..=512_usize {
        let total = pow3(k).bits() as usize;
        if gcd(k, total) != 1 {
            continue;
        }
        let data = rank_data(k, total);
        critical_pairs += 1;
        rank_coefficients += data.s;
        if k <= 36 {
            for m in 0..1_u64 << data.s {
                let bits: Vec<bool> = (0..data.s).map(|j| m >> (data.s - 1 - j) & 1 == 1).collect();
                require(!check_mask(&data, &bits), "finite exhaustive mask is nonintegral");
                exhaustive_masks += 1;
            }
            exhaustive_pairs.push([k, total]);
        }
    }

    let mut repeated_checks = 0;
    for k in 2..=200_usize {
        let total = pow3(k).bits() as usize;
        let g = gcd(k, total);
        let lower: Vec<usize> = (0..k).map(|i| (i + 1) * total / k - i * total / k).collect();
        let mut base = lower[1..].to_vec();
        base.push(lower[0]);
        let denominator = pow2(total) - pow3(k);
        let primitive = pow2(total / g) - pow3(k / g);
        let weight = numerator(&base);
        require(weight >= denominator && ((&weight - &denominator) % 4_u8).is_zero(), "repeated coefficient sum");
        let coefficients = (&weight - &denominator) / 4_u8;
        let expected = &denominator / &primitive;
        require(gcd_big(weight, denominator.clone()) == expected, "mechanical numerator gcd");
        require(gcd_big(coefficients, denominator) == expected, "repeated coefficient gcd");
        repeated_checks += 1;
    }

    let mut larger = Vec::new();
    for (k, total) in [(193, 306), (2966, 4701)] {
        let data = rank_data(k, total);
        for mode in 0..4 {
            let bits: Vec<bool> = (0..data.s).map(|j| (j * (mode + 1) + j * j + mode) % 11 < 3 + mode).collect();
            require(!check_mask(&data, &bits), "larger finite mask is nonintegral");
            mask_checks += 1;
        }
        larger.push(Larger { k, n: total, s: data.s, selected_masks_checked: 4 });
    }

    let data = rank_data(11, 18);
    let bits = [false, true, false, true];
    require(!check_mask(&data, &bits), "small-prime witness fails full divisibility");
    let word = edited_word(&data, &bits);
    let weight = numerator(&word);
    let eleven = BigUint::from(11_u8);
    let z_mod_11 = &data.z % &eleven;
    require(
        (&data.d % &eleven).is_zero() && z_mod_11 == BigUint::from(6_u8) && (&weight % &eleven).is_zero(),
        "small prime passes",
    );
    let order = (1..11_usize).find(|d| 6_usize.pow(*d as u32) % 11 == 1).expect("order exists");
    require(order == 10 && 4 + 3 * 6 + 4 * 6 * 6 + 3 * 6 * 6 * 6 == 814, "short polynomial arithmetic");

    Report {
        all_exact_checks_passed: true,
        noncritical_and_critical_count_pairs_k_through_80: all_pairs,
        critical_count_pairs_k_through_512: critical_pairs,
        individual_rank_coefficients_checked_in_those_ranges: rank_coefficients,
        exhaustive_critical_pairs_k_through_36: exhaustive_pairs,
        exhaustive_masks_rejected: exhaustive_masks,
        additional_selected_masks_rejected: mask_checks,
        mechanical_gcd_checks_k_through_200: repeated_checks,
        larger_counts: larger,
        small_prime_limitation: SmallPrime {
            k: 11, n: 18, d: json_integer(&data.d), modulus: 11, z_mod_11: 6, order_mod_11: order,
            rank_selection: bits.to_vec(), word, w: json_integer(&weight),
            w_mod_11: json_integer(&(&weight % &eleven)), w_mod_d: json_integer(&(&weight % &data.d)),
            digit_polynomial_at_6: 814, polynomial_degree: 3,
        },
        bounded_modulus_coverage: bounded_modulus_checks(),
        seconds: started.elapsed().as_secs_f64(),
        scope: "Finite exact corroboration. The modular implications and exponent bridge are kernel checked separately. Full mechanical reindexing, the repeated-word gcd corollary, and bounded-modulus coverage are written arguments. No unrestricted all-period mask exclusion follows.",
    }
}

fn main() {
    print_report(&replay());
}
