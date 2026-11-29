//! Finite exact corroboration of CycleLocalLifts.lean, using actual integer edges.

use num_bigint::BigUint;
use serde::Serialize;
use std::collections::BTreeSet;
use std::time::Instant;

fn pow2(h: u32) -> BigUint {
    BigUint::from(1u32) << h
}

fn pow3(k: usize) -> BigUint {
    BigUint::from(3u32).pow(k.try_into().unwrap())
}

fn numerator(word: &[u32]) -> BigUint {
    let (mut total, mut prefix_power) = (BigUint::ZERO, BigUint::from(1u32));
    for &h in word {
        total = 3u32 * total + &prefix_power;
        prefix_power <<= h;
    }
    total
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b != BigUint::ZERO {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

fn accelerated(x: &BigUint) -> (BigUint, u64) {
    let n = 3u32 * x + 1u32;
    let h = n.trailing_zeros().expect("positive 3*x+1");
    (n >> h, h)
}

#[derive(Serialize)]
struct LiftReport {
    odd_count: usize,
    halving_sum: u32,
    two_precision: u32,
    three_precision: u32,
    integral_rational_value: bool,
    integer_edges_close: bool,
}

fn check_word(word: &[u32], a: u32, b: u32) -> LiftReport {
    let (k, total) = (word.len(), word.iter().sum());
    let (two, three) = (pow2(total), pow3(k));
    assert!(
        k > 0 && word.iter().all(|&h| h > 0) && two > three,
        "theorem hypotheses"
    );
    let denominator = &two - three;
    // b >= 0 is enforced by its unsigned type.
    assert!(a > 0, "precision hypotheses");
    let modulus = pow2(a) * BigUint::from(3u32).pow(b);
    let precision = two * &modulus;
    assert_eq!(
        gcd(denominator.clone(), precision.clone()),
        1u32.into(),
        "invertible denominator"
    );
    let inverse = denominator
        .modinv(&precision)
        .expect("invertible denominator");
    assert_eq!(
        &denominator * &inverse % &precision,
        1u32.into(),
        "checked modular inverse"
    );

    let first = numerator(word);
    let mut weights = vec![first.clone()];
    for &h in word {
        let scaled = 3u32 * weights.last().unwrap() + &denominator;
        let current = &scaled >> h;
        assert_eq!(&current << h, scaled, "cyclic numerator identity");
        weights.push(current);
    }
    assert!(
        weights.last() == Some(&first) && weights.iter().all(|w| w.bit(0)),
        "odd numerator closure"
    );
    let lifts: Vec<_> = weights.iter().map(|w| w * &inverse % &precision).collect();
    assert_eq!(
        lifts.last(),
        lifts.first(),
        "closure of the lifted representatives"
    );
    assert!(
        lifts
            .iter()
            .all(|x| x > &BigUint::ZERO && x < &precision && x.bit(0)),
        "positive odd lifts"
    );
    let mut all_integer_edges_equal = true;
    for (i, &h) in word.iter().enumerate() {
        let (x, y) = (&lifts[i], &lifts[i + 1]);
        let (actual, valuation) = accelerated(x);
        assert_eq!(
            valuation,
            u64::from(h),
            "exact halving at the actual integer witness"
        );
        assert_eq!(
            &actual % &modulus,
            y % &modulus,
            "successor after precision loss"
        );
        assert_eq!(
            &denominator * x % &precision,
            &weights[i] % &precision,
            "lift equation"
        );
        all_integer_edges_equal &= actual == *y;
    }
    let integral = first % denominator == BigUint::ZERO;
    if !integral {
        assert!(
            !all_integer_edges_equal,
            "nonintegral word must not yield an integer cycle"
        );
    }
    LiftReport {
        odd_count: k,
        halving_sum: total,
        two_precision: a,
        three_precision: b,
        integral_rational_value: integral,
        integer_edges_close: all_integer_edges_equal,
    }
}

fn masked_word(k: u32, total: u32, mode: u32) -> Vec<u32> {
    let base: Vec<_> = (0..k)
        .map(|i| (i + 1) * total / k - i * total / k)
        .collect();
    let layers: Vec<_> = (0..k)
        .map(|i| {
            u32::from(
                i > 0
                    && base[(i - 1) as usize] == 2
                    && base[i as usize] == 1
                    && if mode == 0 {
                        i % 7 < 3
                    } else {
                        (i * total % k) * 5 < k
                    },
            )
        })
        .collect();
    (0..k as usize)
        .map(|i| base[i] + layers[i] - layers[(i + 1) % k as usize])
        .collect()
}

#[derive(Serialize)]
struct MaskCheck {
    #[serde(flatten)]
    lift: LiftReport,
    selection_mode: u32,
}

#[derive(Serialize)]
struct GraphEdge {
    integer_witness: u32,
    source_residue: u32,
    actual_successor: u32,
    target_residue: u32,
    exact_halving: u64,
}

#[derive(Serialize)]
struct ExternalExample {
    word: [u32; 8],
    #[serde(rename = "W")]
    w: u32,
    #[serde(rename = "D")]
    d: u32,
    #[serde(rename = "W_minus_D")]
    w_minus_d: u32,
    is_collatz_counterexample: bool,
}

#[derive(Serialize)]
struct Report {
    all_exact_checks_passed: bool,
    small_word_alphabet: [u32; 3],
    small_word_lengths: [usize; 2],
    positive_denominator_words: usize,
    nonintegral_words: usize,
    precision_pairs: [(u32, u32); 4],
    small_lift_systems_checked: usize,
    small_actual_edges_checked: usize,
    larger_mask_checks: Vec<MaskCheck>,
    graph_mod64: Vec<GraphEdge>,
    external_size_counterexample: ExternalExample,
    seconds: f64,
    scope: &'static str,
}

fn replay() -> Report {
    let started = Instant::now();
    let precisions = [(1, 0), (6, 0), (12, 4), (64, 16)];
    let (mut words, mut systems, mut edges, mut nonintegral) = (0, 0, 0, 0);
    for length in 1..=7 {
        for mut digits in 0..3usize.pow(length as u32) {
            let mut word = vec![0; length];
            for h in word.iter_mut().rev() {
                *h = 1 + (digits % 3) as u32;
                digits /= 3;
            }
            let (two, three) = (pow2(word.iter().sum()), pow3(length));
            if two <= three {
                continue;
            }
            words += 1;
            if numerator(&word) % (two - three) != BigUint::ZERO {
                nonintegral += 1;
            }
            for (a, b) in precisions {
                check_word(&word, a, b);
                systems += 1;
                edges += length;
            }
        }
    }

    let mut masks = Vec::new();
    for (k, total) in [(193, 306), (2966, 4701)] {
        for mode in 0..2 {
            masks.push(MaskCheck {
                lift: check_word(&masked_word(k, total, mode), 128, 32),
                selection_mode: mode,
            });
        }
    }

    let witnesses = [107u32, 161, 57];
    let graph: Vec<_> = witnesses
        .iter()
        .enumerate()
        .map(|(i, &x)| {
            let (y, h) = accelerated(&x.into());
            let y = u32::try_from(y).unwrap();
            let target = witnesses[(i + 1) % witnesses.len()] % 64;
            assert_eq!(y % 64, target, "concrete closed residue walk");
            GraphEdge {
                integer_witness: x,
                source_residue: x % 64,
                actual_successor: y,
                target_residue: target,
                exact_halving: h,
            }
        })
        .collect();
    assert_eq!(
        graph
            .iter()
            .map(|row| row.source_residue)
            .collect::<BTreeSet<_>>()
            .len(),
        3,
        "distinct graph vertices"
    );
    assert!(
        graph.iter().all(|row| row.source_residue != 1),
        "no residue-one vertex"
    );
    assert_ne!(
        accelerated(&57u32.into()).0,
        107u32.into(),
        "graph witnesses do not close as integers"
    );

    let word = [1, 2, 2, 2, 2, 1, 2, 2];
    assert!(
        [1, 2, 4]
            .into_iter()
            .all(|d| word != word[..d].repeat(8 / d).as_slice()),
        "primitive external size-counterexample word"
    );
    let w = u32::try_from(numerator(&word)).unwrap();
    let d = u32::try_from(pow2(word.iter().sum()) - pow3(word.len())).unwrap();
    assert_eq!((w, d), (23413, 9823), "external example values");
    assert!(
        2u32.pow(14) >= 2 * 3u32.pow(8) && w - d > d,
        "failed size claim"
    );

    Report {
        all_exact_checks_passed: true,
        small_word_alphabet: [1, 2, 3],
        small_word_lengths: [1, 7],
        positive_denominator_words: words,
        nonintegral_words: nonintegral,
        precision_pairs: precisions,
        small_lift_systems_checked: systems,
        small_actual_edges_checked: edges,
        larger_mask_checks: masks,
        graph_mod64: graph,
        external_size_counterexample: ExternalExample {
            word,
            w,
            d,
            w_minus_d: w - d,
            is_collatz_counterexample: false,
        },
        seconds: started.elapsed().as_secs_f64(),
        scope: "Finite exact corroboration. The generic local-lift and bounded-lift theorems are kernel checked separately. Residue walks are not asserted to be integer Collatz cycles.",
    }
}

fn main() {
    println!("{}", serde_json::to_string_pretty(&replay()).unwrap());
}
