//! Exact coalescence certificates and finite replay of the horizon obstruction.
//! The all-horizon obstruction and certificate soundness are Lean theorems.

use num_bigint::BigUint;
use serde::Serialize;
use std::collections::{HashMap, HashSet};

// For k <= 24, n < 6^24 < 2^63. The forward and inverse paths take
// at most 24 steps each, growing by at most a factor of 2 per step.
// The depth-eight lifts with q near 2^80 also fit easily in u128.
fn step(n: u128) -> u128 {
    if n % 2 != 0 { (3 * n + 1) / 2 } else { n / 2 }
}

fn orbit(mut n: u128, t: u32) -> (u128, u32) {
    let mut weight = 0;
    for _ in 0..t {
        weight += (n % 2) as u32;
        n = step(n);
    }
    (n, weight)
}

#[derive(Serialize)]
struct Coverage {
    depth: u32,
    total: u128,
    direct: u32,
    merging: u32,
    covered: u32,
    additional: u32,
    remaining: u128,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    depth_eight: Option<DepthEight>,
}

#[derive(Serialize)]
struct DepthEight {
    residuals: Vec<u128>,
    additional_residues: Vec<u128>,
    certificates: Vec<(u128, u32, bool, u128)>,
    exact_lift_checks: u32,
}

fn coverage(k: u32) -> Coverage {
    let modulus = 1u128 << k;
    let mut tables = vec![HashMap::new(); (k + 1) as usize];
    let (mut direct_count, mut merge_count, mut covered_count, mut lift_checks) = (0, 0, 0, 0);
    let (mut residuals, mut extra, mut certificates) = (Vec::new(), Vec::new(), Vec::new());
    for r in 0..modulus {
        let (mut x, mut weight) = (r, 0);
        let (mut direct, mut merge, mut selected) = (false, false, None);
        for t in 1..=k {
            weight += (x % 2) as u32;
            x = step(x);
            let coefficient = 3u128.pow(weight) << (k - t);
            let q0 = u128::from(r <= 1);
            let descends = coefficient <= modulus && coefficient * q0 + x < modulus * q0 + r;
            let previous = *tables[t as usize].entry((weight, x)).or_insert(r);
            let merges = previous > 0 && previous < r;
            direct |= descends;
            merge |= merges;
            if selected.is_none() && (descends || merges) {
                selected = Some((r, t, !descends, if descends { 0 } else { previous }));
            }
        }
        direct_count += u32::from(direct);
        merge_count += u32::from(merge);
        covered_count += u32::from(direct || merge);
        if !(direct || merge) {
            residuals.push(r);
        }
        if merge && !direct {
            extra.push(r);
        }
        if k == 8
            && let Some(certificate @ (_, t, is_merge, target)) = selected
        {
            certificates.push(certificate);
            let (base_image, base_weight) = orbit(r, t);
            for q in [0, 1, 2, 17, (1u128 << 80) + 7] {
                let n = modulus * q + r;
                if n <= 1 {
                    continue;
                }
                let (actual, actual_weight) = orbit(n, t);
                assert_eq!(actual_weight, base_weight);
                assert_eq!(actual, (3u128.pow(base_weight) << (k - t)) * q + base_image);
                if is_merge {
                    let m = modulus * q + target;
                    assert!(0 < m && m < n && orbit(m, t).0 == actual);
                } else {
                    assert!(0 < actual && actual < n);
                }
                lift_checks += 1;
            }
        }
    }
    let depth_eight = if k == 8 {
        assert_eq!((direct_count, covered_count), (237, 240));
        assert_eq!(extra, [63, 207, 223]);
        assert_eq!(
            residuals,
            [
                27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255
            ]
        );
        Some(DepthEight {
            residuals,
            additional_residues: extra,
            certificates,
            exact_lift_checks: lift_checks,
        })
    } else {
        None
    };
    Coverage {
        depth: k,
        total: modulus,
        direct: direct_count,
        merging: merge_count,
        covered: covered_count,
        additional: covered_count - direct_count,
        remaining: modulus - u128::from(covered_count),
        depth_eight,
    }
}

#[derive(Serialize)]
struct Horizon {
    horizon: u32,
    start: u128,
    inverse_nodes: usize,
    shifted_start_checks: usize,
    smaller_coalescing_starts: u32,
}

fn horizon_case(k: u32) -> Horizon {
    let (modulus, power3) = (1u128 << k, 3u128.pow(k));
    let inverse = u128::try_from(BigUint::from(power3).modinv(&modulus.into()).unwrap()).unwrap();
    let n = power3 * ((modulus - inverse) % modulus);
    assert!(n > 1 && n % power3 == 0 && (n + 1) % modulus == 0);
    let mut x = n;
    let (mut nodes, mut shifted_checks) = (0, 0);
    for a in 0..=k {
        assert_eq!((x + 1) << a, 3u128.pow(a) * (n + 1));
        // j is the number of odd steps in the inverse-selected word.
        let mut current = HashSet::from([(x, 0)]);
        for b in 0..=k {
            for &(m, j) in &current {
                nodes += 1;
                assert!(m >= n);
                assert_eq!(orbit(m, b), (x, j));
                if b > a {
                    let c = b - a;
                    // Exact rational slope = numerator / denominator. The
                    // largest scaled product below is smaller than 6^48.
                    let numerator = 3u128.pow(a) << c;
                    let denominator = 3u128.pow(j);
                    let scaled_n = numerator * n;
                    assert_eq!(scaled_n % denominator, 0, "integral shifted start");
                    let shifted = m
                        .checked_sub(scaled_n / denominator)
                        .expect("nonnegative shifted start");
                    assert_eq!((m - shifted) % (1u128 << c), 0);
                    assert!((shifted + 1) * denominator <= numerator);
                    // Use a signed value to explicitly replay the Python
                    // nonnegativity check on the shifted start's image.
                    let mut image = i128::try_from(shifted).unwrap();
                    for _ in 0..c {
                        image = if image % 2 != 0 {
                            (3 * image + 1) / 2
                        } else {
                            image / 2
                        };
                    }
                    assert!(image >= 0);
                    shifted_checks += 1;
                }
            }
            if b < k {
                let mut following = HashSet::new();
                for (m, j) in current {
                    following.insert((2 * m, j));
                    if m % 3 == 2 {
                        following.insert(((2 * m - 1) / 3, j + 1));
                    }
                }
                current = following;
            }
        }
        x = step(x);
    }
    Horizon {
        horizon: k,
        start: n,
        inverse_nodes: nodes,
        shifted_start_checks: shifted_checks,
        smaller_coalescing_starts: 0,
    }
}

#[derive(Serialize)]
struct Report {
    coverage: Vec<Coverage>,
    horizons: Vec<Horizon>,
    all_checks_passed: bool,
    scope: &'static str,
}

fn main() {
    let report = Report {
        coverage: [8, 12, 16, 18].into_iter().map(coverage).collect(),
        horizons: (1..=24).map(horizon_case).collect(),
        all_checks_passed: true,
        scope: "Finite exact replay. No universal convergence or divergence conclusion.",
    };
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
