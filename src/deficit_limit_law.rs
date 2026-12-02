//! Item of `verify_deficit_limit_law.py` that other verifiers imported
//! (`verify_deficit_clock_moment.py`, `verify_deficit_tail_profile.py`): `independent_path`.
#![allow(dead_code)]

use collatz_search::python_dict::Counter;
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::One;
use std::collections::HashSet;

/// The dictionary returned by `independent_path`: the keys `values`, `weights`, `T`, `D`, `P` and `peak`.
pub struct IndependentPath {
    pub values: Vec<BigInt>,
    pub weights: Vec<Fraction>,
    pub t: u64,
    pub d: Fraction,
    pub p: Fraction,
    pub peak: BigInt,
}

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// The shortcut orbit of `n` down to one with its exact weights, clock, deficit, terminal weight and peak.
pub fn independent_path(n: &BigInt, counts: &mut Counter) -> IndependentPath {
    let (mut x, mut w, mut odd, mut peak) = (n.clone(), Fraction::one(), 0u64, n.clone());
    let (mut values, mut weights, mut seen) = (Vec::<BigInt>::new(), Vec::<Fraction>::new(), HashSet::<BigInt>::new());
    loop {
        assert!(!seen.contains(&x), "Unexpected cycle; no certificate emitted {n} {x}");
        seen.insert(x.clone());
        values.push(x.clone());
        weights.push(w.clone());
        if x.is_one() {
            break;
        }
        assert!(values.len() < 100000, "Unresolved fuel; not a divergence proof {n}");
        if is_odd(&x) {
            w *= Fraction::new(&x * 3, &x * 3 + 1);
            odd += 1;
        }
        x = if is_odd(&x) { (&x * 3 + 1) >> 1usize } else { &x >> 1usize };
        if x > peak {
            peak = x.clone();
        }
    }
    let steps = u64::try_from(values.len() - 1).expect("fits");
    let exponent = usize::try_from(odd).expect("fits");
    assert!(w == Fraction::new(n * num_traits::pow(BigInt::from(3), exponent), BigInt::one() << usize::try_from(steps).expect("fits")));
    counts.add("independent_known_first_arrivals", 1);
    counts.add("independent_shortcut_steps", steps);
    let mut d = Fraction::zero();
    for u in &weights[..weights.len() - 1] {
        d += Fraction::one() - u;
    }
    IndependentPath { values, weights, t: steps, d, p: w, peak }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_paths_match_python() {
        // Values obtained from verify_deficit_limit_law.independent_path.
        let mut counts = Counter::new();
        let one = independent_path(&BigInt::from(1), &mut counts);
        assert_eq!((one.t, one.d.to_string(), one.p.to_string()), (0, "0".to_string(), "1".to_string()));
        let six = independent_path(&BigInt::from(6), &mut counts);
        assert_eq!((six.t, six.d.to_string(), six.p.to_string(), six.peak, six.values.len()),
                   (6, "91/160".to_string(), "27/32".to_string(), BigInt::from(8), 7));
        let big = independent_path(&BigInt::from(27), &mut counts);
        assert_eq!((big.t, big.p.to_string(), big.peak), (70, "984770902183611232881/1180591620717411303424".to_string(), BigInt::from(4616)));
        assert_eq!(big.d.to_string(), "310686266489306882786542866422951706648053727034248221786506921432157126833985575611726059395587/61272550638299359810773004571986102230842534492147146273263792564528162111419417449613125222400");
        assert_eq!((counts.get("independent_known_first_arrivals"), counts.get("independent_shortcut_steps")), (3, 76));
    }
}
