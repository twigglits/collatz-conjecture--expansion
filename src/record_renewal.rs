//! Shared items of the Python script `verify_record_renewal.py`: the joint total variation
//! distance `joint_distance`. The Python script `verify_record_stationarity.py` imports it.
#![allow(dead_code)]

use collatz_search::python_fraction::Fraction;
use std::collections::BTreeMap;

/// The total variation distance between the observed joint counts (cells `(a, key)`, out of
/// `total`) and the product law `coarse[a] / total * model[key]`, as an exact fraction; product
/// cells that were not observed are included through the total product mass.
pub fn joint_distance<A: Ord, K: Ord>(
    observed: &BTreeMap<(A, K), u64>,
    total: u64,
    coarse: &BTreeMap<A, u64>,
    model: &BTreeMap<K, Fraction>,
) -> Fraction {
    let mut numerator = Fraction::one();
    for ((a, key), count) in observed {
        let weight = Fraction::new(*coarse.get(a).expect("the coarse count of every observed cell"), total);
        let q = match model.get(key) {
            Some(p) => weight * p,
            None => Fraction::zero(),
        };
        numerator += (Fraction::new(*count, total) - &q).abs() - q;
    }
    numerator / Fraction::from(2i64)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Values of Python's `joint_distance` on the same inputs.
    #[test]
    fn joint_distance_matches_python() {
        let observed: BTreeMap<(u64, i64), u64> =
            [((0, 5), 3), ((1, 5), 2), ((1, 7), 4), ((2, -1), 1)].into_iter().collect();
        let coarse: BTreeMap<u64, u64> = [(0, 3), (1, 6), (2, 1)].into_iter().collect();
        let model: BTreeMap<i64, Fraction> =
            [(5, Fraction::new(1, 3)), (7, Fraction::new(1, 6)), (-1, Fraction::new(1, 5))].into_iter().collect();
        assert_eq!(joint_distance(&observed, 10, &coarse, &model).to_string(), "29/50");
        let observed: BTreeMap<(u64, i64), u64> = [((0, 5), 3)].into_iter().collect();
        let coarse: BTreeMap<u64, u64> = [(0, 3)].into_iter().collect();
        let model: BTreeMap<i64, Fraction> = [(5, Fraction::new(1, 2)), (6, Fraction::new(1, 2))].into_iter().collect();
        assert_eq!(joint_distance(&observed, 3, &coarse, &model).to_string(), "1/2");
    }
}
