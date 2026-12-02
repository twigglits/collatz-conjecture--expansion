//! Items of `verify_prearrival_deficit_transfer.py` that other verifiers imported
//! (`verify_censored_deficit_clock.py`, `verify_deficit_clock_moment.py`,
//! `verify_deficit_limit_law.py`, `verify_deficit_tail_profile.py`): `Deficits`, `ratio`, `enclose`,
//! `step` and `prearrival`.
#![allow(dead_code)]

use collatz_search::python_dict::Counter;
use collatz_search::python_fraction::Fraction;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::ser::SerializeSeq;
use serde::{Serialize, Serializer};
use std::collections::{BTreeMap, HashMap, HashSet};

fn precision() -> BigInt {
    BigInt::one() << 96usize
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn pow3(exponent: u64) -> BigInt {
    num_traits::pow(BigInt::from(3), usize::try_from(exponent).expect("exponent fits"))
}

fn odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

/// `divmod(a, b)` for a positive `b`: the quotient rounded toward minus infinity and the remainder.
fn divmod(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    assert!(b.is_positive());
    let (mut q, mut r) = (a / b, a % b);
    if r.is_negative() {
        q -= 1;
        r += b;
    }
    (q, r)
}

/// The JSON pair `[numerator, denominator]` written by `ratio`; the integers are written in full.
pub struct Ratio(pub BigInt, pub BigInt);

impl Serialize for Ratio {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut seq = serializer.serialize_seq(Some(2))?;
        for part in [&self.0, &self.1] {
            seq.serialize_element(&serde_json::Number::from_str_radix10(part))?;
        }
        seq.end()
    }
}

trait FromBig {
    fn from_str_radix10(n: &BigInt) -> serde_json::Number;
}

impl FromBig for serde_json::Number {
    fn from_str_radix10(n: &BigInt) -> serde_json::Number {
        std::str::FromStr::from_str(&n.to_string()).expect("a JSON number")
    }
}

/// The dictionary `{"lower": [n, d], "upper": [n, d]}` written by `enclose`.
#[derive(Serialize)]
pub struct Enclosure {
    pub lower: Ratio,
    pub upper: Ratio,
}

/// `[numerator, denominator]` of the reduced fraction `x`.
pub fn ratio(x: &Fraction) -> Ratio {
    Ratio(x.numerator().clone(), x.denominator().clone())
}

/// The two multiples of `2^-96` that enclose `x`, as `{"lower", "upper"}` ratios.
pub fn enclose(x: &Fraction) -> Enclosure {
    let (lo, rem) = divmod(&(x.numerator() * precision()), x.denominator());
    let up = &lo + BigInt::from(u8::from(!rem.is_zero()));
    Enclosure {
        lower: ratio(&Fraction::new(lo, precision())),
        upper: ratio(&Fraction::new(up, precision())),
    }
}

/// The next value of the shortcut map: `(3n+1)/2` for odd `n`, else `n/2`, rounded toward minus infinity.
pub fn step(n: &BigInt) -> BigInt {
    if odd(n) { (n * 3 + 1) >> 1usize } else { n >> 1usize }
}

/// Memoized lifetime clocks and exact deficits of the shortcut orbit down to one.
pub struct Deficits {
    memo: HashMap<BigInt, (u64, Fraction)>,
}

impl Default for Deficits {
    fn default() -> Deficits {
        Deficits::new()
    }
}

impl Deficits {
    /// A memo that knows only `1 -> (0, 0)`.
    pub fn new() -> Deficits {
        let mut memo = HashMap::new();
        memo.insert(BigInt::one(), (0, Fraction::zero()));
        Deficits { memo }
    }

    /// `(clock, deficit)` of `n`, adding one to `counts["certified_deficit_recursion_links"]` per new link.
    pub fn get(&mut self, n: &BigInt, counts: &mut Counter) -> (u64, Fraction) {
        let (mut x, mut trail, mut seen) = (n.clone(), Vec::<BigInt>::new(), HashSet::<BigInt>::new());
        while !self.memo.contains_key(&x) {
            assert!(!seen.contains(&x), "Unexpected cycle {n} {x}");
            assert!(trail.len() < 100000, "Unresolved source, not a divergence certificate.");
            seen.insert(x.clone());
            trail.push(x.clone());
            x = step(&x);
        }
        let (mut t, mut d) = self.memo[&x].clone();
        for x in trail.iter().rev() {
            if odd(x) {
                let three_x: BigInt = x * 3;
                d = (fi(three_x.clone()) * &d + fi(t)) / fi(three_x + 1);
            }
            t += 1;
            self.memo.insert(x.clone(), (t, d.clone()));
            counts.add("certified_deficit_recursion_links", 1);
        }
        self.memo[n].clone()
    }
}

/// The clone data (`T`, `X`, `v`, `a`, `tau`) that `prearrival` checks against the trajectory.
pub struct CloneEndpoint {
    pub t: u64,
    pub x: BigInt,
    pub v: BigInt,
    pub a: u64,
    pub tau: u64,
}

/// What `prearrival` returns; `h` is the dictionary entry `"H"`.
pub struct Prearrival {
    pub h: Fraction,
    pub budget: Fraction,
    pub window_loss: Fraction,
    pub stop: u64,
    pub parent_endpoint: BigInt,
    pub child_endpoint: BigInt,
    pub level: u64,
    pub prefix_costs: BTreeMap<i64, Fraction>,
}

/// The exact prearrival cost of the pair `n` and `3n+2` with its budget, loss and endpoints.
pub fn prearrival(n: &BigInt, counts: &mut Counter, clone: Option<&CloneEndpoint>) -> Prearrival {
    let k = n.bits() - 1;
    let big_m = BigInt::one() << usize::try_from(k).expect("level fits");
    let q: BigInt = n * 3 + 2;
    let (mut x, mut y) = (n.clone(), q.clone());
    let (mut a, mut b, mut t) = (0u64, 1u64, 0u64);
    let (mut big_a, mut big_b, mut h) = (Fraction::new(big_m.clone(), n.clone()), Fraction::new(&big_m * 3, q), Fraction::zero());
    let (mut reversed_history, mut initial_budget) = (false, None);
    let mut prefix_costs = BTreeMap::new();
    let budget = |big_a: &Fraction, x: &BigInt| {
        fi(3) * big_a + fi(2) * big_a * fi(x.clone()) / fi(x + 1)
    };
    loop {
        reversed_history |= a > b;
        // Equality of two fractions with positive denominators, by cross-multiplication.
        let clock = BigInt::one() << usize::try_from(t).unwrap();
        assert!(big_a.numerator() * (&clock * &x) == (&big_m * pow3(a)) * big_a.denominator());
        assert!(big_b.numerator() * (&clock * &y) == (&big_m * pow3(b)) * big_b.denominator());
        if t == k {
            initial_budget = Some(budget(&big_a, &x));
        }
        if let Some(c) = clone
            && t >= k
        {
            prefix_costs.insert(i64::try_from(t).unwrap() - i64::try_from(c.t).unwrap(), h.clone());
        }
        if x.is_one() || y.is_one() {
            assert!(t >= k);
            break;
        }
        if let Some(c) = clone
            && t == c.t
        {
            assert!(x == c.x && a == c.a + 2 && y == c.v && b == 2);
            counts.add("direct_clone_endpoint_identities", 1);
        }
        if t >= k {
            if let Some(c) = clone
                && c.a >= c.tau
            {
                assert!(x > BigInt::one() && a > b && reversed_history);
                counts.add("clone_current_reversal_terms", 1);
            }
            if reversed_history && big_a > big_b {
                h += &big_a * (&big_a - &big_b);
            }
            counts.add("exact_prearrival_cost_terms", 1);
        }
        if odd(&x) {
            big_a *= Fraction::new(&x * 3, &x * 3 + 1);
        }
        if odd(&y) {
            big_b *= Fraction::new(&y * 3, &y * 3 + 1);
        }
        a += u64::from(odd(&x));
        b += u64::from(odd(&y));
        x = step(&x);
        y = step(&y);
        t += 1;
        assert!(t < 100000, "Unresolved finite prefix.");
    }
    let end_budget = budget(&big_a, &x);
    let initial_budget = initial_budget.expect("a budget was recorded at the level");
    assert!(initial_budget >= end_budget);
    Prearrival {
        h,
        window_loss: &initial_budget - &end_budget,
        budget: initial_budget,
        stop: t,
        parent_endpoint: x,
        child_endpoint: y,
        level: k,
        prefix_costs,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(n: i64) -> BigInt {
        BigInt::from(n)
    }

    #[test]
    fn values_match_python() {
        // Recorded from the Python functions: step(27)=41, step(10)=5, step(1)=2.
        assert_eq!((step(&big(27)), step(&big(10)), step(&big(1))), (big(41), big(5), big(2)));
        let mut counts = Counter::new();
        let mut data = Deficits::new();
        // Python: Deficits(c).get(10) == (5, Fraction(3, 16)) with 5 links; then get(27)[0] == 70 with 70 links.
        assert_eq!(data.get(&big(10), &mut counts), (5, Fraction::new(3, 16)));
        assert_eq!(counts.get("certified_deficit_recursion_links"), 5);
        assert_eq!(data.get(&big(27), &mut counts).0, 70);
        assert_eq!(counts.get("certified_deficit_recursion_links"), 70);
        // Python: ratio(Fraction(6, -4)) == [-3, 2]
        let r = ratio(&Fraction::new(6, -4));
        assert_eq!((r.0, r.1), (big(-3), big(2)));
        // Python: enclose(Fraction(1, 3)), the upper end being reduced.
        let e = enclose(&Fraction::new(1, 3));
        assert_eq!(
            serde_json::to_string(&e).unwrap(),
            "{\"lower\":[26409387504754779197847983445,79228162514264337593543950336],\"upper\":[13204693752377389598923991723,39614081257132168796771975168]}"
        );
        // Python: prearrival(5) gives H 0, budget 69/20, window_loss 9/20, stop 4, endpoints 1 and 10, level 2.
        let p = prearrival(&big(5), &mut counts, None);
        assert_eq!((p.h.to_string(), p.budget.to_string(), p.window_loss.to_string()), ("0".into(), "69/20".into(), "9/20".into()));
        assert_eq!((p.stop, p.level, p.parent_endpoint, p.child_endpoint), (4, 2, big(1), big(10)));
        // Python: prearrival(1000) has H = 67575481573477741023402471651480837209795811052746897/388883818168714391494525642376585503320227216097280000.
        let p = prearrival(&big(1000), &mut counts, None);
        assert_eq!(p.h.to_string(), "67575481573477741023402471651480837209795811052746897/388883818168714391494525642376585503320227216097280000");
        assert_eq!((p.budget.to_string(), p.stop, p.level, p.parent_endpoint), ("404/161".into(), 34, 9, big(638)));
    }
}
