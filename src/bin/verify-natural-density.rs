//! Numerical sanity checks for `docs/NATURAL-DENSITY-ALMOST-BOUNDED.md`. They support, but do not
//! prove, the written natural-density argument:
//! 1. Lemma 2.1 at small n: the tilted characteristic function never exceeds Tao's absolute-value
//!    bound in floating-point evaluations truncated at AMAX.
//! 2. Lemma 3.1 with psi(z)=2^z: selected renewal sums, an independent adjacent-term recurrence,
//!    phase-grid diagnostics and narrow-window mass.
//! 3. Monte Carlo: coarsened first-passage histograms for uniform starts at two scales and
//!    log-uniform starts are compared with a same-law noise diagnostic.
//!
//! Roundoff is not certified. The Monte Carlo bins do not measure total variation of the full
//! integer-valued laws. Fuel exhaustion remains unresolved.
//!
//! Reproduces the output of the Python script `verify_natural_density.py`, which it replaces, bit
//! for bit. Its arithmetic is floating point throughout, so the routines CPython 3.15 uses on this
//! machine (macOS on Apple silicon, built with clang) are reproduced below where Rust has no equal:
//! complex arithmetic, `cmath.exp`, `sum()`, `math.lgamma` and the iteration order of a set of
//! tuples. Each has a test against values recorded from that Python.

use collatz_search::python_dict::OrderedMap;
use collatz_search::python_float::{PyFloat, repr};
use collatz_search::python_random::PyRandom;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, ToPrimitive};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::f64::consts::{E, PI};
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/natural-density";
const AMAX: u32 = 70;
const PASSAGE_FUEL: u32 = 10000;
const X_LOG2: u32 = 40;
const THETAS: [f64; 6] = [0.0, 0.1, 0.25, 0.37, 0.5, 0.81];

// ---- Python's numbers on this machine ----

/// The float equal to the integer `n` (`0 <= n < 2^53`, so the conversion is exact, as in Python).
fn float(n: i64) -> f64 {
    let n = u64::try_from(n).expect("not negative");
    assert!(n < 1 << 53, "an integer that is exactly a float");
    f64::from(u32::try_from(n >> 32).unwrap()) * 4_294_967_296.0 + f64::from(u32::try_from(n & 0xffff_ffff).unwrap())
}

/// Python's `int(x)`: truncation toward zero.
fn int(x: f64) -> i64 {
    x.trunc().to_i64().expect("a float in the range of i64")
}

/// Python's `math.ceil(x)`.
fn ceil(x: f64) -> i64 {
    x.ceil().to_i64().expect("a float in the range of i64")
}

/// Python's `round(x)`: to the nearest integer, ties to even.
fn round(x: f64) -> i64 {
    x.round_ties_even().to_i64().expect("a float in the range of i64")
}

/// `x ** y` for floats: the C library's `pow`, which CPython calls. `black_box` keeps the compiler
/// from replacing a call with a constant base or exponent by `exp2` or `sqrt`, as CPython does not.
fn pow(x: f64, y: f64) -> f64 {
    black_box(x).powf(black_box(y))
}

/// `BETA = math.log2(3)`, from the C library at run time (not folded by the compiler).
fn beta() -> f64 {
    black_box(3.0f64).log2()
}

/// `math.log(2)`, from the C library at run time.
fn ln_two() -> f64 {
    black_box(2.0f64).ln()
}

type Complex = (f64, f64);

/// `z * w`: CPython's `_Py_c_prod`, four rounded products and no fused operation.
fn mul(z: Complex, w: Complex) -> Complex {
    let (ac, bd, ad, bc) = (z.0 * w.0, z.1 * w.1, z.0 * w.1, z.1 * w.0);
    (ac - bd, ad + bc)
}

/// `z * x` for a float or an int `x`: each part separately (CPython 3.14 and later).
fn scale(z: Complex, x: f64) -> Complex {
    (z.0 * x, z.1 * x)
}

/// `z / x` for a float or an int `x`: each part separately (CPython 3.14 and later).
fn divide(z: Complex, x: f64) -> Complex {
    (z.0 / x, z.1 / x)
}

/// `0 + z`: the int is added to the real part only (CPython 3.14 and later).
fn from_zero(z: Complex) -> Complex {
    (0.0 + z.0, z.1)
}

fn add(z: Complex, w: Complex) -> Complex {
    (z.0 + w.0, z.1 + w.1)
}

/// `abs(z)`: the C library's `hypot`, which CPython's `_Py_c_abs` calls.
fn modulus(z: Complex) -> f64 {
    z.0.hypot(z.1)
}

#[cfg(target_vendor = "apple")]
#[repr(C)]
struct SinCos {
    sin: f64,
    cos: f64,
}

#[cfg(target_vendor = "apple")]
unsafe extern "C" {
    /// The C library's paired sine and cosine, which clang calls in CPython's `cmath.exp` in place
    /// of `sin` and `cos`; its last bit differs from theirs for some arguments.
    #[link_name = "__sincos_stret"]
    safe fn sincos_stret(x: f64) -> SinCos;
}

/// `(sin(y), cos(y))` as CPython's `cmath.exp` gets them.
#[cfg(target_vendor = "apple")]
fn sin_cos(y: f64) -> (f64, f64) {
    let pair = sincos_stret(y);
    (pair.sin, pair.cos)
}

#[cfg(not(target_vendor = "apple"))]
fn sin_cos(y: f64) -> (f64, f64) {
    y.sin_cos()
}

/// `cmath.exp(z)` for a finite `z`: CPython's `cmath_exp_impl`. Above `log(DBL_MAX / 4)` it
/// takes `exp(x - 1)` and multiplies by e at the end.
fn cexp(z: Complex) -> Complex {
    const LOG_LARGE_DOUBLE: f64 = 708.3964185322641;
    let (sin, cos) = sin_cos(z.1);
    if z.0 > LOG_LARGE_DOUBLE {
        let l = (z.0 - 1.0).exp();
        (l * cos * E, l * sin * E)
    } else {
        let l = z.0.exp();
        (l * cos, l * sin)
    }
}

/// CPython's `CompensatedSum` (Neumaier's improvement of Kahan summation) in `builtin_sum`.
struct Compensated {
    hi: f64,
    lo: f64,
}

impl Compensated {
    fn new(x: f64) -> Compensated {
        Compensated { hi: x, lo: 0.0 }
    }

    fn add(&mut self, x: f64) {
        let t = self.hi + x;
        if self.hi.abs() >= x.abs() {
            self.lo += (self.hi - t) + x;
        } else {
            self.lo += (x - t) + self.hi;
        }
        self.hi = t;
    }

    fn value(&self) -> f64 {
        if self.lo != 0.0 && self.lo.is_finite() { self.hi + self.lo } else { self.hi }
    }
}

/// `sum(items)` of floats: the first item is added to the int 0, the others are compensated.
fn float_sum(items: impl IntoIterator<Item = f64>) -> f64 {
    let mut items = items.into_iter();
    let mut total = Compensated::new(0.0 + items.next().expect("a sum with items"));
    items.for_each(|x| total.add(x));
    total.value()
}

/// `sum(items)` of complex numbers: `0 + first`, then each part compensated.
fn complex_sum(items: impl IntoIterator<Item = Complex>) -> Complex {
    let mut items = items.into_iter();
    let first = from_zero(items.next().expect("a sum with items"));
    let (mut re, mut im) = (Compensated::new(first.0), Compensated::new(first.1));
    for z in items {
        re.add(z.0);
        im.add(z.1);
    }
    (re.value(), im.value())
}

// CPython's `lanczos_g` and `lanczos_num_coeffs`, written as the shortest decimals of the doubles
// they compile to (the same as in the `math` module of this machine's Python).
const LANCZOS_G: f64 = 6.02468004077673;
const LANCZOS_NUM: [f64; 13] = [
    23531376880.41076,
    42919803642.6491,
    35711959237.35567,
    17921034426.03721,
    6039542586.352028,
    1439720407.3117216,
    248874557.86205417,
    31426415.585400194,
    2876370.6289353725,
    186056.26539522348,
    8071.672002365816,
    210.82427775157936,
    2.5066282746310002,
];
const LANCZOS_DEN: [f64; 13] = [
    0.0, 39916800.0, 120543840.0, 150917976.0, 105258076.0, 45995730.0, 13339535.0, 2637558.0, 357423.0,
    32670.0, 1925.0, 66.0, 1.0,
];

/// CPython's `lanczos_sum`. Clang fused the multiply-adds of the loop for `x < 5`.
fn lanczos_sum(x: f64) -> f64 {
    let (mut num, mut den) = (0.0f64, 0.0f64);
    if x < 5.0 {
        for i in (0..13).rev() {
            num = num.mul_add(x, LANCZOS_NUM[i]);
            den = den.mul_add(x, LANCZOS_DEN[i]);
        }
    } else {
        for i in 0..13 {
            num = num / x + LANCZOS_NUM[i];
            den = den / x + LANCZOS_DEN[i];
        }
    }
    num / den
}

/// `math.lgamma(x)` for `x > 0`: CPython's `m_lgamma`, whose last multiply-add clang also fused.
/// (Only positive arguments occur here, so the reflection for negative ones is left out.)
fn lgamma(x: f64) -> f64 {
    assert!(x > 0.0 && x.is_finite(), "lgamma of a positive float");
    if x == x.floor() && x <= 2.0 {
        return 0.0;
    }
    if x < 1e-20 {
        return -x.ln();
    }
    let r = lanczos_sum(x).ln() - LANCZOS_G;
    (x - 0.5).mul_add((x + LANCZOS_G - 0.5).ln() - 1.0, r)
}

/// A Python dict whose keys are the integers below a bound, kept in the order of first insertion.
struct SlotDict<V> {
    position: Vec<usize>,
    entries: Vec<(usize, V)>,
}

impl<V: Copy> SlotDict<V> {
    fn new(size: usize) -> SlotDict<V> {
        SlotDict { position: vec![usize::MAX; size], entries: Vec::new() }
    }

    /// `d[key] = d.get(key, 0) + value`, where `start(value)` is `0 + value`.
    fn add(&mut self, key: usize, value: V, start: fn(V) -> V, plus: fn(V, V) -> V) {
        match self.position[key] {
            usize::MAX => {
                self.position[key] = self.entries.len();
                self.entries.push((key, start(value)));
            }
            at => self.entries[at].1 = plus(self.entries[at].1, value),
        }
    }

    fn get(&self, key: usize) -> Option<V> {
        self.entries.get(self.position[key]).map(|entry| entry.1)
    }
}

/// `hash((a, b))` for small non-negative ints: CPython's tuple hash (xxHash-based, since 3.8).
fn tuple_hash(a: u64, b: u64) -> u64 {
    const P1: u64 = 11400714785074694791;
    const P2: u64 = 14029467366897019727;
    const P5: u64 = 2870177450012600261;
    let mut acc = P5;
    for lane in [a, b] {
        acc = acc.wrapping_add(lane.wrapping_mul(P2)).rotate_left(31).wrapping_mul(P1);
    }
    acc = acc.wrapping_add(2 ^ (P5 ^ 3527539));
    if acc == u64::MAX { 1546275796 } else { acc }
}

/// A CPython set of pairs (`setobject.c`: open addressing, nine linear probes, then perturbation),
/// as far as `set(p) | set(q)` needs it. The union is iterated in table order, and that order
/// decides the last bits of the compensated sum in `tv`.
struct PySet {
    table: Vec<Option<(u64, (u64, u64))>>,
    fill: usize,
    used: usize,
}

impl PySet {
    fn new() -> PySet {
        PySet { table: vec![None; 8], fill: 0, used: 0 }
    }

    fn mask(&self) -> usize {
        self.table.len() - 1
    }

    /// The slot that holds `key`, or else the first free slot on the probe sequence of `hash`.
    fn slot(table: &[Option<(u64, (u64, u64))>], hash: u64, key: (u64, u64)) -> usize {
        let mask = u64::try_from(table.len() - 1).unwrap();
        let (mut i, mut perturb) = (hash & mask, hash);
        loop {
            let start = usize::try_from(i).unwrap();
            let probes = if i + 9 <= mask { 9 } else { 0 };
            let stop = table[start..=start + probes].iter().position(|entry| match entry {
                None => true,
                Some((h, k)) => *h == hash && *k == key,
            });
            if let Some(offset) = stop {
                return start + offset;
            }
            perturb >>= 5;
            i = (i * 5 + 1).wrapping_add(perturb) & mask;
        }
    }

    /// `set_table_resize`: the smallest table above `minused`, filled again in the old table order.
    fn resize(&mut self, minused: usize) {
        let mut size = 8;
        while size <= minused {
            size <<= 1;
        }
        let old = std::mem::replace(&mut self.table, vec![None; size]);
        for (hash, key) in old.into_iter().flatten() {
            let j = PySet::slot(&self.table, hash, key);
            self.table[j] = Some((hash, key));
        }
        self.fill = self.used;
    }

    /// `set_add_entry`.
    fn add(&mut self, hash: u64, key: (u64, u64)) {
        let j = PySet::slot(&self.table, hash, key);
        if self.table[j].is_some() {
            return;
        }
        self.table[j] = Some((hash, key));
        self.fill += 1;
        self.used += 1;
        if self.fill * 5 >= self.mask() * 3 {
            self.resize(if self.used > 50000 { self.used * 2 } else { self.used * 4 });
        }
    }

    /// `set(d)` for a dict with these keys in insertion order (`set_update_dict`).
    fn from_dict(keys: &[(u64, u64)]) -> PySet {
        let mut set = PySet::new();
        if (set.fill + keys.len()) * 5 >= set.mask() * 3 {
            set.resize((set.used + keys.len()) * 2);
        }
        for &(a, b) in keys {
            set.add(tuple_hash(a, b), (a, b));
        }
        set
    }

    /// `set_merge`: one resize, then a copy of the table, clean insertions or ordinary ones.
    fn merge(&mut self, other: &PySet) {
        if other.used == 0 {
            return;
        }
        if (self.fill + other.used) * 5 >= self.mask() * 3 {
            self.resize((self.used + other.used) * 2);
        }
        if self.fill == 0 && self.mask() == other.mask() {
            self.table.clone_from(&other.table);
        } else if self.fill == 0 {
            for &(hash, key) in other.table.iter().flatten() {
                let j = PySet::slot(&self.table, hash, key);
                self.table[j] = Some((hash, key));
            }
        } else {
            for &(hash, key) in other.table.iter().flatten() {
                self.add(hash, key);
            }
            return;
        }
        (self.fill, self.used) = (other.used, other.used);
    }

    /// `set(p) | set(q)` (`set_or`: a copy of the left set, then a merge of the right one).
    fn union(p: &PySet, q: &PySet) -> PySet {
        let mut result = PySet::new();
        result.merge(p);
        result.merge(q);
        result
    }

    fn keys(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.table.iter().flatten().map(|entry| entry.1)
    }
}

// ---- 1. Lemma 2.1 at small n ----

fn pow_mod(base: u64, exponent: u64, modulus: u64) -> u64 {
    let (mut result, mut base, mut exponent) = (1 % modulus, base % modulus, exponent);
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent >>= 1;
    }
    result
}

fn index<T: TryInto<usize>>(n: T) -> usize
where
    T::Error: std::fmt::Debug,
{
    n.try_into().unwrap()
}

/// `cmath.exp(-2j * cmath.pi * k / Q)`, evaluated from left to right as Python does.
fn twiddle(k: u64, q: u64) -> Complex {
    let k = float(i64::try_from(k).unwrap());
    cexp(divide(scale(scale((-0.0, -2.0), PI), k), float(i64::try_from(q).unwrap())))
}

/// `cmath.exp(2j * cmath.pi * th * a)`.
fn tilt(th: f64, a: u32) -> Complex {
    cexp(scale(scale(scale((0.0, 2.0), PI), th), f64::from(a)))
}

/// Floating-point ratio to Tao's (7.5), over unit xi and the given tilts.
fn tilted_ratio(n: u32) -> f64 {
    let (q, per) = (3u64.pow(n), 2 * 3u64.pow(n - 1));
    let inverse = q.div_ceil(2); // pow(2, -1, Q), which is (Q + 1) / 2 for odd Q
    let p2: Vec<u64> = (0..2 * per + 2 * u64::from(AMAX) + 2).map(|k| pow_mod(inverse, k, q)).collect();
    let units: Vec<u64> = (0..q).filter(|xi| xi % 3 != 0).collect();
    let tw: Vec<Complex> = (0..q).map(|k| twiddle(k, q)).collect();
    let halves: Vec<f64> = (1..=AMAX).map(|a| pow(0.5, f64::from(a))).collect();
    let states = index(q * per);
    let mut tilted = Vec::new(); // for each tilt, the values at the units
    for th in THETAS {
        let factors: Vec<Complex> = (1..=AMAX).map(|a| tilt(th, a)).collect();
        // (X mod Q, |a| mod per) -> weight, keyed by X * per + |a|
        let mut w = SlotDict::new(states);
        w.add(0, (1.0, 0.0), |z| z, add);
        for i in 1..=n {
            let mut nw = SlotDict::new(states);
            let three = pow_mod(3, u64::from(i - 1), q);
            for &(key, v) in &w.entries {
                let (x, s) = (u64::try_from(key).unwrap() / per, u64::try_from(key).unwrap() % per);
                for a in 1..=AMAX {
                    let s2 = (s + u64::from(a)) % per;
                    let x2 = (x + three * p2[index(s2 + per)]) % q;
                    let a = index(a - 1);
                    nw.add(index(x2 * per + s2), mul(scale(v, halves[a]), factors[a]), from_zero, add);
                }
            }
            w = nw;
        }
        let mut dist = vec![(0.0, 0.0); index(q)];
        for &(key, v) in &w.entries {
            let x = key / index(per);
            dist[x] = add(dist[x], v);
        }
        let support: Vec<u64> = (0..q).filter(|&x| dist[index(x)] != (0.0, 0.0)).collect();
        tilted.push(
            units
                .iter()
                .map(|xi| modulus(complex_sum(support.iter().map(|&x| mul(dist[index(x)], tw[index(xi * x % q)])))))
                .collect::<Vec<f64>>(),
        );
    }
    let mut two_to = vec![1.0f64]; // the int 2 ** b as a float, which is exact
    for _ in 0..AMAX {
        two_to.push(2.0 * two_to[two_to.len() - 1]);
    }
    let pow2: Vec<u64> = (0..=AMAX).map(|a2| pow_mod(2, u64::from(a2), q)).collect();
    let mut worst = 0.0;
    for (at, &xi) in units.iter().enumerate() {
        let chi = |y: u64| tw[index(xi * (y % q) % q)];
        // b_[1,j] mod per -> prob * prod |f|
        let mut st = SlotDict::new(index(per));
        st.add(0, 1.0, |x| x, |x, y| x + y);
        for j in 1..=n / 2 {
            let mut ns = SlotDict::new(index(per));
            let three = pow_mod(3, u64::from(2 * j - 2), q);
            for &(l, v) in &st.entries {
                for b in 2..=AMAX {
                    let l2 = (u64::try_from(l).unwrap() + u64::from(b)) % per;
                    let x = three * p2[index(l2 + per)] % q;
                    let total = complex_sum((1..b).map(|a2| chi(x * (pow2[index(a2)] + 3))));
                    let f = modulus(divide(total, f64::from(b - 1)));
                    ns.add(index(l2), v * f64::from(b - 1) / two_to[index(b)] * f, |x| 0.0 + x, |x, y| x + y);
                }
            }
            st = ns;
        }
        let bound = float_sum(st.entries.iter().map(|entry| entry.1));
        let candidate = largest(tilted.iter().map(|values| values[at])) / bound;
        if candidate > worst {
            worst = candidate;
        }
    }
    worst
}

// ---- 2. Lemma 3.1: renewal sums ----

/// Floating-point renewal sum, restricted to 40 sqrt(kstar) about kstar.
fn renewal(tau: f64) -> f64 {
    let (beta, ln2) = (beta(), ln_two());
    let (kstar, mut total) = (tau / (2.0 - beta), 0.0);
    let lo = int(kstar - 40.0 * pow(kstar, 0.5)).max(1);
    let hi = int(kstar + 40.0 * pow(kstar, 0.5)) + 2;
    for k in lo..hi {
        let t = float(k) * beta + tau;
        let s = ceil(t);
        let lp = lgamma(float(s)) - lgamma(float(k)) - lgamma(float(s - k + 1)) - float(s) * ln2;
        if lp > -700.0 {
            total += lp.exp() * pow(2.0, float(s) - t);
        }
    }
    total
}

/// Independent floating recurrence, returning total and W-mass fraction.
///
/// The weighted summand is C(s-1,k-1)*2**(-k*beta-tau). When k increases by one, s increases by
/// d=1 or d=2. The ratio is s/(3*k) for d=1, or s*(s+1)/(3*k*(s-k+1)) for d=2. Only the first
/// term uses lgamma. Neither rounding nor tails are certified.
fn renewal_recurrence(tau: f64, width: i64) -> (f64, f64) {
    let (beta, ln2) = (beta(), ln_two());
    let kstar = tau / (2.0 - beta);
    let lo = int(kstar - float(width) * kstar.sqrt()).max(1);
    let hi = int(kstar + float(width) * kstar.sqrt()) + 1;
    let ceil_s = |k: i64| ceil(float(k) * beta + tau);
    // term(k+1)/term(k), where s=ceil_s(k) and next_s=ceil_s(k+1).
    let ratio = |k: i64, s: i64, next_s: i64| match next_s - s {
        1 => float(s) / float(3 * k),
        2 => float(s * (s + 1)) / float(3 * k * (s - k + 1)),
        _ => panic!("{:?}", (k, s, next_s)),
    };
    // Seed at the peak so that wide windows cannot underflow the seed term; recurse upward and
    // downward from it.
    let k0 = round(kstar).max(lo).min(hi);
    let s0 = ceil_s(k0);
    let seed =
        (lgamma(float(s0)) - lgamma(float(k0)) - lgamma(float(s0 - k0 + 1)) - (float(k0) * beta + tau) * ln2).exp();
    let at = |k: i64| usize::try_from(k - lo).unwrap();
    let mut terms = vec![0.0; at(hi) + 1];
    terms[at(k0)] = seed;
    let (mut term, mut s) = (seed, s0);
    for k in k0..hi {
        let next_s = ceil_s(k + 1);
        term *= ratio(k, s, next_s);
        s = next_s;
        terms[at(k + 1)] = term;
    }
    let (mut term, mut s) = (seed, s0);
    for k in (lo + 1..=k0).rev() {
        let prev_s = ceil_s(k - 1);
        term /= ratio(k - 1, prev_s, s);
        s = prev_s;
        terms[at(k - 1)] = term;
    }
    let (mut total, mut inside) = (0.0, 0.0);
    let window = pow(kstar, 0.6);
    for k in lo..=hi {
        total += terms[at(k)];
        if (float(k) - kstar).abs() <= window {
            inside += terms[at(k)];
        }
    }
    (total, inside / total)
}

/// Python's `max(values)` (the first of equal maxima) and `min(values)`.
fn largest(values: impl IntoIterator<Item = f64>) -> f64 {
    values.into_iter().reduce(|m, v| if v > m { v } else { m }).unwrap()
}

fn smallest(values: impl IntoIterator<Item = f64>) -> f64 {
    values.into_iter().reduce(|m, v| if v < m { v } else { m }).unwrap()
}

#[derive(Serialize)]
struct Grid {
    interval: [u32; 2],
    grid_points: u32,
    right_endpoint_included: bool,
    sampled_max_absolute_error: PyFloat,
    sampled_argmax_tau: PyFloat,
    wider_window_discrepancy_at_argmax: PyFloat,
    #[serde(rename = "narrow_W_mass_fraction_min")]
    narrow_w_mass_fraction_min: PyFloat,
    #[serde(rename = "narrow_W_mass_fraction_max")]
    narrow_w_mass_fraction_max: PyFloat,
}

#[derive(Serialize)]
struct Calibration {
    independent_recurrence_max_difference: PyFloat,
    phase_grids: Vec<Grid>,
    interpretation: &'static str,
}

/// Phase sampling is a lower estimate of a supremum, not an upper bound.
fn renewal_calibration(selected: &[(f64, f64)]) -> Calibration {
    let target = 1.0 / black_box(4.0f64 / 3.0).ln();
    let mut agreement: Vec<f64> =
        selected.iter().map(|&(tau, value)| (renewal_recurrence(tau, 40).0 - value).abs()).collect();
    for tau in [20.0, 1000.0, 100000.0] {
        agreement.push((renewal(tau) - renewal_recurrence(tau, 40).0).abs());
    }
    assert!(largest(agreement.iter().copied()) < 5e-8, "{agreement:?}");
    let mut grids = Vec::new();
    for base in [20u32, 1000, 100000] {
        // Width 80: at tau=20 the 40-sqrt window omits about 2e-6 of a slowly decaying
        // large-deviation tail; 80 and 160 agree to ~1e-12.
        let samples: Vec<(f64, f64, f64)> = (0..400)
            .map(|j| {
                let tau = f64::from(base) + f64::from(j) / 400.0;
                let (total, inside) = renewal_recurrence(tau, 80);
                (tau, total, inside)
            })
            .collect();
        let worst = samples
            .iter()
            .copied()
            .reduce(|m, row| if (row.1 - target).abs() > (m.1 - target).abs() { row } else { m })
            .unwrap();
        let (widened, _) = renewal_recurrence(worst.0, 160);
        assert!((widened - worst.1).abs() < 5e-8, "{base} {worst:?} {widened}");
        grids.push(Grid {
            interval: [base, base + 1],
            grid_points: 400,
            right_endpoint_included: false,
            sampled_max_absolute_error: PyFloat((worst.1 - target).abs()),
            sampled_argmax_tau: PyFloat(worst.0),
            wider_window_discrepancy_at_argmax: PyFloat((widened - worst.1).abs()),
            narrow_w_mass_fraction_min: PyFloat(smallest(samples.iter().map(|row| row.2))),
            narrow_w_mass_fraction_max: PyFloat(largest(samples.iter().map(|row| row.2))),
        });
    }
    assert!(grids[0].sampled_max_absolute_error.0 > 0.01);
    Calibration {
        independent_recurrence_max_difference: PyFloat(largest(agreement)),
        phase_grids: grids,
        interpretation: "Sampled maxima only; no certified supremum, tail or roundoff bound",
    }
}

// ---- 3. Monte Carlo first passage ----

fn syr(n: u128) -> u128 {
    let n = n.checked_mul(3).and_then(|m| m.checked_add(1)).expect("no overflow");
    n >> n.trailing_zeros()
}

/// The cell `(min(floor(log2(x/n)/0.5), 11), n mod 9)` as `bin * 9 + residue`, and the steps.
fn passage_cell(start: u128) -> (Option<usize>, u32) {
    let (x, mut n) = (1u128 << X_LOG2, start);
    for steps in 0..=PASSAGE_FUEL {
        if n <= x {
            let ratio = float(i64::try_from(x).unwrap()) / float(i64::try_from(n).unwrap());
            let bin = int(ratio.log2() / 0.5).min(11);
            return (Some(index(bin) * 9 + index(n % 9)), steps);
        }
        if steps == PASSAGE_FUEL {
            return (None, steps);
        }
        n = syr(n);
    }
    unreachable!()
}

fn big(n: u32) -> BigInt {
    BigInt::from(n)
}

fn sample(kind: &str, rng: &mut PyRandom) -> u128 {
    if kind == "log60_80" {
        // The proposal probability of an odd n in block b is 2**(1-b)/20.
        // Integer rejection accepts with probability 2**b/n, so the accepted
        // weights are proportional to 1/n under the ideal uniform-random model.
        loop {
            let b = rng.randrange(&big(60), &big(80)).to_usize().unwrap();
            let n: BigInt = 2 * rng.randrange(&(BigInt::one() << (b - 1)), &(BigInt::one() << b)) + 1;
            let n = n.to_biguint().unwrap();
            if rng.randbelow(&n) < (BigUint::one() << b) {
                return n.to_u128().unwrap();
            }
        }
    }
    assert!(kind == "unif60" || kind == "unif80", "Unknown sample kind: {kind}");
    let lo = if kind == "unif60" { 60 } else { 80 };
    (rng.randrange(&(BigInt::one() << lo), &(BigInt::one() << (lo + 1))) | BigInt::one()).to_u128().unwrap()
}

#[derive(Serialize)]
struct Diagnostics {
    kind: &'static str,
    seed: u32,
    count: u32,
    fuel_exhausted: u64,
    max_syracuse_steps: u32,
}

/// The empirical law of the cells (a dict in order of first appearance) and its diagnostics.
fn law(kind: &'static str, count: u32, seed: u32) -> (SlotDict<f64>, Diagnostics) {
    let (mut rng, mut h) = (PyRandom::new(&big(seed)), SlotDict::new(12 * 9));
    let (mut exhausted, mut max_steps) = (0, 0);
    for _ in 0..count {
        let (cell, steps) = passage_cell(sample(kind, &mut rng));
        max_steps = max_steps.max(steps);
        match cell {
            None => exhausted += 1,
            Some(c) => h.add(c, 1u32, |v| v, |v, w| v + w),
        }
    }
    let mut p = SlotDict::new(12 * 9);
    for &(c, v) in &h.entries {
        p.add(c, f64::from(v) / f64::from(count), |x| x, |x, _| x);
    }
    (p, Diagnostics { kind, seed, count, fuel_exhausted: exhausted, max_syracuse_steps: max_steps })
}

fn tv(p: &SlotDict<f64>, q: &SlotDict<f64>) -> f64 {
    let set = |d: &SlotDict<f64>| {
        let keys: Vec<(u64, u64)> = d.entries.iter().map(|&(c, _)| (u64::try_from(c / 9).unwrap(), u64::try_from(c % 9).unwrap())).collect();
        PySet::from_dict(&keys)
    };
    let union = PySet::union(&set(p), &set(q));
    let differences = union.keys().map(|(bin, residue)| {
        let c = index(bin * 9 + residue);
        (p.get(c).unwrap_or(0.0) - q.get(c).unwrap_or(0.0)).abs()
    });
    float_sum(differences) / 2.0
}

// ---- The record ----

#[derive(Serialize)]
struct NumericalScope {
    arithmetic: &'static str,
    tilt_truncation: u32,
    tilts: Vec<PyFloat>,
    tilt_omitted_mass_upper_by_n: OrderedMap<PyFloat>,
    product_omitted_mass_upper_by_n: OrderedMap<PyFloat>,
    renewal_window: &'static str,
    renewal_phase_scope: &'static str,
    mc_bins: &'static str,
    mc_interpretation: &'static str,
    log_sampler: &'static str,
    passage_fuel: u32,
}

#[derive(Serialize)]
struct ReplaySummary {
    tilted_over_bound_7_5_max_by_n: OrderedMap<PyFloat>,
    renewal_values: OrderedMap<PyFloat>,
    renewal_calibration: Calibration,
    renewal_target_1_over_ln_4_3: PyFloat,
    mc_samples_per_law: u32,
    mc_coarse_same_law_tv: PyFloat,
    mc_coarse_pairwise_tv: OrderedMap<PyFloat>,
    mc_diagnostics: OrderedMap<Diagnostics>,
    fuel_exhausted: u64,
    mc_noise_diagnostic_passed: bool,
    x: String,
}

#[derive(Serialize)]
struct Manifest {
    verified_at_utc: String,
    conjecture_status: &'static str,
    written_scope: [&'static str; 4],
    external_inputs: [&'static str; 3],
    written_local_limit: &'static str,
    not_proved: [&'static str; 3],
    numerical_scope: NumericalScope,
    replay_summary: ReplaySummary,
    commands: [&'static str; 1],
    sha256: OrderedMap<String>,
}

fn sha(path: &str) -> String {
    Sha256::digest(fs::read(Path::new(ROOT).join(path)).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).unwrap(), now.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem / 60 % 60, rem % 60)
}

fn main() {
    let ratios: Vec<(u32, f64)> = (2..6).map(|n| (n, tilted_ratio(n))).collect();
    assert!(ratios.iter().all(|&(_, r)| r <= 1.0 + 1e-9), "{ratios:?}");
    let target = 1.0 / black_box(4.0f64 / 3.0).ln();
    let ren: Vec<(f64, f64)> = [300.9, 1000.37, 3000.11, 10000.5].into_iter().map(|tau| (tau, renewal(tau))).collect();
    assert!(ren.iter().all(|&(_, r)| (r - target).abs() < 1e-3), "{ren:?}");
    let calibration = renewal_calibration(&ren);
    let count = 60000;
    let (mut laws, mut diagnostics) = (Vec::new(), OrderedMap::new());
    for (key, kind, seed) in
        [("unif60", "unif60", 1), ("unif80", "unif80", 2), ("log60_80", "log60_80", 3), ("unif60_repeat", "unif60", 99)]
    {
        let (law, diagnostic) = law(kind, count, seed);
        laws.push((key, law));
        diagnostics.insert(key, diagnostic);
    }
    let law_of = |key: &str| &laws.iter().find(|entry| entry.0 == key).unwrap().1;
    let exhausted: u64 = diagnostics.values().map(|d| d.fuel_exhausted).sum();
    let noise = tv(law_of("unif60"), law_of("unif60_repeat"));
    let mut pairs = OrderedMap::new();
    for (a, b) in [("unif60", "unif80"), ("unif60", "log60_80"), ("unif80", "log60_80")] {
        pairs.insert(&format!("{a}|{b}"), tv(law_of(a), law_of(b)));
    }
    let compatible = exhausted == 0 && largest(pairs.values().copied()) < 2.0 * noise + 0.01;
    let two_to_minus_amax = pow(2.0, -f64::from(AMAX));
    let by_n = |f: &dyn Fn(u32) -> f64| {
        let mut map = OrderedMap::new();
        for &(n, _) in &ratios {
            map.insert(&n.to_string(), PyFloat(f(n)));
        }
        map
    };
    let mut ratio_map = OrderedMap::new();
    for &(n, r) in &ratios {
        ratio_map.insert(&n.to_string(), PyFloat(r));
    }
    let mut ren_map = OrderedMap::new();
    for &(tau, r) in &ren {
        ren_map.insert(&repr(tau), PyFloat(r));
    }
    let mut pair_map = OrderedMap::new();
    for (key, value) in pairs.iter() {
        pair_map.insert(key, PyFloat(*value));
    }
    let mut sha256 = OrderedMap::new();
    for file in ["docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "src/bin/verify-natural-density.rs"] {
        sha256.insert(file, sha(file));
    }
    let manifest = Manifest {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        written_scope: [
            "Lemma 2.1, Corollary 2.2, Proposition 2.3 (joint fine-scale mixing)",
            "Lemma 3.1 (renewal lemma)",
            "Proposition 4.1 and Theorem ND (natural density)",
            "Section 6 (existence of the minimum distribution)",
        ],
        external_inputs: [
            "Tao, arXiv:1909.03562 (Forum Math. Pi 2022): Props 1.9, 5.2, 7.3, Lemma 2.2, Section 3",
            "Vaaler (1985), Theorems 19-20; weighted discrepancy follows by replication and a limit",
            "Wu-Wang (2014), Theorem 1: two-sided absolute logarithm bound",
        ],
        written_local_limit: "Direct characteristic-function proof in Lemma 3.1; no Petrov theorem assumed",
        not_proved: [
            "Collatz convergence or divergence",
            "explicit constants; positive-density Collatz via numerical verification",
            "universal analytic statements by these finite numerical checks",
        ],
        numerical_scope: NumericalScope {
            arithmetic: "Python float/complex; no certified roundoff bounds",
            tilt_truncation: AMAX,
            tilts: THETAS.iter().map(|&th| PyFloat(th)).collect(),
            tilt_omitted_mass_upper_by_n: by_n(&|n| f64::from(n) * two_to_minus_amax),
            product_omitted_mass_upper_by_n: by_n(&|n| f64::from(n / 2 * (AMAX + 1)) * two_to_minus_amax),
            renewal_window: "40 sqrt(kstar) on either side; no certified tail or roundoff bound",
            renewal_phase_scope: "400 samples in each of three unit intervals; grid maxima are not uniform upper bounds",
            mc_bins: "(min(floor(log2(x/n)/0.5), 11), n mod 9)",
            mc_interpretation: "TV of coarsened empirical histograms only; heuristic noise comparison",
            log_sampler: "odd-only proposal and integer rejection; ideal accepted mass proportional to 1/n",
            passage_fuel: PASSAGE_FUEL,
        },
        replay_summary: ReplaySummary {
            tilted_over_bound_7_5_max_by_n: ratio_map,
            renewal_values: ren_map,
            renewal_calibration: calibration,
            renewal_target_1_over_ln_4_3: PyFloat(target),
            mc_samples_per_law: count,
            mc_coarse_same_law_tv: PyFloat(noise),
            mc_coarse_pairwise_tv: pair_map,
            mc_diagnostics: diagnostics,
            fuel_exhausted: exhausted,
            mc_noise_diagnostic_passed: compatible,
            x: format!("2^{X_LOG2}"),
        },
        commands: ["cargo run --release --locked --bin verify-natural-density"],
        sha256,
    };
    let out = Path::new(ROOT).join(OUT);
    fs::create_dir_all(&out).unwrap();
    fs::write(out.join("verification.json"), serde_json::to_string_pretty(&manifest).unwrap() + "\n").unwrap();
    println!("{}", serde_json::to_string_pretty(&manifest.replay_summary).unwrap());
    assert!(exhausted == 0, "{exhausted} trajectories exhausted fuel and remain unresolved");
    assert!(compatible, "{:?}", (pairs.iter().collect::<Vec<_>>(), noise));
    println!("Numerical sanity checks passed; they do not prove the written theorem.");
}

/// Each test computes thousands of values from inputs drawn with `random.Random(seed)` (which
/// `PyRandom` reproduces) and compares the SHA-256 of their bits (8 bytes each, big-endian, in
/// order) with the digest that Python 3.15.2 gave for the same computation on this machine on
/// 2026-12-02. The comments give the Python that produced each digest. Tests of the C library's
/// results run only on macOS on Apple silicon, as in `python_float`.
#[cfg(test)]
mod tests {
    use super::*;

    fn digest(values: &[f64]) -> String {
        let mut hasher = Sha256::new();
        values.iter().for_each(|v| hasher.update(v.to_bits().to_be_bytes()));
        hasher.finalize().iter().map(|b| format!("{b:02x}")).collect()
    }

    fn below(r: &mut PyRandom, n: u64) -> u64 {
        r.randbelow(&BigUint::from(n)).to_u64().unwrap()
    }

    fn pick(r: &mut PyRandom, choices: [f64; 3]) -> f64 {
        choices[index(below(r, 3))]
    }

    fn parts(out: &mut Vec<f64>, zs: &[Complex]) {
        zs.iter().for_each(|z| out.extend([z.0, z.1]));
    }

    /// r = random.Random(1); 1000 times: s = (1e-3, 1.0, 1e3)[r.randrange(3)];
    /// a, b, c, d = [(r.random() * 2 - 1) * s for _ in range(4)]; z, w = complex(a, b), complex(c, d);
    /// z * w, z * c, z / c, 0 + z, z + w. Then the same for signed zeros, with z / 3.
    #[test]
    fn complex_arithmetic_matches_python() {
        let (mut r, mut out) = (PyRandom::new(&BigInt::from(1)), Vec::new());
        for _ in 0..1000 {
            let s = pick(&mut r, [1e-3, 1.0, 1e3]);
            let v: Vec<f64> = (0..4).map(|_| (r.random() * 2.0 - 1.0) * s).collect();
            let (z, w) = ((v[0], v[1]), (v[2], v[3]));
            parts(&mut out, &[mul(z, w), scale(z, v[2]), divide(z, v[2]), from_zero(z), add(z, w)]);
        }
        for z in [(-0.0, -0.0), (0.0, -0.0), (-0.0, 1.5), (2.5, -0.0)] {
            for w in [(-0.0, -0.0), (0.0, -0.0), (1.0, 0.0), (-3.0, -0.0)] {
                parts(&mut out, &[mul(z, w), scale(z, w.0), divide(z, 3.0), from_zero(z), add(z, w)]);
            }
        }
        assert_eq!(out.len(), 10160);
        assert_eq!(digest(&out), "bbc9a7e95ba59c1c99a61f3535011f6cfdfd89eb44fcff1b9bb9db7ce7b203a2");
    }

    /// cmath.exp(-2j * cmath.pi * k / Q) for Q = 9, 27, 81, 243 and every k < Q;
    /// cmath.exp(2j * cmath.pi * th * a) for the six tilts and a = 1..70; then with
    /// r = random.Random(2): 1000 times cmath.exp(complex(0.0, (r.random() * 2 - 1) * (1.0, 10.0, 1000.0)[r.randrange(3)])),
    /// 1000 times cmath.exp(complex(r.random() * 10 - 5, (r.random() * 2 - 1) * 100)),
    /// 100 times cmath.exp(complex(708 + 1.5 * r.random(), (r.random() * 2 - 1) * 100)).
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn cexp_matches_python() {
        let mut out = Vec::new();
        for n in 2..6 {
            let q = 3u64.pow(n);
            parts(&mut out, &(0..q).map(|k| twiddle(k, q)).collect::<Vec<_>>());
        }
        for th in THETAS {
            parts(&mut out, &(1..=AMAX).map(|a| tilt(th, a)).collect::<Vec<_>>());
        }
        let mut r = PyRandom::new(&BigInt::from(2));
        for _ in 0..1000 {
            let y = r.random() * 2.0 - 1.0;
            let y = y * pick(&mut r, [1.0, 10.0, 1000.0]);
            parts(&mut out, &[cexp((0.0, y))]);
        }
        for _ in 0..1000 {
            let x = r.random() * 10.0 - 5.0;
            parts(&mut out, &[cexp((x, (r.random() * 2.0 - 1.0) * 100.0))]);
        }
        for _ in 0..100 {
            let x = 708.0 + 1.5 * r.random();
            parts(&mut out, &[cexp((x, (r.random() * 2.0 - 1.0) * 100.0))]);
        }
        assert_eq!(out.len(), 5760);
        assert_eq!(digest(&out), "567dde593adcc176446548ea2b089235c22d3dd65b70b81846b64058267875b1");
    }

    /// r = random.Random(3); 3000 times: s = (1e-3, 1.0, 1e3)[r.randrange(3)];
    /// abs(complex((r.random() * 2 - 1) * s, (r.random() * 2 - 1) * (1e-3, 1.0, 1e3)[r.randrange(3)])).
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn abs_matches_python() {
        let (mut r, mut out) = (PyRandom::new(&BigInt::from(3)), Vec::new());
        for _ in 0..3000 {
            let s = pick(&mut r, [1e-3, 1.0, 1e3]);
            let a = (r.random() * 2.0 - 1.0) * s;
            let b = r.random() * 2.0 - 1.0;
            out.push(modulus((a, b * pick(&mut r, [1e-3, 1.0, 1e3]))));
        }
        assert_eq!(digest(&out), "baf6151bb0fa604825e69ccc4ff94b26c0f6e87c78f9645df4f690e803dad136");
    }

    /// r = random.Random(4); W = (1e-8, 1.0, 1e8); 600 times
    /// sum([(r.random() * 2 - 1) * W[r.randrange(3)] for _ in range(1 + r.randrange(40))]); 600 times the
    /// sum of as many complex((r.random() * 2 - 1) * W[r.randrange(3)], (r.random() * 2 - 1) * W[r.randrange(3)]);
    /// then the sums of the lists below.
    #[test]
    fn sum_matches_python() {
        const WIDE: [f64; 3] = [1e-8, 1.0, 1e8];
        let (mut r, mut out) = (PyRandom::new(&BigInt::from(4)), Vec::new());
        for _ in 0..600 {
            let length = 1 + below(&mut r, 40);
            let xs: Vec<f64> = (0..length)
                .map(|_| {
                    let x = r.random() * 2.0 - 1.0;
                    x * pick(&mut r, WIDE)
                })
                .collect();
            out.push(float_sum(xs));
        }
        for _ in 0..600 {
            let length = 1 + below(&mut r, 40);
            let zs: Vec<Complex> = (0..length)
                .map(|_| {
                    let x = r.random() * 2.0 - 1.0;
                    let x = x * pick(&mut r, WIDE);
                    let y = r.random() * 2.0 - 1.0;
                    (x, y * pick(&mut r, WIDE))
                })
                .collect();
            parts(&mut out, &[complex_sum(zs)]);
        }
        let big = 1152921504606846976.0; // 2.0 ** 60
        for xs in [vec![-0.0], vec![-0.0, -0.0], vec![1e300, 1e300, -1e300], vec![0.1, 0.2, 0.3, -0.6], vec![big, 1.0, -big]] {
            out.push(float_sum(xs));
        }
        for zs in [vec![(-0.0, -0.0)], vec![(1.0, -0.0), (-1.0, -0.0)], vec![(0.1, 1e16), (0.2, 1.0), (0.3, -1e16)]] {
            parts(&mut out, &[complex_sum(zs)]);
        }
        assert_eq!(out.len(), 1811);
        assert_eq!(digest(&out), "85df0652fae5214a930127e75d9110fa0f5e35aa6a6123ddaeceeb6e68153b41");
    }

    /// math.lgamma(x) for x = 1..2000; r = random.Random(5); 1000 times math.lgamma(1 + r.randrange(1000000)),
    /// 1000 times math.lgamma(0.01 + r.random() * 4.99), 1000 times math.lgamma(5 + r.random() * 2995).
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn lgamma_matches_python() {
        let mut out: Vec<f64> = (1..=2000).map(|x| lgamma(float(x))).collect();
        let mut r = PyRandom::new(&BigInt::from(5));
        for _ in 0..1000 {
            out.push(lgamma(float(i64::try_from(1 + below(&mut r, 1000000)).unwrap())));
        }
        for _ in 0..1000 {
            out.push(lgamma(0.01 + r.random() * 4.99));
        }
        for _ in 0..1000 {
            out.push(lgamma(5.0 + r.random() * 2995.0));
        }
        assert_eq!(digest(&out), "97e88b0f6f9a48a2d37726ea7381937960e9f079c2002af9f28a746f8a4c8d75");
    }

    /// hash((a, b)) for a < 12 and b < 9 (8 bytes each, big-endian); and with r = random.Random(6),
    /// 400 times: two dicts d, each with r.randrange(130) assignments d[(r.randrange(12), r.randrange(9))] = 1,
    /// then the bytes [a, b] of each key of set(d0) | set(d1) in iteration order, and a byte 255.
    #[test]
    fn set_iteration_order_matches_python() {
        let mut hasher = Sha256::new();
        for a in 0..12 {
            for b in 0..9 {
                hasher.update(tuple_hash(a, b).to_be_bytes());
            }
        }
        let hashes: String = hasher.finalize().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hashes, "77f4544a354383fe7500392a10111d9952aec9e53fbbc36e975e5d7f1fb6624b");
        let (mut r, mut hasher) = (PyRandom::new(&BigInt::from(6)), Sha256::new());
        for _ in 0..400 {
            let mut sets = Vec::new();
            for _ in 0..2 {
                let mut keys = Vec::new();
                for _ in 0..below(&mut r, 130) {
                    let key = (below(&mut r, 12), below(&mut r, 9));
                    if !keys.contains(&key) {
                        keys.push(key);
                    }
                }
                sets.push(PySet::from_dict(&keys));
            }
            for (a, b) in PySet::union(&sets[0], &sets[1]).keys() {
                hasher.update([u8::try_from(a).unwrap(), u8::try_from(b).unwrap()]);
            }
            hasher.update([255]);
        }
        let order: String = hasher.finalize().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(order, "150d9d3b040748a30a77b251e8296c7a9c3d31ac2af689be931b8bb086df64ae");
    }

    /// The C library's routines in the forms the script uses. r = random.Random(7); 500 times:
    /// x = (r.random() + 1e-3) * (1.0, 1e3, 1e6)[r.randrange(3)]; y = -r.random();
    /// x ** 0.5, x ** 0.6, 2 ** y, math.log(x), math.log2(x), math.sqrt(x), math.exp(-750 + 760 * r.random());
    /// then 0.5 ** a for a = 1..70, 2.0 ** -70, math.log(2), math.log(4 / 3), math.log2(3).
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn c_library_forms_match_python() {
        let (mut r, mut out) = (PyRandom::new(&BigInt::from(7)), Vec::new());
        for _ in 0..500 {
            let x = r.random() + 1e-3;
            let x = x * pick(&mut r, [1.0, 1e3, 1e6]);
            let y = -r.random();
            out.extend([pow(x, 0.5), pow(x, 0.6), pow(2.0, y), x.ln(), x.log2(), x.sqrt()]);
            out.push((-750.0 + 760.0 * r.random()).exp());
        }
        out.extend((1..=AMAX).map(|a| pow(0.5, f64::from(a))));
        out.extend([pow(2.0, -70.0), ln_two(), black_box(4.0f64 / 3.0).ln(), beta()]);
        assert_eq!(out.len(), 3574);
        assert_eq!(digest(&out), "c71a62f4e67872219c05623f10a48829b8ae7e1648cd8741a2c710562ff46e6a");
    }

    /// `float(n)` is Python's int-to-float conversion (exact below 2^53), and a quotient of two
    /// such floats is Python's correctly rounded `n / d`.
    #[test]
    fn integer_conversion_and_division_match_python() {
        use collatz_search::python_float::quotient;
        let mut r = PyRandom::new(&BigInt::from(8));
        for _ in 0..2000 {
            let n = i64::try_from(below(&mut r, 1 << 53)).unwrap();
            let d = 1 + i64::try_from(below(&mut r, 1 << 40)).unwrap();
            assert_eq!(float(n).to_bits(), quotient(&BigInt::from(n), &BigInt::one()).to_bits());
            assert_eq!((float(n) / float(d)).to_bits(), quotient(&BigInt::from(n), &BigInt::from(d)).to_bits());
        }
        assert_eq!((round(2.5), round(3.5), round(-0.5), int(-2.7), ceil(2.000001)), (2, 4, 0, -2, 3));
    }
}
