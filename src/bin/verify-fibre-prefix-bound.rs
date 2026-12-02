//! Independent exact replay of the parity-prefix inverse-fibre bound: all canonical sources
//! through depth 18, even-position words against direct paths, selected complete parity-word
//! classes with their maximal fibres and large affine lifts, source windows on arithmetic
//! grids, exact square-root moment enclosures, and fresh Lean builds of five sources.
//!
//! Finite maxima are never extrapolated. It reproduces the output of the Python script
//! `verify_fibre_prefix_bound.py`.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::hash::Hash;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

const SELF_PATH: &str = "src/bin/verify-fibre-prefix-bound.rs";
const SOURCES: [&str; 5] = [
    "CollatzPacking.lean",
    "lean/FirstPassagePacking.lean",
    "lean/FinitePathPacking.lean",
    "lean/EqualWeightFibres.lean",
    "lean/FibrePrefixBound.lean",
];

/// A map whose entries keep the order they were inserted in, like a Python dict.
struct Ordered<V>(Vec<(String, V)>);

impl<V: Serialize> Serialize for Ordered<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

/// A big integer written as a JSON number.
struct Big(BigUint);

impl Serialize for Big {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::from_str::<serde_json::Number>(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

/// A counter that remembers the order in which keys first appeared, like `collections.Counter`.
struct Counter<K> {
    keys: Vec<K>,
    counts: Vec<usize>,
    index: HashMap<K, usize>,
}

impl<K: Hash + Eq + Clone> Counter<K> {
    fn new() -> Self {
        Counter { keys: Vec::new(), counts: Vec::new(), index: HashMap::new() }
    }
    fn add(&mut self, key: K) {
        match self.index.get(&key) {
            Some(&i) => self.counts[i] += 1,
            None => {
                self.index.insert(key.clone(), self.keys.len());
                self.keys.push(key);
                self.counts.push(1);
            }
        }
    }
    fn get(&self, key: &K) -> usize {
        self.index.get(key).map_or(0, |&i| self.counts[i])
    }
    fn len(&self) -> usize {
        self.keys.len()
    }
}

fn add(a: u128, b: u128) -> u128 {
    a.checked_add(b).expect("no overflow")
}

fn mul(a: u128, b: u128) -> u128 {
    a.checked_mul(b).expect("no overflow")
}

fn pow2(e: u64) -> u128 {
    1u128.checked_shl(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

fn pow3(e: u64) -> u128 {
    3u128.checked_pow(u32::try_from(e).expect("fits in u32")).expect("no overflow")
}

fn big3(e: u64) -> BigUint {
    BigUint::from(3u8).pow(u32::try_from(e).expect("fits in u32"))
}

fn big2(e: u64) -> BigUint {
    BigUint::one() << e
}

fn comb(n: u64, k: u64) -> u128 {
    let mut r = 1u128;
    for i in 0..k {
        r = mul(r, u128::from(n - i)) / u128::from(i + 1);
    }
    r
}

fn step(n: u128) -> u128 {
    if n % 2 == 1 { add(mul(3, n), 1) / 2 } else { n / 2 }
}

/// Returns (final value, odd count, positions of the even steps).
fn iterate(n: u128, k: u64) -> (u128, u64, Vec<usize>) {
    let (mut x, mut j, mut evens) = (n, 0u64, Vec::new());
    for i in 0..k {
        if x % 2 == 1 {
            j += 1;
        } else {
            evens.push(usize::try_from(i).expect("fits"));
        }
        x = step(x);
    }
    (x, j, evens)
}

fn step_big(n: &BigUint) -> BigUint {
    if n.bit(0) { (n * 3u8 + 1u8) >> 1usize } else { n >> 1usize }
}

fn iterate_big(n: &BigUint, k: u64) -> (BigUint, u64, Vec<usize>) {
    let (mut x, mut j, mut evens) = (n.clone(), 0u64, Vec::new());
    for i in 0..k {
        if x.bit(0) {
            j += 1;
        } else {
            evens.push(usize::try_from(i).expect("fits"));
        }
        x = step_big(&x);
    }
    (x, j, evens)
}

/// `pow(a, -1, m)` for coprime a and m; zero when m is 1.
fn mod_inverse(a: &BigUint, m: &BigUint) -> BigUint {
    use num_bigint::BigInt;
    if m.is_one() {
        return BigUint::zero();
    }
    let (mut r0, mut r1) = (BigInt::from(m.clone()), BigInt::from(a % m));
    let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
    while !r1.is_zero() {
        let q = &r0 / &r1;
        (r0, r1) = (r1.clone(), &r0 - &q * &r1);
        (t0, t1) = (t1.clone(), &t0 - &q * &t1);
    }
    assert!(r0.is_one(), "not invertible");
    let m = BigInt::from(m.clone());
    ((t0 % &m + &m) % &m).to_biguint().unwrap()
}

/// The terminating recurrence B(e, a), memoised.
struct Bound(HashMap<(u64, u64), BigUint>);

impl Bound {
    fn get(&mut self, e: u64, a: u64) -> BigUint {
        if let Some(v) = self.0.get(&(e, a)) {
            return v.clone();
        }
        let v = if big3(a) + 1u8 >= big2(e) {
            BigUint::one()
        } else {
            assert!(a < e);
            self.get(e - 1, a) + self.get(e, a + 1)
        };
        self.0.insert((e, a), v.clone());
        v
    }
}

#[derive(Serialize)]
struct Build {
    source: String,
    command: Vec<String>,
    returncode: i32,
    log: String,
}

fn build_lean(root: &Path, out: &Path, directory: &Path) -> Vec<Build> {
    let mut builds = Vec::new();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.join(format!("{stem}.olean"));
        let log = out.join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(root)
            .env("LEAN_PATH", directory)
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["sorryAx", "ofReduceBool", "warning:"].iter().any(|s| text.contains(s)));
        builds.push(Build {
            source: source.to_string(),
            command,
            returncode,
            log: format!("results/fibre-prefix-bound/{stem}.log"),
        });
        println!("Lean passed: {source}");
    }
    builds
}

#[derive(Serialize)]
struct Maximum {
    odd_count: u64,
    even_count: u64,
    count: usize,
    target_residue: u128,
    recurrence_bound: Big,
}

#[derive(Serialize)]
struct WindowRow {
    depth: u64,
    canonical_sources: u128,
    maxima_by_even_count: Vec<Maximum>,
}

#[derive(Serialize)]
struct Windows {
    source_depth_pairs: u128,
    complete_depths: [u64; 2],
    rows: Vec<WindowRow>,
}

type Direct = HashMap<u64, Counter<(u64, u128)>>;

fn complete_windows(bound: &mut Bound) -> (Windows, Direct) {
    let (mut rows, mut direct, mut total) = (Vec::new(), HashMap::new(), 0u128);
    let table: Vec<BigUint> = (0..=18).map(|e| bound.get(e, 0)).collect();
    for k in 0..19u64 {
        let mut counts: Counter<(u64, u128)> = Counter::new();
        let mut spans: HashMap<(u64, u128), (u128, u128)> = HashMap::new();
        for n in 0..pow2(k) {
            let (y, j, evens) = iterate(n, k);
            let mut e_sum = 0u128;
            for (r, &i) in evens.iter().enumerate() {
                let r = u64::try_from(r).unwrap();
                let i = u64::try_from(i).unwrap();
                let exponent = (j + r).checked_sub(i).expect("nonnegative exponent");
                e_sum = add(e_sum, mul(pow2(i), pow3(exponent)));
            }
            assert!(mul(pow2(k), add(y, 1)) == add(mul(pow3(j), add(n, 1)), e_sum));
            assert!(y < pow3(j));
            counts.add((j, y));
            spans.entry((j, y)).and_modify(|s| s.1 = n).or_insert((n, n));
            total += 1;
        }
        let mut maxima: Vec<(u64, Maximum)> = Vec::new();
        for (&(j, y), &count) in counts.keys.iter().zip(&counts.counts) {
            let e = k - j;
            let (lo, hi) = spans[&(j, y)];
            assert!(BigUint::from(count) <= table[usize::try_from(e).unwrap()]);
            if e != 0 {
                assert!(add(hi, 1) < add(lo, pow2(e)));
            } else {
                assert!(lo == hi);
            }
            let row = Maximum {
                odd_count: j,
                even_count: e,
                count,
                target_residue: y,
                recurrence_bound: Big(table[usize::try_from(e).unwrap()].clone()),
            };
            match maxima.iter_mut().find(|m| m.0 == e) {
                Some(m) => {
                    if count > m.1.count {
                        m.1 = row;
                    }
                }
                None => {
                    if count > 0 {
                        maxima.push((e, row));
                    }
                }
            }
        }
        if k <= 12 {
            direct.insert(k, counts);
        }
        rows.push(WindowRow {
            depth: k,
            canonical_sources: pow2(k),
            maxima_by_even_count: maxima.into_iter().map(|m| m.1).collect(),
        });
        println!("direct depth {k}: all {} canonical sources", pow2(k));
    }
    (Windows { source_depth_pairs: total, complete_depths: [0, 18], rows }, direct)
}

/// Calls `f` with every k-choose-e position set in lexicographic order.
fn for_each_combination(k: usize, e: usize, f: &mut impl FnMut(&[usize])) {
    if e > k {
        return;
    }
    let mut c: Vec<usize> = (0..e).collect();
    loop {
        f(&c);
        let Some(i) = (0..e).rev().find(|&i| c[i] < k - e + i) else { return };
        c[i] += 1;
        for t in i + 1..e {
            c[t] = c[t - 1] + 1;
        }
    }
}

struct WordClass {
    k: u64,
    e: usize,
    terms: Vec<Vec<BigUint>>,
}

impl WordClass {
    fn new(e: u64, j: u64) -> Self {
        let k = e + j;
        let terms = (0..e)
            .map(|r| {
                (0..k)
                    .map(|i| if r <= i && i <= j + r { big2(i) * big3(j + r - i) } else { BigUint::zero() })
                    .collect()
            })
            .collect();
        WordClass { k, e: usize::try_from(e).unwrap(), terms }
    }
    fn words(&self, f: &mut impl FnMut(&[usize], &BigUint)) {
        let mut current = BigUint::zero();
        for_each_combination(usize::try_from(self.k).unwrap(), self.e, &mut |p| {
            current.set_zero();
            for (r, &i) in p.iter().enumerate() {
                current += &self.terms[r][i];
            }
            f(p, &current);
        });
    }
}

fn word_counter(bound: &mut Bound, e: u64, j: u64) -> (Counter<BigUint>, WordClass) {
    let class = WordClass::new(e, j);
    let modulus = big3(j);
    let mut counts = Counter::new();
    class.words(&mut |_, big_e| counts.add(big_e % &modulus));
    assert!(counts.counts.iter().sum::<usize>() as u128 == comb(e + j, e));
    assert!(BigUint::from(*counts.counts.iter().max().unwrap()) <= bound.get(e, 0));
    (counts, class)
}

#[derive(Serialize)]
struct WordRow {
    even_count: u64,
    odd_count: u64,
    depth: u64,
    parity_words: u128,
    complete_target_residue_classes: Big,
    nonempty_fibres: usize,
    maximum: usize,
    recurrence_bound: Big,
    witness_target_residue: Big,
    complete_canonical_witness_members: Vec<Big>,
    maximum_valid_for_all_targets_at_this_depth_and_weight: bool,
    maximum_extrapolated_to_other_depths: bool,
}

#[derive(Serialize)]
struct WordChecks {
    small_words_compared_with_direct_trajectories: u128,
    selected_parity_words: u128,
    direct_witness_lift_checks: u64,
    rows: Vec<WordRow>,
}

fn parity_word_checks(bound: &mut Bound, direct: &Direct) -> WordChecks {
    let mut small_words = 0u128;
    for k in 0..13u64 {
        let targets = &direct[&k];
        for j in 0..=k {
            let (counts, _) = word_counter(bound, k - j, j);
            let modulus = big3(j);
            let inv2 = mod_inverse(&big2(k), &modulus);
            let translated: HashMap<BigUint, usize> = counts
                .keys
                .iter()
                .zip(&counts.counts)
                .map(|(r, &c)| ((r * &inv2 + &modulus - 1u8) % &modulus, c))
                .collect();
            let expected: HashMap<BigUint, usize> = targets
                .keys
                .iter()
                .zip(&targets.counts)
                .filter(|((jj, _), _)| *jj == j)
                .map(|(&(_, y), &c)| (BigUint::from(y), c))
                .collect();
            assert!(translated == expected);
            small_words += counts.counts.iter().map(|&c| c as u128).sum::<u128>();
        }
    }
    let selected: [(u64, u64); 17] = [
        (2, 64), (3, 48), (4, 32), (5, 24), (6, 16), (7, 16), (8, 16), (9, 7), (9, 8),
        (9, 15), (10, 9), (11, 9), (12, 11), (13, 10), (14, 9), (15, 9), (16, 8),
    ];
    let (mut rows, mut total, mut lifts) = (Vec::new(), 0u128, 0u64);
    for (e, j) in selected {
        let (k, modulus) = (e + j, big3(j));
        let (counts, class) = word_counter(bound, e, j);
        // `max` with first-seen tie-breaking, as Python's max over a dict.
        let mut best = 0;
        for i in 0..counts.len() {
            if counts.counts[i] > counts.counts[best] {
                best = i;
            }
        }
        let (residue, maximum) = (counts.keys[best].clone(), counts.counts[best]);
        let target = (&residue * mod_inverse(&big2(k), &modulus) + &modulus - 1u8) % &modulus;
        let inv3 = mod_inverse(&modulus, &big2(k));
        let mut members: Vec<BigUint> = Vec::new();
        class.words(&mut |positions, big_e| {
            if big_e % &modulus != residue {
                return;
            }
            let mut nplus = (big2(k) - (big_e * &inv3) % big2(k)) % big2(k);
            if nplus.is_zero() {
                nplus = big2(k);
            }
            let n = &nplus - 1u8;
            assert!(big2(k) * (&target + 1u8) == &modulus * &nplus + big_e);
            for q in [BigUint::zero(), BigUint::one(), big2(100) + 37u8] {
                let (actual_y, actual_j, actual_positions) = iterate_big(&((big2(k) * &q) + &n), k);
                assert!(actual_y == &modulus * &q + &target && actual_j == j);
                assert!(actual_positions == positions);
                lifts += 1;
            }
            members.push(n);
        });
        let set: BTreeSet<&BigUint> = members.iter().collect();
        assert!(members.len() == maximum && maximum == set.len());
        let (lo, hi) = (members.iter().min().unwrap().clone(), members.iter().max().unwrap().clone());
        assert!(hi + 1u8 < lo + big2(e));
        members.sort();
        rows.push(WordRow {
            even_count: e,
            odd_count: j,
            depth: k,
            parity_words: comb(k, e),
            complete_target_residue_classes: Big(modulus),
            nonempty_fibres: counts.len(),
            maximum,
            recurrence_bound: Big(bound.get(e, 0)),
            witness_target_residue: Big(target),
            complete_canonical_witness_members: members.into_iter().map(Big).collect(),
            maximum_valid_for_all_targets_at_this_depth_and_weight: true,
            maximum_extrapolated_to_other_depths: false,
        });
        total += comb(k, e);
        println!("word class e={e}, j={j}: {} words, maximum {maximum}", comb(k, e));
    }
    let nine = |j: u64| rows.iter().find(|r| r.even_count == 9 && r.odd_count == j).unwrap().maximum;
    assert!(nine(7) == 25 && nine(8) == 26);
    WordChecks {
        small_words_compared_with_direct_trajectories: small_words,
        selected_parity_words: total,
        direct_witness_lift_checks: lifts,
        rows,
    }
}

#[derive(Serialize)]
struct Grid {
    spacing_exponent: u64,
    offset: u128,
    index_interval: [u64; 2],
    depth_interval: [u64; 2],
    complete_infinite_grid_fibre: bool,
}

#[derive(Serialize)]
struct GridChecks {
    source_depth_pairs: u128,
    grids: Vec<Grid>,
    two_even_sharp_lift_checks: u64,
}

fn grid_checks(bound: &mut Bound) -> GridChecks {
    let (mut rows, mut pairs) = (Vec::new(), 0u128);
    for a in 0..7u64 {
        let q = pow3(a);
        let offsets: BTreeSet<u128> = [0, 1, q - 1, add(q, 7), add(pow2(80), 19)].into_iter().collect();
        for r in offsets {
            let mut values: Vec<u128> = (0..128u128).map(|x| add(mul(q, x), r)).collect();
            let mut weights = vec![0u64; 128];
            for k in 0..21u64 {
                let mut counts: Counter<(u128, u64)> = Counter::new();
                for (&v, &w) in values.iter().zip(&weights) {
                    counts.add((v, w));
                }
                for (&(_, j), &size) in counts.keys.iter().zip(&counts.counts) {
                    assert!(BigUint::from(size) <= bound.get(k - j, a));
                }
                pairs += 128;
                for (v, w) in values.iter_mut().zip(weights.iter_mut()) {
                    *w += u64::try_from(*v % 2).unwrap();
                    *v = step(*v);
                }
            }
            rows.push(Grid {
                spacing_exponent: a,
                offset: r,
                index_interval: [0, 127],
                depth_interval: [0, 20],
                complete_infinite_grid_fibre: false,
            });
        }
    }
    for q in [BigUint::zero(), BigUint::one(), BigUint::from(17u8), big2(256) + 33u8] {
        for n in [&q * 8u8 + 4u8, &q * 8u8 + 5u8] {
            let (y, j, _) = iterate_big(&n, 3);
            assert!(y == &q * 3u8 + 2u8 && j == 1);
        }
    }
    GridChecks { source_depth_pairs: pairs, grids: rows, two_even_sharp_lift_checks: 8 }
}

/// Encloses sqrt(num/den) in integer units of 1/scale.
fn sqrt_interval(num: &BigUint, den: &BigUint, scale: &BigUint) -> (u128, u128) {
    let target = num * scale * scale;
    let lo = (&target / den).sqrt();
    assert!(&lo * &lo * den <= target && target < (&lo + 1u8) * (&lo + 1u8) * den);
    let hi = if &lo * &lo * den == target { lo.clone() } else { &lo + 1u8 };
    (u128::try_from(lo).expect("fits"), u128::try_from(hi).expect("fits"))
}

#[derive(Serialize)]
struct MomentRow {
    depth: u64,
    complete_target_classes: u128,
    interval_scale: u128,
    maximum_upper_numerator: u128,
    rate_lower_numerator: u128,
    uniform_constant_checked: u128,
    mean_combinatorial_identity_checked: bool,
}

#[derive(Serialize)]
struct MomentChecks {
    complete_target_classes: u128,
    rows: Vec<MomentRow>,
    arithmetic: &'static str,
}

fn moment_checks(direct: &Direct) -> MomentChecks {
    let (scale, mut rows, mut total) = (pow2(80), Vec::new(), 0u128);
    let big_scale = BigUint::from(scale);
    let b = |n: u32| BigUint::from(n);
    assert!(b(1000).pow(24) < b(2).pow(19) * b(579).pow(24));
    assert!(b(1000).pow(24) < b(3).pow(19) * b(421).pow(24));
    assert!(b(2).pow(19) * b(2000).pow(24) < b(3).pow(12) * b(1999).pow(24));
    for k in 0..10u64 {
        let counts = &direct[&k];
        let unit: Vec<(u128, u128)> =
            (0..=k).map(|j| sqrt_interval(&big3(j), &big2(k), &big_scale)).collect();
        let (rate_lo, _) = sqrt_interval(&big3(k), &big2(k), &big_scale);
        let (mut sum_lo, mut sum_hi, mut maximum_hi) = (0u128, 0u128, 0u128);
        for residue in 0..pow3(k) {
            // Choose y=3^k+residue: all complete fibres then have positive sources.
            let (mut lo, mut hi) = (0u128, 0u128);
            for j in 0..=k {
                let count = counts.get(&(j, residue % pow3(j))) as u128;
                let u = unit[usize::try_from(j).unwrap()];
                lo = add(lo, mul(count, u.0));
                hi = add(hi, mul(count, u.1));
            }
            assert!(hi <= mul(4000, rate_lo));
            maximum_hi = maximum_hi.max(hi);
            sum_lo = add(sum_lo, lo);
            sum_hi = add(sum_hi, hi);
            total += 1;
        }
        // Check the exact combinatorial identity behind the written average.
        let (mut expected_lo, mut expected_hi) = (0u128, 0u128);
        for j in 0..=k {
            let w = mul(comb(k, j), pow3(k - j));
            let u = unit[usize::try_from(j).unwrap()];
            expected_lo = add(expected_lo, mul(w, u.0));
            expected_hi = add(expected_hi, mul(w, u.1));
        }
        assert!((sum_lo, sum_hi) == (expected_lo, expected_hi));
        rows.push(MomentRow {
            depth: k,
            complete_target_classes: pow3(k),
            interval_scale: scale,
            maximum_upper_numerator: maximum_hi,
            rate_lower_numerator: rate_lo,
            uniform_constant_checked: 4000,
            mean_combinatorial_identity_checked: true,
        });
    }
    MomentChecks {
        complete_target_classes: total,
        rows,
        arithmetic: "exact integer square-root enclosures; no floating-point decisions",
    }
}

#[derive(Serialize)]
struct Recurrence {
    even_count: u64,
    bound: Big,
}

#[derive(Serialize)]
struct Replay {
    all_checks_passed: bool,
    canonical_windows: Windows,
    parity_words: WordChecks,
    arithmetic_grids: GridChecks,
    square_root_moments: MomentChecks,
    recurrence_values: Vec<Recurrence>,
    collatz_status: &'static str,
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    conjecture_status: &'static str,
    kernel_scope: [&'static str; 7],
    written_scope: [&'static str; 5],
    python_scope: [&'static str; 6],
    not_proved: [&'static str; 8],
    external_proof_inputs: [&'static str; 0],
    lean_version: String,
    builds: Vec<Build>,
    sha256: Ordered<String>,
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
fn utc_now() -> String {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(now.as_secs()).expect("fits in i64"), now.subsec_micros());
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
    let fraction = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{fraction}+00:00",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = root.join("results/fibre-prefix-bound");
    fs::create_dir_all(&out).unwrap();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = env::temp_dir().join(format!("collatz-fibre-prefix-{:x}{:x}", std::process::id(), nanos));
    fs::create_dir(&directory).unwrap();
    let result = std::panic::catch_unwind(|| build_lean(&root, &out, &directory));
    fs::remove_dir_all(&directory).unwrap();
    let builds = result.unwrap_or_else(|_| std::process::exit(1));
    let mut bound = Bound(HashMap::new());
    let (windows, direct) = complete_windows(&mut bound);
    let words = parity_word_checks(&mut bound, &direct);
    let grids = grid_checks(&mut bound);
    let moments = moment_checks(&direct);
    let recurrence: Vec<Recurrence> =
        (0..129).map(|e| Recurrence { even_count: e, bound: Big(bound.get(e, 0)) }).collect();
    let replay = Replay {
        all_checks_passed: true,
        canonical_windows: windows,
        parity_words: words,
        arithmetic_grids: grids,
        square_root_moments: moments,
        recurrence_values: recurrence,
        collatz_status: "unresolved",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = [
        "CollatzPacking.lean",
        "lean/FirstPassagePacking.lean",
        "lean/FinitePathPacking.lean",
        "lean/EqualWeightFibres.lean",
        "lean/FibrePrefixBound.lean",
        "docs/FIBRE-PREFIX-BOUND.md",
        SELF_PATH,
        "results/equal-weight-fibres/verification.json",
        "results/fibre-prefix-bound/replay.json",
    ]
    .map(String::from)
    .to_vec();
    files.extend(builds.iter().map(|b| b.log.clone()));
    let lean_version = Command::new("lean").arg("--version").output().expect("could not start lean");
    assert!(lean_version.status.success());
    let record = Record {
        verified_at_utc: utc_now(),
        conjecture_status: "unresolved",
        kernel_scope: [
            "strict fibre diameter below 2^e-1 when e>0",
            "exact parity images of grids with spacing 3^a",
            "terminating universal recurrence B(e,a)",
            "every finite same-time same-weight grid fibre has size at most B(e,a)",
            "every finite unrestricted fibre has size at most B(e,0)",
            "two even steps give at most two sources, with an all-index sharp family",
            "exact integer comparisons supporting a rational analytic exponent",
        ],
        written_scope: [
            "B(e,0)<=2*(2^delta)^e where 2^-delta+3^-delta=1",
            "uniform coefficient-moment bound for s>delta*log(2)/log(3)",
            "square-root coefficient moment at most 4000*(3/2)^(k/2)",
            "all-odd targets show optimal time-exponential rate in the proved range",
            "averaging prevents that rate below s=log(3/2)/log(3)",
        ],
        python_scope: [
            "all canonical sources through depth18",
            "independent even-position words versus direct paths through depth12",
            "selected complete parity-word classes through64 odd steps",
            "reconstructed maximal fibres and large positive affine lifts",
            "finite source windows on arithmetic grids",
            "exact interval checks of square-root moments and complete target averaging through depth9",
        ],
        not_proved: [
            "exact universal fibre maxima for e>=3",
            "the optimal coefficient-moment threshold",
            "vanishing or reusable contraction of actual survivor mass",
            "unbounded fibre growth along a particular forward orbit",
            "universal pointwise descent",
            "exclusion of nontrivial positive cycles",
            "exclusion of divergent positive orbits",
            "the full Collatz conjecture",
        ],
        external_proof_inputs: [],
        lean_version: String::from_utf8(lean_version.stdout).unwrap().trim().to_string(),
        builds,
        sha256: Ordered(
            files
                .iter()
                .map(|f| (f.clone(), hex(&Sha256::digest(fs::read(root.join(f)).unwrap()))))
                .collect(),
        ),
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("All checks passed. The stronger fibre bound does not prove Collatz.");
}
