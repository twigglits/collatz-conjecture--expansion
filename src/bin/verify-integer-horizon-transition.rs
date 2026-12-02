//! Exact finite checks for the integer horizon transition: fixed-total valuation-word laws against
//! an independent recurrence, marked transfer bounds, integer support and profile bounds for all
//! positive starts below a binary height, and support-count certificates, after authenticating
//! the parent records. No asymptotic probability theorem is checked here. It reproduces the output
//! of the Python script `verify_integer_horizon_transition.py`.

#[path = "../integer_horizon_transition.rs"]
mod integer_horizon_transition;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, erf, round};
use collatz_search::python_fraction::Fraction;
use integer_horizon_transition::{
    Authenticated, authenticate, parity_code_u64, sha, shortcut_u64, uniform_distance,
};
use num_bigint::BigInt;
use num_traits::One;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT: &str = "results/integer-horizon-transition";
const SELF_PATH: &str = "src/bin/verify-integer-horizon-transition.rs";

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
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

/// `base**exp`, exactly.
fn pw(base: i128, exp: usize) -> i128 {
    base.checked_pow(u32::try_from(exp).unwrap()).expect("no overflow")
}

/// `math.comb(n, k)`, exactly.
fn comb(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut r: u128 = 1;
    for i in 0..k {
        r = r.checked_mul(u128::try_from(n - i).unwrap()).expect("no overflow") / u128::try_from(i + 1).unwrap();
    }
    r
}

/// `math.comb(n, k)` with big integers.
fn comb_big(n: usize, k: usize) -> BigInt {
    let k = k.min(n - k);
    let mut r = BigInt::one();
    for i in 0..k {
        r = r * BigInt::from(n - i) / BigInt::from(i + 1);
    }
    r
}

fn big_pow(base: u32, exp: usize) -> BigInt {
    BigInt::from(base).pow(u32::try_from(exp).unwrap())
}

fn frac(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Fraction {
    Fraction::new(n, d)
}

/// `pow(a, -1, m)`.
fn modinv(a: i128, m: i128) -> i128 {
    let (mut r0, mut r1, mut s0, mut s1) = (m, a.rem_euclid(m), 0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (s0, s1) = (s1, s0 - q * s1);
    }
    assert!(r0 == 1, "not invertible");
    s0.rem_euclid(m)
}

/// `itertools.combinations(range(lo, hi), r)`, in lexicographic order.
fn combinations(lo: usize, hi: usize, r: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut idx: Vec<usize> = (lo..lo + r).collect();
    if lo + r > hi {
        return out;
    }
    loop {
        out.push(idx.clone());
        let mut i = r;
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            if idx[i] != hi - r + i {
                break;
            }
        }
        idx[i] += 1;
        for j in i + 1..r {
            idx[j] = idx[j - 1] + 1;
        }
    }
}

type Law = HashMap<i128, u64>;
type Laws = BTreeMap<(usize, usize), Law>;
type Words = BTreeMap<(usize, usize), Vec<(i128, i128)>>;

#[derive(Serialize)]
struct FixedTotal {
    positive_words: u64,
    fixed_total_groups: usize,
    max_total: usize,
    independent_law_constructions: u32,
}

/// Enumerated closed numerators versus an independent forward recurrence.
fn fixed_total_laws(max_total: usize) -> (Laws, Words, FixedTotal) {
    let (mut laws, mut words): (Laws, Words) = (BTreeMap::new(), BTreeMap::new());
    let mut recurrence: HashMap<(usize, usize), Law> = HashMap::new();
    recurrence.insert((0, 0), Law::from([(0, 1)]));
    let mut word_count = 0u64;
    for n in 1..=max_total {
        let q = pw(3, n);
        for t in n..=max_total {
            let (mut rows, mut counts) = (Vec::new(), Law::new());
            for cuts in combinations(1, t, n - 1) {
                let mut endpoints = vec![0usize];
                endpoints.extend(cuts);
                endpoints.push(t);
                let w: Vec<usize> = (0..n).map(|i| endpoints[i + 1] - endpoints[i]).collect();
                // Closed chronological affine numerator, rather than the DP below.
                let numerator: i128 = (0..n).map(|i| pw(3, n - i - 1) * pw(2, endpoints[i])).sum();
                let residue = (numerator * modinv(pw(2, t), q)).rem_euclid(q);
                let base_modulus = pw(2, t + 1);
                let base = ((pw(2, t) - numerator) * modinv(q, base_modulus)).rem_euclid(base_modulus);
                assert!(0 < base && base < base_modulus && base & 1 == 1);
                let (mut y, mut actual_word) = (base, Vec::new());
                for _ in 0..n {
                    y = 3 * y + 1;
                    let a = y.trailing_zeros();
                    y >>= a;
                    actual_word.push(usize::try_from(a).unwrap());
                }
                assert!(actual_word == w);
                assert!(y * pw(2, t) == q * base + numerator);
                assert!(y & 1 == 1 && y < 2 * q && y % q == residue);
                rows.push((base, y));
                *counts.entry(residue).or_insert(0) += 1;
                word_count += 1;
            }
            assert!(u128::try_from(rows.len()).unwrap() == comb(t - 1, n - 1));
            assert!(rows.iter().map(|r| r.0).collect::<HashSet<_>>().len() == rows.len());
            let mut dynamic = Law::new();
            for a in 1..=t - n + 1 {
                if let Some(previous) = recurrence.get(&(n - 1, t - a)) {
                    for (&r, &c) in previous {
                        *dynamic.entry(((3 * r + 1) * modinv(pw(2, a), q)).rem_euclid(q)).or_insert(0) += c;
                    }
                }
            }
            assert!(dynamic == counts, "{n} {t}");
            laws.insert((n, t), counts);
            words.insert((n, t), rows);
            recurrence.insert((n, t), dynamic);
        }
    }
    let report = FixedTotal {
        positive_words: word_count,
        fixed_total_groups: laws.len(),
        max_total,
        independent_law_constructions: 2,
    };
    (laws, words, report)
}

/// Half the exact L1 error, including all zero-mass fine residues.
fn mixing_error(counts: &Law, n: usize, t: usize, m: usize) -> Fraction {
    let (u, size) = (pw(3, m), pw(3, n - m));
    let (mut coarse, mut occupied): (HashMap<i128, i128>, HashMap<i128, i128>) = (HashMap::new(), HashMap::new());
    for (&r, &c) in counts {
        *coarse.entry(r % u).or_insert(0) += i128::from(c);
        *occupied.entry(r % u).or_insert(0) += 1;
    }
    let mut numerator: i128 = counts.iter().map(|(&r, &c)| (size * i128::from(c) - coarse[&(r % u)]).abs()).sum();
    numerator += coarse.iter().map(|(a, c)| (size - occupied[a]) * c).sum::<i128>();
    if n <= 5 {
        let direct: i128 = (0..pw(3, n))
            .map(|r| (size * i128::from(counts.get(&r).copied().unwrap_or(0)) - coarse.get(&(r % u)).copied().unwrap_or(0)).abs())
            .sum();
        assert!(direct == numerator);
    }
    frac(numerator, 2 * pw(2, t) * size)
}

#[derive(Serialize)]
struct Example {
    s: usize,
    #[serde(rename = "L")]
    l: u32,
    marginal_tv: String,
    marked_tv: String,
    optimized_finite_upper_bound: String,
}

#[derive(Serialize)]
struct Marked {
    positive_words: u64,
    fixed_total_groups: usize,
    max_total: usize,
    independent_law_constructions: u32,
    counts: Counter,
    exact_mixing_errors: usize,
    examples: Vec<Example>,
}

fn add_into(target: &mut HashMap<u64, u64>, source: &HashMap<u64, u64>) {
    for (&k, &v) in source {
        *target.entry(k).or_insert(0) += v;
    }
}

fn marked_checks() -> Marked {
    let max_s = 10usize;
    let (laws, words, report) = fixed_total_laws(max_s - 1);
    let mut errors: BTreeMap<(usize, usize, usize), Fraction> = BTreeMap::new();
    for (&(n, t), law) in &laws {
        for m in 1..=n {
            errors.insert((n, t, m), mixing_error(law, n, t, m));
        }
    }
    let mut counts = Counter::new();
    for (&(n, t, m), error) in &errors {
        let word_count = comb(t - 1, n - 1);
        let p = frac(word_count, pw(2, t));
        let support_lower = Fraction::one() - frac(word_count, pw(3, n - m));
        assert!(error / &p >= support_lower);
        counts.add("conditional_smoothing_support_bounds", 1);
    }
    let mut examples = Vec::new();
    for s in 2..=max_s {
        let widths: Vec<usize> = BTreeSet::from([0, 1, s / 2, s - 1, s + 2]).into_iter().collect();
        let max_length = *widths.iter().max().unwrap();
        let mut actual: HashMap<(usize, usize, u64), Vec<HashMap<u64, u64>>> = HashMap::new();
        let mut marginal: Vec<HashMap<u64, u64>> = vec![HashMap::new(); widths.len()];
        for start in (1u64..1 << s).step_by(2) {
            let (mut x, mut times) = (start, Vec::new());
            for i in 0..s {
                if x & 1 == 1 {
                    times.push(i);
                }
                x = shortcut_u64(x);
            }
            let (n, t) = (times.len() - 1, *times.last().unwrap());
            let k = start >> (t + 1);
            let code = parity_code_u64(x, u32::try_from(max_length).unwrap());
            let row = actual.entry((n, t, k)).or_insert_with(|| vec![HashMap::new(); widths.len()]);
            for (li, &l) in widths.iter().enumerate() {
                let label = code % (1u64 << l);
                *row[li].entry(label).or_insert(0) += 1;
                *marginal[li].entry(label).or_insert(0) += 1;
            }
            counts.add("actual_odd_starts", 1);
        }
        let mut joint_distances = vec![Fraction::zero(); widths.len()];
        let mut optimized_bounds = vec![Fraction::zero(); widths.len()];
        for t in 1..s {
            let (d, big_k) = (s - t, 1u64 << (s - t - 1));
            for n in 1..=t {
                let word_rows = &words[&(n, t)];
                let w = comb(t - 1, n - 1);
                let (p, qmark) = (frac(w, pw(2, t)), frac(w, pw(2, s - 1)));
                assert!(&p / Fraction::from_int(big_k) == qmark);
                let mut aggregate: Vec<HashMap<u64, u64>> = vec![HashMap::new(); widths.len()];
                for k in 0..big_k {
                    let mut predicted: Vec<HashMap<u64, u64>> = vec![HashMap::new(); widths.len()];
                    for &(base, y) in word_rows {
                        let start = base + pw(2, t + 1) * i128::from(k);
                        assert!(0 < start && start < pw(2, s) && start & 1 == 1);
                        let z = u64::try_from(y + 2 * pw(3, n) * i128::from(k)).unwrap();
                        // Select exactly the trailing zeros required by the mark.
                        let code = parity_code_u64(z, u32::try_from(d - 1 + max_length + 1).unwrap()) / 2;
                        if code % big_k == 0 {
                            let continuation = code / big_k;
                            for (li, &l) in widths.iter().enumerate() {
                                *predicted[li].entry(continuation % (1u64 << l)).or_insert(0) += 1;
                            }
                        }
                        counts.add("word_translate_checks", 1);
                    }
                    for li in 0..widths.len() {
                        let empty = HashMap::new();
                        let have = actual.get(&(n, t, k)).map_or(&empty, |row| &row[li]);
                        assert!(predicted[li] == *have, "{s} {n} {t} {k} {}", widths[li]);
                        add_into(&mut aggregate[li], &predicted[li]);
                        counts.add("marked_law_identities", 1);
                    }
                }
                for (li, &l) in widths.iter().enumerate() {
                    assert!(u128::from(aggregate[li].values().sum::<u64>()) == w);
                    let delta = &qmark
                        * uniform_distance(aggregate[li].values().copied(), u64::try_from(w).unwrap(), &BigInt::from(1u64 << l));
                    joint_distances[li] += &delta;
                    let mut bounds = vec![qmark.clone()];
                    for m in 1..=n {
                        let (size, binary) = (u128::try_from(pw(3, n - m)).unwrap(), 1u128 << (d - 1 + l));
                        let rem = size % binary;
                        let rounding = frac(rem * (binary - rem), binary * size);
                        let bound = &errors[&(n, t, m)] + &p * &rounding;
                        assert!(delta <= bound, "{s} {n} {t} {m} {l}");
                        assert!(rounding <= frac(binary, 4 * size));
                        bounds.push(bound);
                        counts.add("finite_marked_transfer_bounds", 1);
                    }
                    optimized_bounds[li] += bounds.iter().min().unwrap();
                    counts.add("exact_mark_masses", 1);
                }
            }
        }
        for (li, &l) in widths.iter().enumerate() {
            let mut empty_total = 0u64;
            for (&(n, t, _k), row) in &actual {
                if n == 0 {
                    assert!(t == 0);
                    empty_total += row[li].values().sum::<u64>();
                }
            }
            assert!(empty_total == 1);
            let empty_delta = frac(1, pw(2, s - 1)) * (Fraction::one() - frac(1, pw(2, l)));
            joint_distances[li] += &empty_delta;
            optimized_bounds[li] += &empty_delta;
            let observed = uniform_distance(marginal[li].values().copied(), 1u64 << (s - 1), &BigInt::from(1u64 << l));
            assert!(observed <= joint_distances[li] && joint_distances[li] <= optimized_bounds[li]
                && optimized_bounds[li] <= Fraction::one());
            counts.add("complete_joint_bounds", 1);
            if (s == 6 || s == max_s) && (l == s / 2 || l == s - 1 || l == s + 2) {
                examples.push(Example {
                    s,
                    l: u32::try_from(l).unwrap(),
                    marginal_tv: observed.to_string(),
                    marked_tv: joint_distances[li].to_string(),
                    optimized_finite_upper_bound: optimized_bounds[li].to_string(),
                });
            }
        }
    }
    Marked {
        positive_words: report.positive_words,
        fixed_total_groups: report.fixed_total_groups,
        max_total: report.max_total,
        independent_law_constructions: report.independent_law_constructions,
        counts,
        exact_mixing_errors: errors.len(),
        examples,
    }
}

#[derive(Serialize)]
struct Illustration {
    marginal_tv: PyFloat,
    gaussian_profile: PyFloat,
    normalized_width: PyFloat,
}

#[derive(Serialize)]
struct ProfileRow {
    s: u32,
    #[serde(rename = "L")]
    l: u32,
    starts: u64,
    distinct_horizon_states: usize,
    marginal_tv_exact: String,
    support_lower_bound_exact: String,
    joint_count_block_tv_exact: String,
    total_odd_count_tv_exact: String,
    illustration_only: Illustration,
}

#[derive(Serialize)]
struct Profile {
    heights: Vec<u32>,
    counts: Counter,
    rows: Vec<ProfileRow>,
    elapsed_seconds: PyFloat,
    scope: &'static str,
}

fn support_and_profile_checks(heights: &[u32]) -> Profile {
    let (mut rows, mut counts) = (Vec::new(), Counter::new());
    let started = Instant::now();
    for &s in heights {
        let su = usize::try_from(s).unwrap();
        let n_starts = (1u64 << s) - 1;
        let n_big = BigInt::from(n_starts);
        let mut endpoint: HashMap<u64, u64> = HashMap::new();
        let mut joint_endpoint: HashMap<(u32, u64), u64> = HashMap::new();
        let mut odds = vec![0u64; su + 1];
        let powers_three: Vec<u64> = (0..=s).map(|j| 3u64.pow(j)).collect();
        for start in 1..1u64 << s {
            let (mut x, mut j) = (start, 0u32);
            for _ in 0..s {
                j += u32::try_from(x & 1).unwrap();
                x = shortcut_u64(x);
            }
            assert!(0 < x && x < powers_three[usize::try_from(j).unwrap()]);
            *endpoint.entry(x).or_insert(0) += 1;
            *joint_endpoint.entry((j, x)).or_insert(0) += 1;
            odds[usize::try_from(j).unwrap()] += 1;
        }
        counts.add("positive_integer_horizon_checks", n_starts);
        assert!(endpoint.values().sum::<u64>() == n_starts);
        assert!(odds[0] == 0 && (1..=su).all(|j| u128::from(odds[j]) == comb(su, j)));
        counts.add("exact_binomial_prefix_histograms", 1);
        let center = (64 - 3u64.pow(s).leading_zeros() - 1) / 2;
        let mut widths = BTreeSet::from([0, s / 2, s]);
        for h in [-6i64, -3, 0, 3, 6] {
            widths.insert(u32::try_from((i64::from(center) + h).max(0)).unwrap());
        }
        let max_width = *widths.iter().max().unwrap();
        let codes: HashMap<u64, u64> = endpoint.keys().map(|&x| (x, parity_code_u64(x, max_width))).collect();
        for &l in &widths {
            let m = 1u64 << l;
            let (mut future, mut marked, mut total_odd): (HashMap<u64, u64>, HashMap<(u32, u64), u64>, HashMap<u32, u64>) =
                (HashMap::new(), HashMap::new(), HashMap::new());
            for (&x, &mult) in &endpoint {
                *future.entry(codes[&x] % m).or_insert(0) += mult;
            }
            for (&(j, x), &mult) in &joint_endpoint {
                let code = codes[&x] % m;
                *marked.entry((j, code)).or_insert(0) += mult;
                *total_odd.entry(j + code.count_ones()).or_insert(0) += mult;
            }
            let observed = uniform_distance(future.values().copied(), n_starts, &BigInt::from(m));
            // Exact support-event bound: positive states 1,...,3^h-1.
            let (mut cumulative, mut lower) = (0u128, Fraction::zero());
            for h in 0..=su {
                cumulative += comb(su, h);
                let positive_probability = frac(cumulative - 1, n_big.clone());
                let bound = positive_probability - frac(big_pow(3, h) - 1, m);
                let paper_bound = frac(cumulative, pw(2, su)) - frac(1, pw(2, su)) - frac(big_pow(3, h), m);
                assert!(observed >= bound && bound >= paper_bound);
                if bound > lower {
                    lower = bound;
                }
                counts.add("support_event_lower_bounds", 1);
            }
            let total_modulus = 1u128 << (s + l);
            let n128 = u128::from(n_starts);
            let sl = usize::try_from(s + l).unwrap();
            let overlap: u128 = total_odd
                .iter()
                .map(|(&j, &c)| (u128::from(c) * total_modulus).min(n128 * comb(sl, usize::try_from(j).unwrap())))
                .sum();
            let count_tv = frac(n128 * total_modulus - overlap, n128 * total_modulus);
            let joint_overlap: u128 = marked
                .iter()
                .map(|(&(j, _code), &c)| (u128::from(c) * total_modulus).min(n128 * comb(su, usize::try_from(j).unwrap())))
                .sum();
            let joint_tv = frac(n128 * total_modulus - joint_overlap, n128 * total_modulus);
            assert!(observed <= joint_tv && count_tv <= joint_tv);
            // Direct integer replay checks the endpoint compression independently.
            for start in 1..129u64.min(1 << s) {
                let (mut x, mut j) = (start, 0u32);
                for _ in 0..s + l {
                    j += u32::try_from(x & 1).unwrap();
                    x = shortcut_u64(x);
                }
                assert!(total_odd.get(&j).copied().unwrap_or(0) > 0);
                let (mut z, mut earlier_odds) = (start, 0u32);
                for _ in 0..s {
                    earlier_odds += u32::try_from(z & 1).unwrap();
                    z = shortcut_u64(z);
                }
                assert!(parity_code_u64(z, l) == codes[&z] % m);
                assert!(j == earlier_odds + (codes[&z] % m).count_ones());
                counts.add("direct_continuation_replays", 1);
            }
            // Illustration only. The C library's log2 and erf are what Python calls, and the
            // result is identical bit for bit on this machine (the test
            // `c_library_functions_match_python` in `src/python_float.rs` records it).
            let beta = std::hint::black_box(3f64).log2();
            let (lf, sf) = (f64::from(l), f64::from(s));
            let normalized = (lf - beta * sf / 2.0) / (beta * sf.sqrt() / 2.0);
            let gaussian = 0.5 * (1.0 + erf(normalized / 2f64.sqrt()));
            rows.push(ProfileRow {
                s,
                l,
                starts: n_starts,
                distinct_horizon_states: endpoint.len(),
                marginal_tv_exact: observed.to_string(),
                support_lower_bound_exact: lower.to_string(),
                joint_count_block_tv_exact: joint_tv.to_string(),
                total_odd_count_tv_exact: count_tv.to_string(),
                illustration_only: Illustration {
                    marginal_tv: PyFloat(observed.to_f64()),
                    gaussian_profile: PyFloat(gaussian),
                    normalized_width: PyFloat(normalized),
                },
            });
        }
        println!("checked all {n_starts} positive starts at binary height {s}");
    }
    Profile {
        heights: heights.to_vec(),
        counts,
        rows,
        elapsed_seconds: PyFloat(round(started.elapsed().as_secs_f64(), 3)),
        scope: "Finite exact identities and bounds; Gaussian comparisons do not verify a limit.",
    }
}

#[derive(Serialize)]
struct AscentRow {
    total_t: usize,
    odd_count_n: usize,
    coarse_level_m: usize,
    word_count: String,
    fine_fibre_size: String,
    conditional_tv_lower_exact: String,
    conditional_tv_lower_power_certificate: String,
}

#[derive(Serialize)]
struct Ascent {
    exact_constant_comparisons: u32,
    rows: Vec<AscentRow>,
    scope: &'static str,
}

/// Counts, not enumerations, of rare fixed-total valuation words.
fn ascent_support_certificates() -> Ascent {
    assert!(3u32.pow(5) < 2u32.pow(8));
    assert!((big_pow(5, 5) * big_pow(3, 3)).pow(4) > big_pow(2, 65));
    let mut rows = Vec::new();
    for t in [128usize, 256, 512, 1024, 2048] {
        let mut n = 1usize;
        while big_pow(3, n) < big_pow(2, t) {
            n += 1;
        }
        let m = t / 128;
        let (words, fibre) = (comb_big(t - 1, n - 1), big_pow(3, n - m));
        assert!(big_pow(3, n - 1) < big_pow(2, t) && big_pow(2, t) <= big_pow(3, n) && 8 * n > 5 * t);
        assert!(1 <= m && m <= n && 128 * m <= t);
        assert!(comb_big(t, n) * big_pow(5, n) * big_pow(3, t - n) <= big_pow(8, t));
        assert!(words.pow(32) < big_pow(2, 31 * t));
        assert!(words.pow(64) * big_pow(2, t) <= fibre.pow(64));
        let exact_lower = Fraction::one() - frac(words.clone(), fibre.clone());
        let simpler_lower = Fraction::one() - frac(1, big_pow(2, t / 64));
        assert!(exact_lower >= simpler_lower && simpler_lower > Fraction::zero());
        rows.push(AscentRow {
            total_t: t,
            odd_count_n: n,
            coarse_level_m: m,
            word_count: words.to_string(),
            fine_fibre_size: fibre.to_string(),
            conditional_tv_lower_exact: exact_lower.to_string(),
            conditional_tv_lower_power_certificate: simpler_lower.to_string(),
        });
    }
    Ascent {
        exact_constant_comparisons: 2,
        rows,
        scope: "Support-count obstruction to conditional ternary smoothing, \
                not a bound on conditional binary continuation.",
    }
}

#[derive(Serialize)]
struct Premise {
    source: &'static str,
    normalization: &'static str,
    kernel_verified: bool,
    independently_reviewed_this_turn: bool,
    external_basis: &'static str,
}

#[derive(Serialize)]
struct Report {
    status: &'static str,
    collatz_status: &'static str,
    scope: &'static str,
    dependencies: Authenticated,
    fixed_total_and_marked: Marked,
    integer_support_and_profile: Profile,
    ascent_support: Ascent,
    written_analytic_premise: Premise,
    verified_at_utc: String,
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    marked: &'a Counter,
    integers: &'a Counter,
}

fn main() {
    let mut max_height: i64 = 20;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--max-height" {
            max_height = args.next().expect("--max-height needs a value").parse().expect("an integer");
        } else if let Some(value) = arg.strip_prefix("--max-height=") {
            max_height = value.parse().expect("an integer");
        } else {
            panic!("unrecognized argument {arg}");
        }
    }
    assert!((8..=24).contains(&max_height));
    let max_height = u32::try_from(max_height).unwrap();
    let parent = authenticate();
    let finite = marked_checks();
    let mut heights = BTreeSet::from([8, max_height]);
    heights.extend((12..=max_height).step_by(4));
    let heights: Vec<u32> = heights.into_iter().collect();
    let profile = support_and_profile_checks(&heights);
    let ascent = ascent_support_certificates();
    let mut sha256 = OrderedMap::new();
    // The Python lists its own file first; the Rust lists the binary in its place. The shared
    // module is listed by the verifier that imported from the script, not here.
    let paths = [SELF_PATH, "docs/INTEGER-HORIZON-TRANSITION.md",
                 "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md", "docs/CLOCKED-PROGRESSION-MIXING.md",
                 "lean/ProfiniteErgodicity.lean", "lean/HorizonTransfer.lean",
                 "results/profinite-ergodicity/verification.json",
                 "results/horizon-transfer/verification.json",
                 "results/clocked-progression-mixing/verification.json"];
    let verified_at_utc = utc_now();
    for path in paths {
        sha256.insert(path, sha(&root(path)));
    }
    let (marked, integers) = (finite.counts.clone(), profile.counts.clone());
    let report = Report {
        status: "passed",
        collatz_status: "unresolved",
        scope: "Exact finite marked transfer and support bounds; reused authenticated kernel \
                arithmetic. All asymptotic upper bounds retain the project's written joint \
                mixing extension. No new kernel probability proof or external theorem replay.",
        dependencies: parent,
        fixed_total_and_marked: finite,
        integer_support_and_profile: profile,
        ascent_support: ascent,
        written_analytic_premise: Premise {
            source: "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md, Proposition 2.3",
            normalization: "Half L1 oscillation of P(F_n=r,A_n=t), without division by P(A_n=t).",
            kernel_verified: false,
            independently_reviewed_this_turn: false,
            external_basis: "Tao's paired Fourier and collision estimates; \
                             the marked extension is local written mathematics.",
        },
        verified_at_utc,
        sha256,
    };
    fs::create_dir_all(root(OUT)).unwrap();
    fs::write(root(&format!("{OUT}/verification.json")), pretty(&report) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: report.status, marked: &marked, integers: &integers }));
}
