//! Finite support for the written clocked progression-mixing argument: Lean builds of the three
//! files behind it, exact residue and seed laws, finite conditional pair convolutions, and
//! all-cutoff transfer on actual matched ordinary-clock landings. No finite check here certifies
//! asymptotic Fourier decay, mixing, or Collatz. It reproduces the output of the Python script
//! `verify_clocked_progression_mixing.py`.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-clocked-progression-mixing.rs";
const OUT_DIR: &str = "results/clocked-progression-mixing";
const SOURCES: [&str; 3] =
    ["lean/DeficitLimitLaw.lean", "lean/DeficitClockMoment.lean", "lean/ClockedProgressionMixing.lean"];
const THEOREMS: [&str; 10] = [
    "preimage_residue_transfer", "seed_one_cleared", "seed_two_cleared", "prepend_affine_offset",
    "matched_window_interval", "matched_window_pair", "matched_alive_cell", "weighted_error_sum",
    "coupling_mean_error", "neutral_bulk_balance",
];
const PRIOR: &str = "results/censored-progression-transport/verification.json";

/// An ordered map, like a Python dict.
#[derive(Clone, Default)]
struct Ordered<T>(Vec<(String, T)>);

impl<T: Serialize> Serialize for Ordered<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

impl Ordered<u64> {
    /// Counts in the order of their first increment, like a Python `Counter`.
    fn add(&mut self, key: &str) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 += 1,
            None => self.0.push((key.to_owned(), 1)),
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(path: &Path) -> String {
    hex(&Sha256::digest(fs::read(path).unwrap()))
}

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn pretty<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap()
}

/// An exact rational, reduced with a positive denominator, like `Fraction`.
#[derive(Clone, PartialEq, Eq)]
struct Fr {
    n: BigInt,
    d: BigInt,
}

fn gcd(a: BigUint, b: BigUint) -> BigUint {
    let (mut a, mut b) = (a, b);
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

impl Fr {
    fn new(n: BigInt, d: BigInt) -> Fr {
        assert!(!d.is_zero());
        let g = BigInt::from(gcd(n.magnitude().clone(), d.magnitude().clone()));
        let (mut n, mut d) = if g.is_zero() { (n, d) } else { (n / &g, d / &g) };
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Fr { n, d }
    }
    fn int(n: i128) -> Fr {
        Fr { n: BigInt::from(n), d: BigInt::one() }
    }
    fn ratio(n: u128, d: u128) -> Fr {
        Fr::new(BigInt::from(n), BigInt::from(d))
    }
    fn add(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
    }
    fn sub(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
    }
    fn mul(&self, o: &Fr) -> Fr {
        Fr::new(&self.n * &o.n, &self.d * &o.d)
    }
    fn abs(&self) -> Fr {
        Fr { n: self.n.abs(), d: self.d.clone() }
    }
    fn le(&self, o: &Fr) -> bool {
        &self.n * &o.d <= &o.n * &self.d
    }
}

/// `[numerator, denominator]` as JSON numbers of any size.
struct Ratio(Fr);

impl Serialize for Ratio {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number = |v: &BigInt| serde_json::Number::from_str(&v.to_string()).unwrap();
        [number(&self.0.n), number(&self.0.d)].serialize(serializer)
    }
}

/// `itertools.product` of the ranges `[low, high)`, in the same order.
fn product(ranges: &[(u64, u64)]) -> Vec<Vec<u64>> {
    let mut out = vec![Vec::new()];
    for &(low, high) in ranges {
        let mut next = Vec::new();
        for prefix in &out {
            for v in low..high {
                let mut p = prefix.clone();
                p.push(v);
                next.push(p);
            }
        }
        out = next;
    }
    out
}

fn pow3(k: usize) -> u128 {
    3u128.checked_pow(u32::try_from(k).unwrap()).expect("no overflow")
}

/// `pow(2, -a, modulus)` for odd `modulus`.
fn inv2(a: u64, modulus: u128) -> u128 {
    let half = (modulus + 1) / 2;
    let mut r = 1 % modulus;
    for _ in 0..a {
        r = r * half % modulus;
    }
    r
}

/// 2^s * Aff_word(u) = 3^len(word) * u + b, computed integrally: `(3^len, s, b)`.
fn affine(word: &[u64]) -> (u128, u64, u128) {
    let (mut s, mut b, mut power) = (0u64, 0u128, 1u128);
    for &a in word {
        b = 3u128.checked_mul(b).and_then(|v| v.checked_add(1u128 << s)).expect("no overflow");
        s += a;
        power = power.checked_mul(3).expect("no overflow");
    }
    (power, s, b)
}

/// Independent modular composition of x -> (3x+1)/2^a, from x=0.
fn offset_mod(word: &[u64], modulus: u128) -> u128 {
    let mut x = 0u128;
    for &a in word {
        x = (3 * x + 1) * inv2(a, modulus) % modulus;
    }
    x
}

fn reverse_mod(word: &[u64], modulus: u128) -> u128 {
    let (mut s, mut result) = (0u64, 0u128);
    for (i, &a) in word.iter().enumerate() {
        s += a;
        result = (result + pow3(i) % modulus * inv2(s, modulus)) % modulus;
    }
    result
}

#[derive(Serialize)]
struct SeedRow {
    random_word_length: usize,
    valuation_cutoff: u64,
    ambient_modulus: u128,
    smoothing_modulus: u128,
    retained_mass: Ratio,
    omitted_mass: Ratio,
    #[serde(rename = "truncated_joint_L1_oscillation")]
    truncated_joint_l1_oscillation: Ordered<Ratio>,
}

fn seed_checks(counts: &mut Ordered<u64>) -> Vec<SeedRow> {
    let mut rows = Vec::new();
    let limit = 5u64;
    for n in 1..7usize {
        let modulus = pow3(n + 1);
        let low = pow3(n.min(2));
        let scale = 1u128 << (limit * u64::try_from(n).unwrap());
        // laws[r][s][residue]
        let mut laws: Vec<BTreeMap<u64, Vec<i128>>> = vec![BTreeMap::new(), BTreeMap::new(), BTreeMap::new()];
        let m = usize::try_from(modulus).unwrap();
        for word in product(&vec![(1, limit + 1); n]) {
            let (p, s, b) = affine(&word);
            let f = offset_mod(&word, modulus);
            assert!(f == b % modulus * inv2(s, modulus) % modulus);
            let reversed: Vec<u64> = word.iter().rev().copied().collect();
            assert!(f == reverse_mod(&reversed, modulus));
            counts.add("affine_modular_and_reversal_checks");
            let weight = i128::try_from(1u128 << (limit * u64::try_from(n).unwrap() - s)).unwrap();
            laws[0].entry(s).or_insert_with(|| vec![0; m])[usize::try_from(f).unwrap()] += weight;
            for (r, c) in [(1u128, 2u64), (2, 1)] {
                let seeded = (f + p * inv2(s, modulus) % modulus * r) % modulus;
                let mut augmented = vec![c];
                augmented.extend(&word);
                assert!(seeded == offset_mod(&augmented, modulus));
                assert!(seeded % pow3(n) == f % pow3(n));
                laws[usize::try_from(r).unwrap()].entry(s).or_insert_with(|| vec![0; m])
                    [usize::try_from(seeded).unwrap()] += weight;
                counts.add("seeded_offset_and_low_marginal_checks");
            }
            // A representative of every initial source class, odd and positive.
            for u in [1u128, 3, 5] {
                let z = p * u + b;
                for r in 0..3u128 {
                    let lhs = i128::try_from(z).unwrap() - i128::try_from(b).unwrap()
                        - i128::try_from(p * r).unwrap();
                    assert!((lhs % i128::try_from(modulus).unwrap() == 0) == (u % 3 == r));
                    counts.add("cleared_inverse_congruence_checks");
                }
            }
        }
        let total: i128 = laws[0].values().map(|v| v.iter().sum::<i128>()).sum();
        let mass = Fr::ratio(u128::try_from(total).unwrap(), scale);
        let q = (1u128 << limit) - 1;
        let expected = Fr::ratio(q.pow(u32::try_from(n).unwrap()), (1u128 << limit).pow(u32::try_from(n).unwrap()));
        assert!(mass == expected);
        let mut oscillations = Ordered(Vec::new());
        let lowu = usize::try_from(low).unwrap();
        for r in 0..3usize {
            let mut numerator = 0i128;
            let factor = i128::try_from(modulus / low).unwrap();
            for (s, full) in &laws[r] {
                let mut coarse = vec![0i128; lowu];
                let mut base = vec![0i128; lowu];
                for residue in 0..m {
                    coarse[residue % lowu] += full[residue];
                    base[residue % lowu] += laws[0][s][residue];
                }
                assert!(coarse == base);
                counts.add("exact_joint_low_marginal_checks");
                for y in 0..m {
                    numerator += (factor * full[y] - coarse[y % lowu]).abs();
                }
            }
            oscillations.0.push((
                r.to_string(),
                Ratio(Fr::ratio(u128::try_from(numerator).unwrap(), u128::try_from(factor).unwrap() * scale)),
            ));
        }
        rows.push(SeedRow {
            random_word_length: n,
            valuation_cutoff: limit,
            ambient_modulus: modulus,
            smoothing_modulus: low,
            retained_mass: Ratio(mass.clone()),
            omitted_mass: Ratio(Fr::int(1).sub(&mass)),
            truncated_joint_l1_oscillation: oscillations,
        });
    }
    rows
}

fn pair_word(totals: &[u64], splits: &[u64], fixed: u64) -> Vec<u64> {
    let mut word = Vec::new();
    for (&b, &j) in totals.iter().zip(splits) {
        word.push(b - j);
        word.push(j);
    }
    word.push(fixed);
    word
}

/// Exact conditional laws underlying the odd-length paired product.
fn pair_convolutions(counts: &mut Ordered<u64>) {
    for pairs in 1..4usize {
        let length = 2 * pairs + 1;
        let modulus = pow3(length);
        for totals in product(&vec![(2, 6); pairs]) {
            let split_ranges: Vec<(u64, u64)> = totals.iter().map(|&b| (1, b)).collect();
            for fixed in [1u64, 2] {
                let total_sum: u64 = totals.iter().sum::<u64>() + fixed;
                let mut direct: HashMap<u128, u128> = HashMap::new();
                for splits in product(&split_ranges) {
                    let word = pair_word(&totals, &splits, fixed);
                    assert!(word.iter().sum::<u64>() == total_sum);
                    *direct.entry(reverse_mod(&word, modulus)).or_default() += 1;
                }
                let mut law: HashMap<u128, u128> = HashMap::from([(0, 1)]);
                let mut cumulative = 0u64;
                for (j, &b) in totals.iter().enumerate() {
                    cumulative += b;
                    let coefficient = pow3(2 * j) * inv2(cumulative, modulus) % modulus;
                    let mut piece: HashMap<u128, u128> = HashMap::new();
                    for a in 1..b {
                        *piece.entry(coefficient * ((1u128 << a) + 3) % modulus).or_default() += 1;
                    }
                    let mut combined: HashMap<u128, u128> = HashMap::new();
                    for (u, wu) in &law {
                        for (v, wv) in &piece {
                            *combined.entry((u + v) % modulus).or_default() += wu * wv;
                        }
                    }
                    law = combined;
                }
                let last = pow3(length - 1) * inv2(total_sum, modulus) % modulus;
                let shifted: HashMap<u128, u128> = law.iter().map(|(u, w)| ((u + last) % modulus, *w)).collect();
                assert!(shifted == direct);
                counts.add("conditional_pair_convolution_identities");
                // For even length, remove its first coordinate; the fixed last coordinate is
                // then unpaired at the reduced odd length.
                for first in [1u64, 2, 3] {
                    for splits in product(&split_ranges) {
                        let tail = pair_word(&totals, &splits, fixed);
                        let ambient = 3 * modulus;
                        let mut head = vec![first];
                        head.extend(&tail);
                        let left = reverse_mod(&head, ambient);
                        let right = inv2(first, ambient) * (1 + 3 * reverse_mod(&tail, modulus)) % ambient;
                        assert!(left == right);
                        counts.add("even_length_head_removal_checks");
                    }
                }
            }
        }
    }
}

/// The first odd state at or below `floor`: `((state, clock), weight)`.
fn first_odd_passage(n: u64, floor: u64, counts: &mut Ordered<u64>) -> ((u64, u64), Fr) {
    let fuel = 1024u64;
    let (mut state, mut clock, mut weight) = (n, 0u64, Fr::int(1));
    while state > floor || state % 2 == 0 {
        assert!(clock < fuel, "{n} {floor} {state}");
        if state & 1 == 1 {
            let top = 3u128.checked_mul(u128::from(state)).expect("no overflow");
            weight = weight.mul(&Fr::ratio(top, top + 1));
            state = u64::try_from(top + 1).expect("no overflow");
        } else {
            state /= 2;
        }
        clock += 1;
        counts.add("ordinary_passage_steps");
    }
    counts.add("independent_first_odd_passages");
    ((state, clock), weight)
}

fn prefix(n: u64, horizon: u64, counts: &mut Ordered<u64>) -> (Vec<Fr>, Vec<Fr>, Vec<bool>) {
    let (mut state, mut w, mut a) = (n, Fr::int(1), Fr::int(0));
    let (mut deficits, mut cells, mut hits) = (Vec::new(), Vec::new(), Vec::new());
    for t in 0..=horizon {
        let hit = state == 1;
        let z = if hit { Fr::int(0) } else { Fr::int(1).sub(&w) };
        deficits.push(a.clone());
        cells.push(z.clone());
        hits.push(hit);
        if t < horizon && !hit {
            a = a.add(&z);
            if state & 1 == 1 {
                let top = 3u128.checked_mul(u128::from(state)).expect("no overflow");
                w = w.mul(&Fr::ratio(top, top + 1));
                state = u64::try_from(top + 1).expect("no overflow");
            } else {
                state /= 2;
            }
            counts.add("bounded_prefix_weight_steps");
        }
    }
    counts.add("bounded_prefixes");
    (deficits, cells, hits)
}

/// Total variation distance between the normalised counts `a` and `b`.
fn tv<K: Ord + Clone>(a: &BTreeMap<K, u64>, na: u64, b: &BTreeMap<K, u64>, nb: u64) -> Fr {
    let keys: BTreeSet<&K> = a.keys().chain(b.keys()).collect();
    let mut total = Fr::int(0);
    for k in keys {
        let x = Fr::ratio(u128::from(a.get(k).copied().unwrap_or(0)), u128::from(na));
        let y = Fr::ratio(u128::from(b.get(k).copied().unwrap_or(0)), u128::from(nb));
        total = total.add(&x.sub(&y).abs());
    }
    total.mul(&Fr::ratio(1, 2))
}

#[derive(Serialize)]
struct TvRow {
    marked: Ratio,
    unmarked: Ratio,
}

#[derive(Serialize)]
struct PassageRow {
    odd_source_interval: [u64; 2],
    floor: u64,
    sources: u64,
    distinct_matched_pairs: u64,
    exact_finite_total_variation: Ordered<TvRow>,
    scope: &'static str,
}

fn passage_replay(counts: &mut Ordered<u64>) -> Vec<PassageRow> {
    let mut rows = Vec::new();
    for y in [256u64, 1024, 4096] {
        let floor = y / 4;
        let mut groups: BTreeMap<(u64, u64), Vec<u64>> = BTreeMap::new();
        let mut weights: HashMap<u64, Fr> = HashMap::new();
        let mut whole: BTreeMap<(u64, u64), u64> = BTreeMap::new();
        let mut classes: Vec<BTreeMap<(u64, u64), u64>> = vec![BTreeMap::new(), BTreeMap::new(), BTreeMap::new()];
        for n in (y | 1..2 * y).step_by(2) {
            let (mark, w) = first_odd_passage(n, floor, counts);
            groups.entry(mark).or_default().push(n);
            weights.insert(n, w);
            *whole.entry(mark).or_default() += 1;
            *classes[usize::try_from(n % 3).unwrap()].entry(mark).or_default() += 1;
        }
        let mut unmarked: BTreeMap<u64, u64> = BTreeMap::new();
        for (&(landing, _), &mass) in &whole {
            *unmarked.entry(landing).or_default() += mass;
        }
        let whole_total: u64 = whole.values().sum();
        let mut tv_rows = Ordered(Vec::new());
        for r in [1usize, 2] {
            let law = &classes[r];
            let mut reduced: BTreeMap<u64, u64> = BTreeMap::new();
            for (&(landing, _), &mass) in law {
                *reduced.entry(landing).or_default() += mass;
            }
            let marked_tv = tv(&whole, whole_total, law, law.values().sum());
            let unmarked_tv = tv(&unmarked, unmarked.values().sum(), &reduced, reduced.values().sum());
            assert!(Fr::int(0).le(&unmarked_tv) && unmarked_tv.le(&marked_tv) && marked_tv.le(&Fr::int(1)));
            tv_rows.0.push((r.to_string(), TvRow { marked: Ratio(marked_tv), unmarked: Ratio(unmarked_tv) }));
        }
        let mut paired = 0u64;
        for (&(landing, clock), sources) in &groups {
            let left = sources.iter().copied().find(|n| n % 3 == 2);
            let right = sources.iter().copied().find(|n| n % 3 != 2);
            let (Some(left), Some(right)) = (left, right) else { continue };
            assert!(left != right);
            let (wl, wr) = (&weights[&left], &weights[&right]);
            let epsilon = Fr::int(1).sub(if wl.le(wr) { wl } else { wr });
            let horizon = clock + 96;
            let (a, z, hit) = prefix(left, horizon, counts);
            let (b, zz, hh) = prefix(right, horizon, counts);
            let (child, _, _) = prefix(landing, 96, counts);
            for t in 0..=horizon {
                let reference = if t < clock { Fr::int(0) } else { child[usize::try_from(t - clock).unwrap()].clone() };
                let bound = epsilon.mul(&Fr::int(i128::from(t)));
                let tu = usize::try_from(t).unwrap();
                let (da, db) = (a[tu].sub(&reference), b[tu].sub(&reference));
                assert!(Fr::int(0).le(&da) && da.le(&bound));
                assert!(Fr::int(0).le(&db) && db.le(&bound));
                assert!(a[tu].sub(&b[tu]).abs().le(&bound));
                assert!(z[tu].sub(&zz[tu]).abs().le(&epsilon));
                assert!(hit[tu] == hh[tu]);
                counts.add("matched_clock_all_cutoff_checks");
                counts.add(if t >= clock { "after_landing_checks" } else { "before_landing_checks" });
                if t == clock {
                    counts.add("exact_landing_boundary_checks");
                }
            }
            counts.add("distinct_matched_clock_pairs");
            paired += 1;
        }
        rows.push(PassageRow {
            odd_source_interval: [y, 2 * y],
            floor,
            sources: whole_total,
            distinct_matched_pairs: paired,
            exact_finite_total_variation: tv_rows,
            scope: "Finite identities and exact finite laws only; these small scales are not an asymptotic rate test.",
        });
    }
    assert!(counts.0.iter().any(|(k, v)| k == "distinct_matched_clock_pairs" && *v > 0));
    rows
}

/// A temporary directory removed when dropped, like `tempfile.TemporaryDirectory`.
struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            alphabet[((state >> 33) % 37) as usize] as char
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-clocked-progression-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if i > 0 && text.as_bytes()[i - 1] != b'\n' {
            match text[i..].find('\n') {
                Some(k) => i += k + 1,
                None => break,
            }
            continue;
        }
        let step = text[i..].chars().next().unwrap().len_utf8();
        if text.as_bytes()[i] == b'\'' {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(r) = rest.strip_prefix(" depends on axioms:") {
                    let r2 = r.trim_start();
                    if let Some(inner) = r2.strip_prefix('[') {
                        if let Some(k) = inner.find(']') {
                            blocks.push((name.to_owned(), inner[..k].to_owned()));
                            i = text.len() - (inner.len() - k - 1);
                            continue;
                        }
                    }
                } else if rest.starts_with(" does not depend on any axioms") {
                    blocks.push((name.to_owned(), String::new()));
                    i = end + 1 + " does not depend on any axioms".len();
                    continue;
                }
            }
        }
        i += step;
    }
    blocks
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: f64,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()].to_vec();
        let start = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_blocks(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            assert!(names == wanted.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (_, axioms) in &roots {
                assert!(axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            }
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: (start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    (version, builds)
}

/// The current time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let (secs, micros) = (i64::try_from(t.as_secs()).unwrap(), t.subsec_micros());
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00",
        rem / 3600, rem / 60 % 60, rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    status: &'static str,
    counts: &'a Ordered<u64>,
    seeded_finite_laws: &'a Vec<SeedRow>,
    finite_passage_rows: &'a Vec<PassageRow>,
}

#[derive(Serialize)]
struct ExternalSource {
    url: &'static str,
    title: &'static str,
    author: &'static str,
    version_date: &'static str,
    rechecked_date: &'static str,
    sections: [&'static str; 3],
    scope: &'static str,
}

#[derive(Serialize)]
struct Verification {
    status: &'static str,
    verified_at_utc: String,
    collatz_status: &'static str,
    lean_version: String,
    builds: Vec<Build>,
    kernel_theorems_audited: usize,
    prior_hashes_validated: Ordered<usize>,
    finite_replay_counts: Ordered<u64>,
    kernel_scope: &'static str,
    written_scope: [&'static str; 4],
    analytic_provenance: &'static str,
    external_source: ExternalSource,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Ordered<u64>,
}

fn main() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let prior: Value = serde_json::from_str(&fs::read_to_string(root(PRIOR)).unwrap()).unwrap();
    let hashes = prior["sha256"].as_object().unwrap();
    for (path, expected) in hashes {
        assert!(*expected == digest(&root(path)).as_str(), "{path}");
    }
    let (version, builds) = build();
    let mut counts = Ordered::default();
    let seeds = seed_checks(&mut counts);
    pair_convolutions(&mut counts);
    let passages = passage_replay(&mut counts);
    let replay = Replay { status: "passed", counts: &counts, seeded_finite_laws: &seeds, finite_passage_rows: &passages };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.extend([
        SELF_PATH, "docs/CLOCKED-PROGRESSION-MIXING.md", "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md",
        "docs/CENSORED-PROGRESSION-TRANSPORT.md", "docs/WEIGHTED-DISSIPATION.md",
        "docs/FINITE-PATH-PACKING.md", PRIOR, "results/natural-density/verification.json",
    ].map(str::to_owned));
    let mut written: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    written.sort();
    files.extend(written);
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: Ordered(vec![(PRIOR.to_owned(), hashes.len())]),
        finite_replay_counts: counts.clone(),
        kernel_scope: "Finite inverse residue and seed arithmetic, matched-clock window and cell bounds, finite coupling-mean inequalities, and neutral bulk algebra. No analytic decay or mixing theorem is kernel formalized.",
        written_scope: [
            "Conditioning one endpoint valuation preserves the paired Fourier bound and joint fine-scale mixing.",
            "Same-scale uniform source classes 1 and 2 modulo three have joint first-passage landing/ordinary-clock laws within O_R((log y)^(-R)), for every fixed R.",
            "For every R, the progression deficit error is O_R(t/(log X)^R), uniformly over finite t; the analogous cell and survivor errors are O_R((log X)^(-R)).",
            "At t=8k, X=2^k, the absolute deficit discrepancy tends to zero faster than any fixed inverse power of k.",
        ],
        analytic_provenance: "Local WRITTEN extension of the joint-mixing and uniform-preimage portions of the natural-density note, using Tao's published Fourier-decay/collision and valuation inputs. The same-scale comparison does not use the renewal lemma or its irrationality input.",
        external_source: ExternalSource {
            url: "https://arxiv.org/html/1909.03562v7",
            title: "Almost all orbits of the Collatz map attain almost bounded values",
            author: "Terence Tao",
            version_date: "2026-07-16",
            rechecked_date: "2026-10-14",
            sections: ["5", "6", "7.1"],
            scope: "Published inputs and proof structure only; the new marked progression assertion is a local written deduction, not a theorem attributed to Tao.",
        },
        finite_scope_limit: "Exact arithmetic only. Truncated geometric laws retain and report their omitted mass. Finite convolutions and trajectory laws do not verify the asymptotic bound or provide effective constants. No fresh external Lean replay.",
        not_proved: [
            "Effective values of the progression-error constants or thresholds.",
            "Any O(t/X) error estimate.",
            "The all-source zero limit, b=0, escape or other-cycle exclusion, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts }));
}
