//! Exact audit of finite marked first-passage preimage counting: Lean builds of three files, exact
//! forward generation of the marked source law recovered independently from affine word
//! equations, residue regrouping and boundary-layer counts. Analytic Fourier decay and asymptotic
//! error rates are not certified. It reproduces the output of the Python script
//! `verify_marked_preimage_audit.py`.

use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-marked-preimage-audit.rs";
const OUT_DIR: &str = "results/marked-preimage-audit";
const SOURCES: [&str; 3] =
    ["CollatzContradiction.lean", "lean/ClockedMinimum.lean", "lean/MarkedPreimageAudit.lean"];
const THEOREMS: [&str; 11] = [
    "affine_iff_chain", "odd_power_unique", "chain_unique", "affine_inverse_unique", "halve_power",
    "chain_clock", "first_odd_splice", "marked_chain_splice", "interval_mismatch_localization",
    "backward_envelope_gate", "ungated_preimage_witness",
];
const PRIORS: [&str; 2] =
    ["results/cutoff-descent/verification.json", "results/clocked-progression-mixing/verification.json"];
const CLASSES: [&str; 4] = ["all", "0", "1", "2"];
const MAX_LENGTH: usize = 4;

fn m(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("no overflow")
}

fn a(x: i128, y: i128) -> i128 {
    x.checked_add(y).expect("no overflow")
}

fn pow2(s: i128) -> i128 {
    assert!((0..100).contains(&s));
    1_i128 << s
}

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
    /// `counter[key] += n`, a key keeping its place of first use.
    fn add(&mut self, key: &str, n: u64) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some((_, v)) => *v += n,
            None => self.0.push((key.to_owned(), n)),
        }
    }

    fn get(&self, key: &str) -> u64 {
        self.0.iter().find(|(k, _)| k == key).map_or(0, |(_, v)| *v)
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

fn gcd(x: i128, y: i128) -> i128 {
    let (mut x, mut y) = (x.abs(), y.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

/// An exact rational, reduced with a positive denominator, like `Fraction`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Fr {
    n: i128,
    d: i128,
}

impl Fr {
    fn new(n: i128, d: i128) -> Fr {
        assert!(d != 0, "division by zero");
        let g = gcd(n, d);
        let sign = if d < 0 { -1 } else { 1 };
        Fr { n: sign * (n / g), d: sign * (d / g) }
    }

    fn int(n: i128) -> Fr {
        Fr { n, d: 1 }
    }

    fn add(self, o: Fr) -> Fr {
        Fr::new(a(m(self.n, o.d), m(o.n, self.d)), m(self.d, o.d))
    }

    fn sub(self, o: Fr) -> Fr {
        self.add(Fr { n: -o.n, d: o.d })
    }

    fn mul(self, o: Fr) -> Fr {
        Fr::new(m(self.n, o.n), m(self.d, o.d))
    }

    fn div(self, o: Fr) -> Fr {
        Fr::new(m(self.n, o.d), m(self.d, o.n))
    }

    fn ceil(self) -> i128 {
        self.n.div_euclid(self.d) + i128::from(self.n.rem_euclid(self.d) != 0)
    }

    fn ratio(self) -> [i128; 2] {
        [self.n, self.d]
    }
}

impl PartialOrd for Fr {
    fn partial_cmp(&self, o: &Fr) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Fr {
    fn cmp(&self, o: &Fr) -> Ordering {
        m(self.n, o.d).cmp(&m(o.n, self.d))
    }
}

fn syracuse(n: i128) -> (i128, i128) {
    assert!(n > 0 && n & 1 == 1);
    let q = a(m(3, n), 1);
    let t = q.trailing_zeros();
    (q >> t, i128::from(t))
}

fn trace(mut n: i128, length: usize) -> (Vec<i128>, Vec<i128>, Vec<i128>) {
    let (mut states, mut word, mut clocks) = (vec![n], vec![], vec![0]);
    for _ in 0..length {
        let (next, t) = syracuse(n);
        n = next;
        states.push(n);
        word.push(t);
        clocks.push(a(a(clocks[clocks.len() - 1], t), 1));
    }
    (states, word, clocks)
}

fn ordinary(n: i128) -> i128 {
    if n & 1 == 1 { a(m(3, n), 1) } else { n / 2 }
}

/// Forward composition, independent of the Lean cons recurrence.
fn affine(word: &[i128]) -> (i128, i128, i128) {
    let (mut s, mut b, mut p) = (0, 0, 1);
    for &t in word {
        b = a(m(3, b), pow2(s));
        s = a(s, t);
        p = m(p, 3);
    }
    (p, s, b)
}

/// All positive words with |S_j-2j|<=tolerance, with no extra cutoff.
fn good_words(length: usize, tolerance: i128) -> Vec<Vec<i128>> {
    fn extend(word: &mut Vec<i128>, total: i128, length: usize, tol: i128, out: &mut Vec<Vec<i128>>) {
        if word.len() == length {
            out.push(word.clone());
            return;
        }
        let j = i128::try_from(word.len()).unwrap() + 1;
        for t in (2 * j - tol - total).max(1)..2 * j + tol - total + 1 {
            word.push(t);
            extend(word, total + t, length, tol, out);
            word.pop();
        }
    }
    let mut out = Vec::new();
    extend(&mut Vec::new(), 0, length, tolerance, &mut out);
    out
}

fn is_good(word: &[i128], tolerance: i128) -> bool {
    let mut total = 0;
    for (j, &t) in word.iter().enumerate() {
        total += t;
        if (total - 2 * (i128::try_from(j).unwrap() + 1)).abs() > tolerance {
            return false;
        }
    }
    true
}

type Mark = (i128, i128);
type Law = BTreeMap<Mark, i128>;

fn l1(left: &Law, right: &Law) -> i128 {
    let keys: BTreeSet<&Mark> = left.keys().chain(right.keys()).collect();
    keys.into_iter().map(|k| (left.get(k).unwrap_or(&0) - right.get(k).unwrap_or(&0)).abs()).sum()
}

/// `pow(2, -s, modulus)` for an odd modulus.
fn inv_pow2(s: i128, modulus: i128) -> i128 {
    let inv2 = (modulus + 1) / 2;
    (0..s).fold(1 % modulus, |acc, _| m(acc, inv2) % modulus)
}

fn pw(base: i128, e: usize) -> i128 {
    (0..e).fold(1, |acc, _| m(acc, base))
}

#[derive(Serialize)]
struct Row {
    source_class: &'static str,
    normalizing_sources: i128,
    selected_sources: i128,
    unshifted_pair_count: i128,
    #[serde(rename = "complete_marked_L1_error")]
    complete_marked_l1_error: [i128; 2],
    changed_pairs: usize,
    single_length_boundary_sources: usize,
    source_layer_bound: [i128; 2],
}

#[derive(Serialize)]
struct Population {
    floor: i128,
    prefix_tolerance: i128,
    tail_syracuse_length: usize,
    prefix_lengths: [usize; 2],
    source_interval: [[i128; 2]; 2],
    intermediate_interval: [i128; 2],
    eligible_tail_endpoints: usize,
    complete_good_word_counts: Ordered<usize>,
    relative_offset_bound: [i128; 2],
    coarse_relative_offset_bound: [i128; 2],
    classes: Vec<Row>,
}

fn population(h: i128, tol: i128, tail_length: usize, counts: &mut Ordered<u64>, floor: Option<Fr>) -> Population {
    let tail_i = i128::try_from(tail_length).unwrap();
    let low = m(m(2, pw(4, usize::try_from(tol).unwrap())), h);
    let high = 2 * low;
    let y = floor.unwrap_or(Fr::int(2 * low));
    let (four_tol, max_i) = (pw(4, usize::try_from(tol).unwrap()), i128::try_from(MAX_LENGTH).unwrap());
    assert!(low > a(m(four_tol, h), pw(3, MAX_LENGTH)));
    let mut source_counts = [0_i128; 4];
    let mut forward: Vec<Law> = vec![Law::new(); 4];
    let start = y.ceil();
    let start = start + i128::from(start % 2 == 0);
    let end = Fr::int(2).mul(y).ceil();
    let mut source = start;
    while source < end {
        source_counts[0] += 1;
        let cls = 1 + usize::try_from(source % 3).unwrap();
        source_counts[cls] += 1;
        let (states, word, clocks) = trace(source, MAX_LENGTH + tail_length);
        counts.add("forward_source_prefixes", 1);
        counts.add("forward_syracuse_steps", u64::try_from(MAX_LENGTH + tail_length).unwrap());
        let hit = states.iter().position(|&v| v <= h);
        source += 2;
        let Some(first) = hit else { continue };
        let k = i128::try_from(first).unwrap() - tail_i;
        if !(1 <= k && k <= max_i) {
            continue;
        }
        let ku = usize::try_from(k).unwrap();
        if !(is_good(&word[..ku], tol) && low <= states[ku] && states[ku] < high) {
            continue;
        }
        let mark = (states[first], clocks[first]);
        for r in [0, cls] {
            *forward[r].entry(mark).or_insert(0) += 1;
        }
        counts.add("selected_forward_sources", 1);
    }

    let mut endpoints: BTreeMap<i128, (i128, i128, i128)> = BTreeMap::new();
    let mut mm = low + 1;
    while mm < high {
        let (states, word, clocks) = trace(mm, tail_length);
        counts.add("tail_source_prefixes", 1);
        let last = states[states.len() - 1];
        if states[..states.len() - 1].iter().all(|&v| v > h) && last <= h {
            endpoints.insert(mm, (last, word.iter().sum(), clocks[clocks.len() - 1]));
        }
        mm += 2;
    }
    assert!(!endpoints.is_empty());
    let mut old: Vec<Law> = vec![Law::new(); 4];
    let mut unshifted: Vec<Law> = vec![Law::new(); 4];
    let mut changes: Vec<Vec<BTreeSet<i128>>> = vec![vec![BTreeSet::new(); 4]; MAX_LENGTH + 1];
    let mut laws: BTreeMap<(usize, i128, usize), BTreeMap<i128, i128>> = BTreeMap::new();
    let mut seen: HashSet<(usize, i128)> = HashSet::new();
    let mut word_sizes = Ordered::default();
    let word_lists: Vec<Vec<Vec<i128>>> = (1..=MAX_LENGTH).map(|k| good_words(k, tol)).collect();
    let offsets = word_lists.iter().flatten().map(|w| {
        let (_, s, b) = affine(w);
        Fr::new(b, pow2(s))
    });
    let eta = offsets.max().unwrap().div(Fr::int(low));
    let coarse_eta = Fr::new(pw(3, MAX_LENGTH), low);
    assert!(Fr::int(0) < eta && eta <= coarse_eta && coarse_eta < Fr::int(1));
    let two_y = Fr::int(2).mul(y);
    let one_minus_eta = Fr::int(1).sub(eta);
    for k in 1..=MAX_LENGTH {
        let words = &word_lists[k - 1];
        word_sizes.0.push((k.to_string(), words.len()));
        for word in words {
            assert!(is_good(word, tol));
            let (p, s, b) = affine(word);
            assert!(Fr::new(b, pow2(s)) < Fr::int(p));
            let (inv_low, inv_high) = (inv_pow2(s, p), inv_pow2(s, 3 * p));
            let mut residues = vec![m(b, inv_low) % p];
            residues.extend((0..3).map(|r| m(a(b, m(p, r)), inv_high) % (3 * p)));
            for (r, &residue) in residues.iter().enumerate() {
                *laws.entry((k, s, r)).or_default().entry(residue).or_insert(0) += 1;
            }
            for (&mm, &(landing, tail_sum, tail_clock)) in &endpoints {
                let number = m(pow2(s), mm) - b;
                assert!(number > 0);
                let integral = number % p == 0;
                assert!(integral == (mm % p == residues[0]));
                counts.add("inverse_integrality_tests", 1);
                for r in 0..3_i128 {
                    assert!((number % (3 * p) == p * r) == (mm % (3 * p) == residues[usize::try_from(r).unwrap() + 1]));
                    counts.add("inverse_source_residue_tests", 1);
                }
                if !integral {
                    continue;
                }
                let source = number / p;
                assert!(source % 2 == 1);
                assert!(seen.insert((k, source)));
                let (states, actual_word, clocks) = trace(source, k);
                assert!(actual_word == *word && states[states.len() - 1] == mm);
                assert!(clocks[clocks.len() - 1] == a(i128::try_from(k).unwrap(), s));
                assert!(states.iter().all(|&v| v > h));
                assert!(mm > a(m(four_tol, h), p));
                for (j, &state) in states.iter().enumerate() {
                    let (sp, ss, sb) = affine(&word[j..]);
                    assert!(sp <= m(four_tol, pow2(ss)));
                    assert!(sb < m(p, pow2(ss)));
                    assert!(a(m(sp, state), sb) == m(mm, pow2(ss)));
                    assert!(mm <= a(m(four_tol, state), p));
                    counts.add("exact_suffix_envelope_checks", 1);
                }
                // Independently walk the ordinary map to check the full mark.
                let ku = i128::try_from(k).unwrap();
                let mark = (landing, a(a(ku, s), tail_clock));
                let (mut value, mut first_clock, mut first_landing) = (source, None, None);
                for t in 0..=mark.1 {
                    if first_clock.is_none() && value % 2 == 1 && value <= h {
                        first_clock = Some(t);
                        first_landing = Some(value);
                    }
                    if t < mark.1 {
                        value = ordinary(value);
                        counts.add("ordinary_mark_replay_steps", 1);
                    }
                }
                assert!(first_landing == Some(mark.0) && first_clock == Some(mark.1));
                assert!(mark.1 == a(a(ku, tail_i), a(s, tail_sum)));
                counts.add("inverse_word_and_mark_checks", 1);

                let src = Fr::int(source);
                let actual_in = y <= src && src < two_y;
                let lhs = m(pow2(s), mm);
                let shifted_in = y.mul(Fr::int(p)) <= Fr::int(lhs) && Fr::int(lhs) < two_y.mul(Fr::int(p));
                let u = Fr::new(lhs, p);
                assert!(one_minus_eta.mul(u) <= src && src <= u);
                for r in [0, 1 + usize::try_from(source % 3).unwrap()] {
                    if actual_in {
                        *old[r].entry(mark).or_insert(0) += 1;
                    }
                    if shifted_in {
                        *unshifted[r].entry(mark).or_insert(0) += 1;
                    }
                    if actual_in != shifted_in {
                        assert!((one_minus_eta.mul(y) <= src && src < y)
                            || (Fr::int(2).mul(one_minus_eta).mul(y) <= src && src < two_y));
                        changes[k][r].insert(source);
                    }
                }
                if actual_in != shifted_in {
                    counts.add("actual_interval_membership_changes", 1);
                }
            }
        }
    }

    assert!(old == forward);
    counts.add("complete_forward_inverse_marked_law_agreements", 4);
    let mut grouped: Vec<BTreeMap<Mark, Fr>> = vec![BTreeMap::new(); 4];
    for (&(k, s, r), histogram) in &laws {
        let q = m(pw(3, k), if r == 0 { 1 } else { 3 });
        let coefficient = Fr::new(pow2(s), source_counts[r]);
        for (&mm, &(landing, tail_sum, _)) in &endpoints {
            let lo = y.mul(Fr::int(pw(3, k)));
            let v = Fr::int(m(pow2(s), mm));
            if !(lo <= v && v < Fr::int(2).mul(y).mul(Fr::int(pw(3, k)))) {
                continue;
            }
            let mark = (landing, a(a(i128::try_from(k + tail_length).unwrap(), s), tail_sum));
            let mass = Fr::new(*histogram.get(&(mm % q)).unwrap_or(&0), pow2(s));
            let slot = grouped[r].entry(mark).or_insert(Fr::int(0));
            *slot = slot.add(coefficient.mul(mass));
            counts.add("fixed_sum_residue_reassembly_terms", 1);
        }
    }
    let mut rows = Vec::new();
    for (r, &name) in CLASSES.iter().enumerate() {
        let target: BTreeMap<Mark, Fr> =
            unshifted[r].iter().map(|(&mark, &w)| (mark, Fr::new(w, source_counts[r]))).collect();
        let positive: BTreeMap<Mark, Fr> = grouped[r].iter().filter(|(_, v)| **v > Fr::int(0)).map(|(&k, &v)| (k, v)).collect();
        assert!(positive == target);
        counts.add("complete_grouped_marked_law_agreements", 1);
        let lattice = if r == 0 { 2 } else { 6 };
        let mut boundary = BTreeSet::new();
        let mut n = 1;
        while n < end {
            let nf = Fr::int(n);
            if (r == 0 || n % 3 == i128::try_from(r - 1).unwrap())
                && ((one_minus_eta.mul(y) <= nf && nf < y)
                    || (Fr::int(2).mul(one_minus_eta).mul(y) <= nf && nf < two_y))
            {
                boundary.insert(n);
            }
            n += 2;
        }
        let blen = i128::try_from(boundary.len()).unwrap();
        assert!(Fr::int(blen) <= Fr::int(3).mul(eta).mul(y).div(Fr::int(lattice)).add(Fr::int(2)));
        let mut changed = 0;
        for set in changes.iter().skip(1) {
            assert!(set[r].is_subset(&boundary));
            changed += set[r].len();
            counts.add("boundary_source_injection_checks", 1);
        }
        let discrepancy = l1(&old[r], &unshifted[r]);
        let changed_i = i128::try_from(changed).unwrap();
        assert!(discrepancy <= changed_i && changed_i <= max_i * blen);
        rows.push(Row {
            source_class: name,
            normalizing_sources: source_counts[r],
            selected_sources: old[r].values().sum(),
            unshifted_pair_count: unshifted[r].values().sum(),
            complete_marked_l1_error: Fr::new(discrepancy, source_counts[r]).ratio(),
            changed_pairs: changed,
            single_length_boundary_sources: boundary.len(),
            source_layer_bound: Fr::new(m(max_i, blen), source_counts[r]).ratio(),
        });
    }
    Population {
        floor: h,
        prefix_tolerance: tol,
        tail_syracuse_length: tail_length,
        prefix_lengths: [1, MAX_LENGTH],
        source_interval: [y.ratio(), two_y.ratio()],
        intermediate_interval: [low, high],
        eligible_tail_endpoints: endpoints.len(),
        complete_good_word_counts: word_sizes,
        relative_offset_bound: eta.ratio(),
        coarse_relative_offset_bound: coarse_eta.ratio(),
        classes: rows,
    }
}

#[derive(Serialize)]
struct Witness {
    floor: i128,
    odd_states: Vec<i128>,
    valuation_word: Vec<i128>,
    ordinary_clocks: Vec<i128>,
    actual_first_clock: i128,
    ungated_splice_clock: i128,
    scope: &'static str,
}

fn witness() -> Witness {
    let (states, word, clocks) = trace(19, 4);
    assert!(states == [19, 29, 11, 17, 13]);
    assert!(word[..3] == [1, 3, 1] && is_good(&word[..3], 1));
    assert!(clocks[2] == 6 && clocks[3] == 8 && clocks[4] == 11);
    let (p, s, b) = affine(&word[..3]);
    assert!(pow2(s) * 17 == p * 19 + b);
    Witness {
        floor: 16,
        odd_states: states,
        valuation_word: word,
        ordinary_clocks: clocks,
        actual_first_clock: 6,
        ungated_splice_clock: 11,
        scope: "Refutes omitting the prefix first-passage condition, not the existing height-buffered argument.",
    }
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
    let path = env::temp_dir().join(format!("collatz-marked-preimage-{suffix}"));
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
        let command: Vec<String> =
            ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()].to_vec();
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

#[derive(Serialize)]
struct Replay<'a> {
    status: &'static str,
    counts: &'a Ordered<u64>,
    ungated_witness: Witness,
    finite_populations: &'a Vec<Population>,
}

#[derive(Serialize)]
struct ExternalSource {
    url: &'static str,
    checked_date: &'static str,
    sections: [&'static str; 4],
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
    written_audit_scope: [&'static str; 4],
    external_source_review: ExternalSource,
    audit_conclusion: &'static str,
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
    let mut prior_counts = Ordered::default();
    for path in PRIORS {
        let prior: Value = serde_json::from_str(&fs::read_to_string(root(path)).unwrap()).unwrap();
        assert!(prior["status"] == "passed");
        let hashes = prior["sha256"].as_object().unwrap();
        for (filename, expected) in hashes {
            assert!(*expected == digest(&root(filename)).as_str(), "{filename}");
        }
        prior_counts.0.push((path.to_owned(), hashes.len()));
    }
    let (version, builds) = build();
    let mut counts = Ordered::default();
    let mut rows = Vec::new();
    for h in [32, 64, 128] {
        for tolerance in [1, 2] {
            for tail_length in [1, 2] {
                rows.push(population(h, tolerance, tail_length, &mut counts, None));
                println!("Exact marked population passed: {h} {tolerance} {tail_length}");
            }
        }
    }
    // The inverse pair w=(3), M=341 has source 909 and unshifted source
    // 909+1/3. This band deliberately straddles its lower endpoint.
    rows.push(population(32, 1, 1, &mut counts, Some(Fr::new(5455, 6))));
    println!("Exact fractional-endpoint boundary population passed.");
    assert!(counts.get("actual_interval_membership_changes") > 0);
    let replay = Replay { status: "passed", counts: &counts, ungated_witness: witness(), finite_populations: &rows };
    fs::write(out.join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.push(SELF_PATH.to_owned());
    files.extend(
        ["docs/MARKED-PREIMAGE-AUDIT.md", "docs/CLOCKED-PROGRESSION-MIXING.md", "docs/MINIMUM-LOG-MOMENTS.md",
         "docs/NATURAL-DENSITY-ALMOST-BOUNDED.md"]
            .iter()
            .chain(PRIORS.iter())
            .map(|s| (*s).to_owned()),
    );
    let mut listed: Vec<String> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| format!("{OUT_DIR}/{}", e.file_name().to_str().unwrap()))
        .collect();
    listed.sort();
    files.extend(listed);
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: prior_counts,
        finite_replay_counts: counts.clone(),
        kernel_scope: "Positive-word affine equations iff actual odd-integer chains; unique inversion; exact ordinary clocks and first-odd-passage splice; interval boundary localization and rational envelope gate; a closed counterexample to deleting the prefix passage condition.",
        written_audit_scope: [
            "The ordinary-clock mark is a bounded function of length, total valuation and intermediate endpoint in the preimage formula.",
            "The existing asymptotic intermediate-height window ensures no earlier crossing; a finite explicit envelope explains why.",
            "Uniform-source interval replacement counts boundary sources injectively at each word length, avoiding a factor equal to the number of words.",
            "Fixed-total residue grouping and source-class normalization preserve arbitrary bounded marked tests."],
        external_source_review: ExternalSource {
            url: "https://arxiv.org/html/1909.03562v7",
            checked_date: "2026-10-14",
            sections: ["2", "5", "6", "7"],
            scope: "Published inversion and event-equivalence arguments, collision factorization and paired product structure. The uniform-source marked extension remains a local written deduction.",
        },
        audit_conclusion: "No contradiction found in the retained-clock bridge. The prefix passage condition is necessary and is supplied by the existing height window. This is not a complete formalization or independent peer review of analytic mixing.",
        finite_scope_limit: "Exact finite marked distributions on selected good sources and inverse pairs. Every word satisfying the finite prefix condition is enumerated, without unreported truncation. Small integer parameters do not test the unspecified asymptotic regime. No floating-point proof decisions.",
        not_proved: [
            "Uniform tilted Fourier decay or joint/fixed-endpoint mixing in Lean.",
            "Effective large-scale good-event or mixing constants.",
            "The all-source zero limit, exclusion of divergent or additional periodic orbits, or full Collatz."],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(out.join("verification.json"), pretty(&record) + "\n").unwrap();
    println!("{}", pretty(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts }));
}
