//! Dyadic refinement defects inside the actual known Collatz basin: fresh Lean builds of the
//! kernel-checked finite arithmetic (axiom audit of the listed theorems), revalidation of the
//! completed external predecessor-density replay and of prior records, and an exact finite census
//! (first arrivals through 2^19, safe descendants of one, grade weights, odd-count bounds,
//! inverse parity words, general convergent roots). It reproduces the output of the Python
//! script `verify_dyadic_coalescence_defects.py`.

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::PyFloat;
use collatz_search::python_fraction::Fraction;
use num_bigint::{BigInt, BigUint};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/dyadic-coalescence-defects";
const SELF_PATH: &str = "src/bin/verify-dyadic-coalescence-defects.rs";
const SOURCE: &str = "lean/DyadicCoalescenceDefects.lean";
const SOURCES: [&str; 7] = [
    "CollatzPacking.lean", "CollatzContradiction.lean",
    "lean/FirstPassagePacking.lean", "lean/FinitePathPacking.lean",
    "lean/EqualWeightFibres.lean", "lean/CoalescenceGrades.lean", SOURCE,
];
const THEOREMS: [&str; 18] = [
    "grade_unique", "grade_one", "grade_double", "grade_transfer",
    "safe_child_grade", "safe_chain_grade", "avoid_one_tail",
    "strict_odd_step", "strict_prefix_envelope", "first_arrival_contraction",
    "arrival_length_bound", "parity_word_length", "parity_word_sum",
    "parity_word_binary", "same_parity_step_injective",
    "parity_word_endpoint_injective", "two_five_le_six",
    "leading_grade_odd_bound",
];

fn root(path: &str) -> PathBuf {
    Path::new(ROOT).join(path)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

/// A big integer written to JSON as a plain number.
struct J(BigInt);

impl Serialize for J {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&self.0.to_string()).unwrap().serialize(serializer)
    }
}

fn ratio(q: &Fraction) -> [J; 2] {
    [J(q.numerator().clone()), J(q.denominator().clone())]
}

fn shortcut(n: u64) -> u64 {
    if n & 1 == 1 { n.checked_mul(3).and_then(|t| t.checked_add(1)).expect("no overflow") / 2 } else { n / 2 }
}

fn p2(e: u64) -> BigUint {
    BigUint::from(1u8) << usize::try_from(e).expect("small shift")
}

fn i(x: u64) -> i64 {
    i64::try_from(x).expect("fits in i64")
}

fn direct(n: u64) -> (u64, u64, Vec<u64>) {
    let (mut x, mut odds, mut path, mut seen) = (n, 0u64, Vec::new(), HashSet::new());
    while x != 1 {
        assert!(!seen.contains(&x), "unexpected nonstandard cycle {n} {x}");
        seen.insert(x);
        path.push(x);
        odds += x & 1;
        x = shortcut(x);
        assert!(path.len() < 100000, "unresolved source, not a divergence certificate");
    }
    (u64::try_from(path.len()).unwrap(), odds, path)
}

/// First-arrival data (time, odd count) for every start; values above the maximum live in a map.
struct Memo {
    low: Vec<(u64, u64)>,
    high: HashMap<u64, (u64, u64)>,
}

const UNSET: (u64, u64) = (u64::MAX, u64::MAX);

impl Memo {
    fn find(&self, x: u64) -> Option<(u64, u64)> {
        match usize::try_from(x).ok().filter(|&k| k < self.low.len()) {
            Some(k) => Some(self.low[k]).filter(|&v| v != UNSET),
            None => self.high.get(&x).copied(),
        }
    }
    fn put(&mut self, x: u64, v: (u64, u64)) {
        match usize::try_from(x).ok().filter(|&k| k < self.low.len()) {
            Some(k) => self.low[k] = v,
            None => {
                self.high.insert(x, v);
            }
        }
    }
    fn at(&self, n: u64) -> (u64, u64) {
        self.find(n).expect("in memo")
    }
    fn grade(&self, n: u64) -> i64 {
        let (t, a) = self.at(n);
        i(t) - 2 * i(a)
    }
}

#[derive(Serialize)]
struct Row {
    dyadic_exponent: u64,
    source_interval: [u64; 2],
    uninterrupted_balanced_descendants_of_one: u64,
    safe_fraction: [J; 2],
    polynomial_count_upper_bound: u64,
    first_arrival_odd_histogram: BTreeMap<u64, u64>,
    mean_grade_weight_lower: [J; 2],
    mean_grade_weight_upper: [J; 2],
    mean_refinement_defects: [J; 2],
    #[serde(skip_serializing_if = "Option::is_none")]
    actual_eventual_unbalanced_even_pairs: Option<u64>,
    #[serde(rename = "B_k", skip_serializing_if = "Option::is_none")]
    b_k: Option<[J; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    actual_unsafe_refinement_measure: Option<[J; 2]>,
}

#[derive(Serialize)]
struct RootRow {
    root: u64,
    depth: u64,
    safe_leaves: usize,
    uniform_odd_cap: u64,
}

#[derive(Serialize)]
struct Finite {
    maximum_source: u64,
    counts: Counter,
    dyadic_rows: Vec<Row>,
    general_convergent_roots: Vec<RootRow>,
    scope: &'static str,
}

fn finite_checks() -> Finite {
    let mut counts = Counter::new();
    let maximum: u64 = 1 << 19;
    let size = usize::try_from(maximum).unwrap() + 1;
    let mut memo = Memo { low: vec![UNSET; size], high: HashMap::new() };
    memo.put(1, (0, 0));
    for n in 2..=maximum {
        let (mut x, mut trail, mut seen) = (n, Vec::new(), HashSet::new());
        while memo.find(x).is_none() {
            assert!(!seen.contains(&x), "unexpected cycle {n} {x}");
            seen.insert(x);
            trail.push(x);
            x = shortcut(x);
            assert!(trail.len() < 100000, "unresolved source, not a divergence certificate");
        }
        let (mut t, mut a) = memo.at(x);
        for &x in trail.iter().rev() {
            t += 1;
            a += x & 1;
            memo.put(x, (t, a));
        }
    }

    let mut safe = vec![false; size];
    let mut defects = vec![0u8; size];
    safe[1] = true;
    let max_a = (1..=maximum).map(|n| memo.at(n).1).max().unwrap();
    let powers = |base: u32| -> Vec<BigUint> {
        (0..=max_a).map(|a| BigUint::from(base).pow(u32::try_from(a).unwrap())).collect()
    };
    let (p3, p4, p10) = (powers(3), powers(4), powers(10));
    for n in 1..=maximum {
        let (t, a) = memo.at(n);
        let g = i(t) - 2 * i(a);
        let au = usize::try_from(a).unwrap();
        assert!(p2(t) <= &p4[au] * n);
        assert!(&p3[au] * p2(t) <= &p10[au] * n);
        counts.add("complete_first_arrival_integer_bounds", 1);
        let k = i64::from(u64::BITS - n.leading_zeros()) - 1;
        if g == k {
            assert!(a <= 3);
            counts.add("leading_grade_odd_caps", 1);
        }
        if n > 1 {
            let (tp, ap) = memo.at(n / 2);
            let good = g == i(tp) - 2 * i(ap) + 1;
            let nu = usize::try_from(n).unwrap();
            if n % 2 == 0 {
                assert!(good);
                counts.add("doubling_grade_identities", 1);
            }
            safe[nu] = safe[nu / 2] && good;
            defects[nu] = defects[nu / 2].checked_add(u8::from(!good)).expect("array('B') overflow");
            if safe[nu] {
                assert!(g == k && a <= 3);
                counts.add("safe_root_one_descendants", 1);
            }
        }
    }
    for n in 1..4097u64 {
        let (t, a, path) = direct(n);
        assert!((t, a) == memo.at(n));
        let (mut odd, mut x) = (0u64, n);
        for (j, &y) in path.iter().enumerate() {
            assert!(x == y && y != 1);
            let lhs = BigUint::from(3u8).pow(u32::try_from(odd).unwrap()) * p2(u64::try_from(j).unwrap()) * x;
            assert!(lhs <= BigUint::from(10u8).pow(u32::try_from(odd).unwrap()) * n);
            if y & 1 == 1 {
                assert!(y >= 3 && 3 * shortcut(y) <= 5 * y);
            }
            odd += y & 1;
            x = shortcut(x);
            counts.add("direct_strict_prefix_envelopes", 1);
        }
        assert!(x == 1 && odd == a);
        counts.add("independent_first_arrival_paths", 1);
    }

    let mut inverse_words: HashMap<(u64, u64), u64> = HashMap::new();
    for t in 0..13u64 {
        for mask in 0..(1u64 << t) {
            if mask.count_ones() > 3 {
                continue;
            }
            let (mut x, mut valid) = (1u64, true);
            for j in (0..t).rev() {
                if (mask >> j) & 1 == 1 {
                    if (2 * x - 1) % 3 != 0 {
                        valid = false;
                        break;
                    }
                    x = (2 * x - 1) / 3;
                    if x == 0 || x % 2 != 1 {
                        valid = false;
                        break;
                    }
                } else {
                    x = x.checked_mul(2).expect("no overflow");
                }
            }
            if !valid {
                continue;
            }
            let (mut y, mut word) = (x, 0u64);
            for j in 0..t {
                word |= (y & 1) << j;
                y = shortcut(y);
            }
            assert!(y == 1 && word == mask);
            let key = (t, mask);
            assert!(inverse_words.get(&key).is_none_or(|&v| v == x));
            inverse_words.insert(key, x);
            counts.add("independent_inverse_word_certificates", 1);
        }
    }

    for l in 4..20u64 {
        for kk in 0..6u64 {
            let low: Vec<u64> = (1..=(1u64 << l)).filter(|&n| memo.at(n).1 <= kk).collect();
            for &n in &low {
                assert!(memo.at(n).0 <= l + 2 * kk);
            }
            let bound = (l + 2 * kk + 1).checked_pow(u32::try_from(kk + 1).unwrap()).expect("no overflow");
            assert!(u64::try_from(low.len()).unwrap() <= bound);
            counts.add("finite_low_odd_count_bounds", 1);
        }
    }

    let mut rows = Vec::new();
    let scale = BigUint::from(1u8) << 48usize;
    let five_sixths = Fraction::new(5, 6);
    for k in 4..19u64 {
        let (lo, hi) = (1u64 << k, 1u64 << (k + 1));
        let range = usize::try_from(lo).unwrap()..usize::try_from(hi).unwrap();
        let n_safe = u64::try_from(safe[range.clone()].iter().filter(|&&s| s).count()).unwrap();
        assert!(n_safe <= (k + 8).pow(4));
        let (mut floor_sum, mut remainders) = (BigUint::from(0u8), 0u64);
        let mut odd_histogram: BTreeMap<u64, u64> = BTreeMap::new();
        for n in lo..hi {
            let (t, a) = memo.at(n);
            let g = i(t) - 2 * i(a);
            let (numerator, denominator) = if g >= 0 {
                (p2(u64::try_from(g).unwrap()), BigUint::from(n))
            } else {
                (BigUint::from(1u8), BigUint::from(n) << usize::try_from(-g).unwrap())
            };
            let product = &scale * &numerator;
            let (q, r) = (&product / &denominator, &product % &denominator);
            floor_sum += &q;
            let has_remainder = r != BigUint::from(0u8);
            remainders += u64::from(has_remainder);
            *odd_histogram.entry(a).or_insert(0) += 1;
            if n < lo + 64 || (n - lo) % 7919 == 0 {
                let v = Fraction::new(BigInt::from(numerator), BigInt::from(denominator));
                assert!(v.is_positive() && v <= Fraction::from_int(1) && v <= five_sixths.pow(i64::try_from(a).unwrap()));
                let (qi, si) = (BigInt::from(q), BigInt::from(scale.clone()));
                assert!(Fraction::new(qi.clone(), si.clone()) <= v);
                assert!(v <= Fraction::new(qi + i64::from(has_remainder), si));
                counts.add("independent_fraction_grade_weights", 1);
            }
        }
        let defect_sum: u64 = defects[range].iter().map(|&d| u64::from(d)).sum();
        let lo_scale = BigInt::from(lo) * BigInt::from(scale.clone());
        let fs = BigInt::from(floor_sum);
        let mut row = Row {
            dyadic_exponent: k,
            source_interval: [lo, hi],
            uninterrupted_balanced_descendants_of_one: n_safe,
            safe_fraction: ratio(&Fraction::new(n_safe, lo)),
            polynomial_count_upper_bound: (k + 8).pow(4),
            first_arrival_odd_histogram: odd_histogram,
            mean_grade_weight_lower: ratio(&Fraction::new(fs.clone(), lo_scale.clone())),
            mean_grade_weight_upper: ratio(&Fraction::new(fs + remainders, lo_scale)),
            mean_refinement_defects: ratio(&Fraction::new(defect_sum, lo)),
            actual_eventual_unbalanced_even_pairs: None,
            b_k: None,
            actual_unsafe_refinement_measure: None,
        };
        if k <= 17 {
            let bad = u64::try_from((lo..hi).filter(|&n| memo.grade(2 * n) != memo.grade(2 * n + 1)).count()).unwrap();
            row.actual_eventual_unbalanced_even_pairs = Some(bad);
            row.b_k = Some(ratio(&Fraction::new(bad, lo)));
            row.actual_unsafe_refinement_measure = Some(ratio(&Fraction::new(bad, 2 * lo)));
        }
        rows.push(row);
        println!("Finite dyadic census passed: {k}");
    }

    let mut root_rows = Vec::new();
    for root in [1u64, 3, 5, 13, 27] {
        let g0 = memo.grade(root);
        let constant = if g0 >= 0 {
            Fraction::new(p2_big(g0), BigInt::from(root + 1))
        } else {
            Fraction::new(1, BigInt::from(root + 1) << usize::try_from(-g0).unwrap())
        };
        let mut cap = 0u64;
        while five_sixths.pow(i64::try_from(cap + 1).unwrap()) > constant {
            cap += 1;
        }
        let mut frontier = vec![root];
        for depth in 0..13u64 {
            assert!(frontier.iter().all(|&n| memo.grade(n) == g0 + i(depth) && memo.at(n).1 <= cap));
            counts.add("safe_general_root_leaves", u64::try_from(frontier.len()).unwrap());
            root_rows.push(RootRow { root, depth, safe_leaves: frontier.len(), uniform_odd_cap: cap });
            if depth < 12 {
                let mut next = Vec::new();
                for &n in &frontier {
                    for child in [2 * n, 2 * n + 1] {
                        if memo.grade(child) == g0 + i(depth) + 1 {
                            next.push(child);
                        }
                    }
                }
                frontier = next;
            }
        }
    }
    Finite {
        maximum_source: maximum,
        counts,
        dyadic_rows: rows,
        general_convergent_roots: root_rows,
        scope: "All sampled starts have explicit finite first arrivals at one. Counts do not estimate an asymptotic error.",
    }
}

fn p2_big(e: i64) -> BigInt {
    BigInt::from(1u8) << usize::try_from(e).unwrap()
}

#[derive(Serialize)]
struct External {
    reused_completed_replay: bool,
    project_module_source_object_log_hashes_revalidated: u64,
    premise_used: &'static str,
    full_third_party_source_rebuild: bool,
    natural_passage_or_density_one_premise_used: bool,
}

fn text(v: &Value) -> &str {
    v.as_str().unwrap()
}

fn validate_external() -> External {
    let record: Value = serde_json::from_str(&fs::read_to_string(root("results/predecessor-density-review/verification.json")).unwrap()).unwrap();
    assert!(record["status"] == "passed" && record["modules_total"] == 389);
    let assembled = PathBuf::from(text(&record["assembled"]));
    for b in record["builds"].as_array().unwrap() {
        let command: Vec<&str> = b["command"].as_array().unwrap().iter().map(text).collect();
        let source = assembled.join(command.last().unwrap());
        let position = command.iter().position(|&c| c == "-o").unwrap();
        let obj = PathBuf::from(command[position + 1]);
        assert!(digest(&source) == text(&b["source_sha256"]), "{}", source.display());
        assert!(digest(&obj) == text(&b["olean_sha256"]), "{}", obj.display());
        assert!(digest(&root(text(&b["log"]))) == text(&b["log_sha256"]), "{}", text(&b["log"]));
    }
    assert!(digest(&assembled.join("lake-manifest.json")) == text(&record["lake_manifest_sha256"]));
    External {
        reused_completed_replay: true,
        project_module_source_object_log_hashes_revalidated: 389,
        premise_used: "Positive lower natural density of predecessors of 1 only.",
        full_third_party_source_rebuild: false,
        natural_passage_or_density_one_premise_used: false,
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A fresh directory named like `tempfile.TemporaryDirectory(prefix='collatz-dyadic-defects-')`.
fn temp_dir() -> TempDir {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let mut state = nanos ^ u128::from(std::process::id());
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    let suffix: String = (0..8)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            char::from(alphabet[usize::try_from((state >> 33) % 37).unwrap()])
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-dyadic-defects-{suffix}"));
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
    elapsed_seconds: PyFloat,
    fresh_build: bool,
    native_computation_used: bool,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build_lean() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).stderr(std::process::Stdio::inherit()).output().unwrap();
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
        let text = String::from_utf8(result.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        assert!(!["error:", "warning:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCE {
            let found = axiom_blocks(&text);
            let names: BTreeSet<&str> = found.iter().map(|(n, _)| n.as_str()).collect();
            let wanted: Vec<String> = THEOREMS.iter().map(|t| format!("DyadicCoalescenceDefects.{t}")).collect();
            assert!(found.len() == THEOREMS.len());
            assert!(names == wanted.iter().map(String::as_str).collect());
            for (_, axioms) in &found {
                assert!(axioms
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
            }
        }
        // `round(seconds, 3)`: the exact binary value rounded to three decimals.
        let elapsed: f64 = format!("{:.3}", start.elapsed().as_secs_f64()).parse().unwrap();
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command,
            returncode: 0,
            elapsed_seconds: PyFloat(elapsed),
            fresh_build: true,
            native_computation_used: false,
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Lean passed: {source}");
    }
    (version, builds)
}

#[derive(Serialize)]
struct Record {
    verified_at_utc: String,
    status: &'static str,
    collatz_status: &'static str,
    lean_version: String,
    kernel_theorems_audited: usize,
    builds: Vec<Build>,
    prior_hashes_validated: OrderedMap<usize>,
    external_input: External,
    kernel_scope: [&'static str; 4],
    written_scope: [&'static str; 5],
    finite_scope: Counter,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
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

fn run() {
    fs::create_dir_all(root(OUT_DIR)).unwrap();
    let prior = [
        "results/coalescence-grades/verification.json",
        "results/coalescence-tail/verification.json",
        "results/weighted-dissipation/verification.json",
    ];
    let mut prior_counts = OrderedMap::new();
    for name in prior {
        let record: Value = serde_json::from_str(&fs::read_to_string(root(name)).unwrap()).unwrap();
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == text(expected), "{name} {path}");
        }
        prior_counts.insert(name, hashes.len());
    }
    let external = validate_external();
    println!("Revalidated completed external PLD replay; no rebuild.");
    let (version, builds) = build_lean();
    let finite = finite_checks();
    fs::write(root(OUT_DIR).join("replay.json"), json_text(&finite)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.push(SELF_PATH.to_owned());
    files.extend(["docs/DYADIC-COALESCENCE-DEFECTS.md", "docs/COALESCENCE-TAIL.md"].map(String::from));
    files.extend(prior.map(String::from));
    files.extend(
        ["results/predecessor-density-review/verification.json", "results/dyadic-coalescence-defects/replay.json"]
            .map(String::from),
    );
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Record {
        verified_at_utc: utc_now(),
        status: "passed",
        collatz_status: "unresolved",
        lean_version: version,
        kernel_theorems_audited: THEOREMS.len(),
        builds,
        prior_hashes_validated: prior_counts,
        external_input: external,
        kernel_scope: [
            "Arrival-grade uniqueness and transport along doubling or a balanced odd refinement.",
            "A strict rational envelope before first arrival at one.",
            "A source-size and odd-count bound on arrival length; injectivity of endpoint plus parity word.",
            "Every leading-grade first arrival uses at most three odd inputs.",
        ],
        written_scope: [
            "A polynomial bound on sources with bounded first-arrival odd count.",
            "Uninterrupted balanced descendants of any convergent root have bounded first-arrival odd count and zero limiting fraction.",
            "Dyadic paths eventually making only balanced refinements, and later visiting the known basin, form a null set.",
            "Using positive lower density at one, actual eventual-unbalanced even-pair fractions B_k have divergent sum.",
            "If full Collatz holds, almost every dyadic path has infinitely many such unweighted defects despite having identically zero infinite weights.",
        ],
        finite_scope: finite.counts,
        not_proved: [
            "A summable bound for actual infinite-weight changes.",
            "Zero escaping mass or exclusion of other cycles.",
            "The full positive-integer Collatz conjecture.",
        ],
        sha256,
    };
    fs::write(root(OUT_DIR).join("verification.json"), json_text(&record)).unwrap();
    println!("PASS: dyadic coalescence defects; full Collatz remains unresolved.");
}

fn main() {
    if std::panic::catch_unwind(run).is_err() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn axiom_blocks_are_found_at_line_starts() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\nx 'C' does not depend on any axioms\n'D.e' does not depend on any axioms\n";
        let found = axiom_blocks(text);
        assert_eq!(found, vec![("A.b".to_owned(), "propext, Quot.sound".to_owned()), ("D.e".to_owned(), String::new())]);
    }

    #[test]
    fn the_shortcut_map_halves_or_triples() {
        assert_eq!((shortcut(6), shortcut(7), shortcut(1)), (3, 11, 2));
    }
}
