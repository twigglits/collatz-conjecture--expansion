//! Exact finite checks for the written c_0 tail-profile argument: whole loss-age tail profiles equal
//! shorter prefix deficits, cutoff cases, common-landing comparisons, scalar-tail and uniform
//! integrability splits, and sparse prearrival bounds, after authenticating four prior records, with
//! fresh Lean builds. Finite replay does not prove the analytic coupling inputs, sequence-space
//! convergence, an integrable tail, or universal Collatz convergence. It reproduces the output of
//! the Python script `verify_deficit_tail_profile.py`.

#[path = "../deficit_limit_law.rs"]
mod deficit_limit_law;
#[path = "../prearrival_deficit_transfer.rs"]
mod prearrival_deficit_transfer;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use deficit_limit_law::{IndependentPath, independent_path};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use prearrival_deficit_transfer::{Deficits, Enclosure, Ratio, prearrival, ratio};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/deficit-tail-profile";
const SELF_PATH: &str = "src/bin/verify-deficit-tail-profile.rs";
const MODULE_PATH: &str = "src/deficit_limit_law.rs";
const PREARRIVAL_PATH: &str = "src/prearrival_deficit_transfer.rs";
const SOURCES: [&str; 3] = ["lean/DeficitLimitLaw.lean", "lean/DeficitClockMoment.lean", "lean/DeficitTailProfile.lean"];
const THEOREMS: [&str; 8] = [
    "age_tail_is_shorter_clock", "age_tail_is_prefix", "cutoff_in_tail", "cutoff_in_front",
    "simultaneous_common_tail", "scalar_tail_below_clock_tail", "tail_uniform_integrability_split",
    "sparse_support_split",
];
const PRIOR: [&str; 4] = [
    "results/deficit-clock-moment/verification.json",
    "results/deficit-limit-law/verification.json",
    "results/prearrival-deficit-transfer/verification.json",
    "results/signed-arrival-windows/verification.json",
];
const CUTOFFS: [usize; 8] = [0, 1, 4, 16, 32, 64, 128, 256];
const LIMIT: usize = 4096;

fn root(name: &str) -> PathBuf {
    Path::new(ROOT).join(name)
}

fn digest(path: &Path) -> String {
    Sha256::digest(fs::read(path).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn fi(n: impl Into<BigInt>) -> Fraction {
    Fraction::from_int(n)
}

fn precision() -> BigInt {
    BigInt::one() << 96usize
}

fn is_odd(n: &BigInt) -> bool {
    n.magnitude().bit(0)
}

fn count(n: usize) -> u64 {
    u64::try_from(n).expect("fits")
}

fn max_f(a: &Fraction, b: &Fraction) -> Fraction {
    if b > a { b.clone() } else { a.clone() }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-tail-profile-")`.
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
    let path = env::temp_dir().join(format!("collatz-tail-profile-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

/// `re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.M)`
fn axiom_roots(text: &str) -> Vec<(String, String)> {
    let mut roots = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        if !line.starts_with('\'') {
            continue;
        }
        let rest = &text[start + 1..];
        let Some(end) = rest.find('\'') else { continue };
        if end == 0 {
            continue;
        }
        let name = &rest[..end];
        let Some(after) = rest[end + 1..].strip_prefix(' ') else { continue };
        if let Some(tail) = after.strip_prefix("depends on axioms:") {
            let tail = tail.trim_start();
            if let Some(list) = tail.strip_prefix('[')
                && let Some(close) = list.find(']')
            {
                roots.push((name.to_string(), list[..close].to_string()));
            }
        } else if after.starts_with("does not depend on any axioms") {
            roots.push((name.to_string(), String::new()));
        }
    }
    roots
}

#[derive(Serialize)]
struct Build {
    source: String,
    source_sha256: String,
    command: Vec<String>,
    returncode: i32,
    fresh_build: bool,
    native_computation_used: bool,
    elapsed_seconds: PyFloat,
    log: String,
    log_sha256: String,
    olean_sha256: String,
}

fn build() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().expect("could not start lean");
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert!(version.contains("4.33.1") && version.contains("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    let mut builds = Vec::new();
    let directory = temp_dir();
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = directory.0.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let command: Vec<String> = ["lean", "-o", obj.to_str().unwrap(), source].map(String::from).to_vec();
        let start = Instant::now();
        // `sh` merges stderr into stdout in one pipe, like subprocess.STDOUT.
        let p = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&command)
            .current_dir(ROOT)
            .env("LEAN_PATH", &directory.0)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .expect("could not start lean");
        let text = String::from_utf8(p.stdout).unwrap().replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        let returncode = p.status.code().unwrap_or(-1);
        assert!(returncode == 0, "{text}");
        assert!(!["warning:", "error:", "sorryAx", "ofReduceBool"].iter().any(|s| text.contains(s)));
        if source == SOURCES[SOURCES.len() - 1] {
            let roots = axiom_roots(&text);
            let names: BTreeSet<&str> = roots.iter().map(|(n, _)| n.as_str()).collect();
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("DeficitTailProfile.{t}")).collect();
            assert!(names == expected.iter().map(String::as_str).collect());
            assert!(roots.len() == THEOREMS.len());
            for (name, axioms) in &roots {
                for x in axioms.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    assert!(["propext", "Classical.choice", "Quot.sound"].contains(&x), "{name}");
                }
            }
        }
        builds.push(Build {
            source: source.to_string(),
            source_sha256: digest(&root(source)),
            command,
            returncode,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: PyFloat(round(start.elapsed().as_secs_f64(), 3)),
            log: format!("{OUT_DIR}/{stem}.log"),
            log_sha256: digest(&log),
            olean_sha256: digest(&obj),
        });
        println!("Fresh Lean build passed: {source}");
    }
    drop(directory);
    (version, builds)
}

/// A shortcut path with its prefix deficits and its tail profile.
struct Path3 {
    base: IndependentPath,
    prefix_deficit: Vec<Fraction>,
    profile: Vec<Fraction>,
}

/// The tail profile of `path` at cutoff `l`, zero beyond the profile.
fn tail(path: &Path3, l: usize) -> Fraction {
    path.profile.get(l).cloned().unwrap_or_else(Fraction::zero)
}

/// Adds the two multiples of `2^-96` that enclose `value` to `pair`.
fn add_enclosure(pair: &mut [BigInt; 2], value: &Fraction) {
    let num = value.numerator() * precision();
    assert!(!num.is_negative() && value.denominator().is_positive());
    let (lo, rem) = (&num / value.denominator(), &num % value.denominator());
    pair[1] += &lo + BigInt::from(u8::from(!rem.is_zero()));
    pair[0] += lo;
}

fn interval(pair: &[BigInt; 2], n: u64) -> Enclosure {
    let scale = BigInt::from(n) * precision();
    Enclosure { lower: ratio(&Fraction::new(pair[0].clone(), scale.clone())), upper: ratio(&Fraction::new(pair[1].clone(), scale)) }
}

fn frac(r: &Ratio) -> Fraction {
    Fraction::new(r.0.clone(), r.1.clone())
}

fn overlaps(a: &Enclosure, b: &Enclosure) -> bool {
    frac(&a.lower) <= frac(&b.upper) && frac(&b.lower) <= frac(&a.upper)
}

/// A JSON pair `[numerator, denominator]` read from a record, with all digits.
fn pair_of(v: &serde_json::Value) -> Ratio {
    let a = v.as_array().expect("a pair");
    assert!(a.len() == 2);
    Ratio(a[0].to_string().parse().unwrap(), a[1].to_string().parse().unwrap())
}

fn enclosure_of(v: &serde_json::Value) -> Enclosure {
    Enclosure { lower: pair_of(&v["lower"]), upper: pair_of(&v["upper"]) }
}

#[derive(Serialize)]
struct BandRow {
    level: usize,
    source_interval: [u64; 2],
    mean_tail_profiles: OrderedMap<Enclosure>,
    probabilities_tail_exceeds_one_sixteenth: OrderedMap<Ratio>,
}

type Pairs = Vec<[BigInt; 2]>;

fn profiles(counts: &mut Counter) -> (Vec<Path3>, Vec<Pairs>, Vec<BandRow>) {
    let mut memo = Deficits::new();
    let mut paths: Vec<Path3> = Vec::new();
    let zero_pair = || [BigInt::zero(), BigInt::zero()];
    let mut bands: Vec<Vec<[BigInt; 2]>> = (0..12).map(|_| CUTOFFS.iter().map(|_| zero_pair()).collect()).collect();
    let mut prefix: Vec<Pairs> = CUTOFFS.iter().map(|_| vec![zero_pair()]).collect();
    for n in 1..LIMIT {
        let path = independent_path(&BigInt::from(n), counts);
        let (t, d) = (path.t, path.d.clone());
        assert!(memo.get(&BigInt::from(n), counts) == (t, d.clone()));
        let tt = usize::try_from(t).expect("fits");
        let mut accumulated = vec![Fraction::zero()];
        for weight in &path.weights[..path.weights.len() - 1] {
            let next = (&accumulated[accumulated.len() - 1] + Fraction::one()) - weight;
            accumulated.push(next);
        }
        assert!(accumulated[accumulated.len() - 1] == d);
        // Sum losses from the odd-state formula, independently of prefix sums.
        let mut masses: Vec<Fraction> = (0..tt + 2).map(|_| Fraction::zero()).collect();
        for (j, v) in path.values[..path.values.len() - 1].iter().enumerate() {
            let loss = if is_odd(v) { &path.weights[j] / fi(v * 3 + 1) } else { Fraction::zero() };
            assert!(loss == &path.weights[j] - &path.weights[j + 1]);
            masses[tt - j - 1] += loss;
            counts.add("independent_loss_terms", 1);
        }
        let mut remaining: Fraction = masses[1..].iter().fold(Fraction::zero(), |s, m| s + m);
        let mut age_tail: Fraction = masses.iter().enumerate().fold(Fraction::zero(), |s, (age, m)| s + fi(count(age)) * m);
        let mut profile: Vec<Fraction> = Vec::new();
        for l in 0..tt + 2 {
            let q = accumulated[tt.saturating_sub(l)].clone();
            assert!(q == age_tail);
            let gap = &d - &q;
            assert!(!q.is_negative() && q <= d && !gap.is_negative() && gap <= fi(count(l)));
            if let Some(last) = profile.last() {
                assert!(q <= *last);
            }
            profile.push(q);
            age_tail -= &remaining;
            if l + 1 < masses.len() {
                remaining -= &masses[l + 1];
            }
            assert!(!age_tail.is_negative() && !remaining.is_negative());
            counts.add("exact_all_cutoff_loss_age_identities", 1);
            counts.add("exact_profile_shape_and_cap_checks", 1);
        }
        assert!(age_tail.is_zero() && remaining.is_zero());
        let path = Path3 { base: path, prefix_deficit: accumulated, profile };
        let band = usize::try_from(BigInt::from(n).bits()).expect("fits") - 1;
        for (c, &l) in CUTOFFS.iter().enumerate() {
            let q = tail(&path, l);
            assert!(max_f(&(&d - fi(count(l))), &Fraction::zero()) <= q);
            counts.add("exact_scalar_excess_tail_bounds", 1);
            for k in [1u64, 2, 4] {
                for epsilon in [Fraction::new(1, 16), Fraction::new(1, 2)] {
                    let indicator = if q > epsilon { fi(k) } else { Fraction::zero() };
                    assert!(q <= &epsilon + indicator + max_f(&(&d - fi(k)), &Fraction::zero()));
                    counts.add("exact_uniform_integrability_splits", 1);
                }
            }
            add_enclosure(&mut bands[band][c], &q);
            let mut pair = prefix[c][prefix[c].len() - 1].clone();
            add_enclosure(&mut pair, &q);
            prefix[c].push(pair);
        }
        paths.push(path);
        if [1023, 2047, 4095].contains(&n) {
            println!("All exact tail cutoffs through source {n} passed.");
        }
    }

    for n in 1..LIMIT / 2 {
        let (a, b) = (&paths[n - 1], &paths[2 * n - 1]);
        assert!(b.base.t == a.base.t + 1);
        for l in 0..usize::try_from(b.base.t).expect("fits") + 2 {
            assert!(tail(a, l) == tail(b, l));
        }
        counts.add("exact_whole_profile_halving_invariances", 1);
    }

    let record: serde_json::Value = serde_json::from_slice(&fs::read(root("results/deficit-clock-moment/replay.json")).unwrap()).unwrap();
    let prior = record["bands"].as_array().expect("bands");
    let mut rows = Vec::new();
    for (k, row) in bands.iter().enumerate() {
        let m = 1u64 << k;
        let mut current = OrderedMap::new();
        for (c, l) in CUTOFFS.iter().enumerate() {
            current.insert(&l.to_string(), interval(&row[c], m));
        }
        let mean = &current.get("0").expect("cutoff zero");
        let old_mean = enclosure_of(&prior[k]["mean_deficit"]);
        assert!(pair_cmp(&mean.lower, &old_mean.lower) && pair_cmp(&mean.upper, &old_mean.upper));
        for (l, old) in prior[k]["remaining_clock_tail_moments"].as_object().expect("moments") {
            assert!(overlaps(current.get(l).expect("a cutoff"), &enclosure_of(old)));
            counts.add("authenticated_prior_clock_tail_comparisons", 1);
        }
        let mut probabilities = OrderedMap::new();
        for &l in &CUTOFFS {
            let exceeding = (m..2 * m).filter(|&n| tail(&paths[usize::try_from(n).expect("fits") - 1], l) > Fraction::new(1, 16)).count();
            probabilities.insert(&l.to_string(), ratio(&Fraction::new(count(exceeding), m)));
        }
        rows.push(BandRow {
            level: k,
            source_interval: [m, 2 * m],
            mean_tail_profiles: current,
            probabilities_tail_exceeds_one_sixteenth: probabilities,
        });
    }
    (paths, prefix, rows)
}

fn pair_cmp(a: &Ratio, b: &Ratio) -> bool {
    a.0 == b.0 && a.1 == b.1
}

#[derive(Serialize)]
struct LandingRow {
    floor: u64,
    sources: usize,
    landing_groups: usize,
}

fn passages(paths: &[Path3], counts: &mut Counter) -> Vec<LandingRow> {
    let mut rows = Vec::new();
    for floor in [1u64, 3, 7, 31, 127, 511] {
        let floor_big = BigInt::from(floor);
        let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        // marks[n - 1] = (i, b, p)
        let mut marks: Vec<(usize, usize, Fraction)> = Vec::new();
        for n in 1..LIMIT {
            let path = &paths[n - 1];
            let values = &path.base.values;
            let i = values.iter().position(|x| is_odd(x) && *x <= floor_big).expect("an odd value below the floor");
            let (bv, p) = (&values[i], &path.base.weights[i]);
            let b = usize::try_from(bv).expect("fits");
            let base = &paths[b - 1];
            let (t, e, a) = (base.base.t, Fraction::one() - p, &path.prefix_deficit[i]);
            assert!(path.base.t == count(i) + t);
            assert!(values[..i].iter().all(|x| x > bv));
            assert!(values[..i].iter().filter(|x| is_odd(x)).all(|x| *x > floor_big));
            assert!(path.base.weights[..=i].iter().all(|w| &(Fraction::one() - &e) <= w && *w <= Fraction::one()));
            for l in 0..usize::try_from(path.base.t).expect("fits") + 2 {
                let (q, qb) = (tail(path, l), tail(base, l));
                if count(l) <= t {
                    assert!(q == a + p * &qb + (Fraction::one() - p) * fi(t - count(l)));
                    counts.add("exact_cutoffs_after_landing", 1);
                } else {
                    assert!(qb.is_zero());
                    let index = (i + usize::try_from(t).expect("fits")).saturating_sub(l);
                    assert!(q == path.prefix_deficit[index]);
                    assert!(q <= &e * fi(count(i)));
                    counts.add("exact_cutoffs_before_landing", 1);
                }
                let diff = &q - &qb;
                assert!(!diff.is_negative() && diff <= &e * fi(count(i) + t));
            }
            counts.add("exact_whole_profile_landing_bounds", 1);
            groups.entry(b).or_default().push(n);
            marks.push((i, b, p.clone()));
        }
        for sources in groups.values() {
            // Use a long prefix as reference, rather than always the landing b.
            let m = *sources.iter().max_by_key(|n| (marks[**n - 1].0, **n)).expect("nonempty");
            let q = &marks[m - 1].2;
            for &n in sources {
                let p = &marks[n - 1].2;
                let e = max_f(&(Fraction::one() - p), &(Fraction::one() - q));
                let clock = paths[n - 1].base.t.max(paths[m - 1].base.t);
                let mut norm = Fraction::zero();
                for l in 0..usize::try_from(clock).expect("fits") + 2 {
                    norm = max_f(&norm, &(tail(&paths[n - 1], l) - tail(&paths[m - 1], l)).abs());
                }
                assert!(norm <= &e * fi(clock));
                counts.add("exact_whole_profile_common_landing_comparisons", 1);
                if *p < Fraction::one() && *q < Fraction::one() {
                    counts.add("common_landings_with_loss_on_both_prefixes", 1);
                }
            }
        }
        rows.push(LandingRow { floor, sources: paths.len(), landing_groups: groups.len() });
        println!("Simultaneous common-landing profile checks passed at floor {floor}");
    }
    rows
}

#[derive(Serialize)]
struct CutoffBounds {
    child_tail_mean: Enclosure,
    #[serde(rename = "prefix_tail_mean_at_six_M")]
    prefix_tail_mean_at_six_m: Enclosure,
    certified_child_bound_upper: Ratio,
    certified_prefix_bound_upper: Ratio,
}

#[derive(Serialize)]
struct SparseRow {
    parent_interval: [u64; 2],
    nonfusion_fraction: Ratio,
    prearrival_mean: Enclosure,
    cutoff_bounds: OrderedMap<CutoffBounds>,
}

fn sparse_prearrival(paths: &[Path3], prefix: &[Pairs], counts: &mut Counter) -> Vec<SparseRow> {
    let record: serde_json::Value = serde_json::from_slice(&fs::read(root("results/signed-arrival-windows/replay.json")).unwrap()).unwrap();
    let old = record["finite_signed_bands"]["rows"].as_array().expect("rows");
    let mut rows = Vec::new();
    let factor = Fraction::new(23, 3);
    for k in 0usize..10 {
        let m = 1u64 << k;
        let mut nonfused = 0u64;
        let mut hsum = [BigInt::zero(), BigInt::zero()];
        let mut qsum: Vec<[BigInt; 2]> = CUTOFFS.iter().map(|_| [BigInt::zero(), BigInt::zero()]).collect();
        for n in m..2 * m {
            let q = 3 * n + 2;
            let (parent, child) = (&paths[usize::try_from(n).expect("fits") - 1], &paths[usize::try_from(q).expect("fits") - 1]);
            assert!(parent.base.t.min(child.base.t) >= count(k));
            let a = parent.base.values[..k].iter().filter(|v| is_odd(v)).count();
            let b = 1 + child.base.values[..k].iter().filter(|v| is_odd(v)).count();
            let event = parent.base.values[k] != child.base.values[k] || a != b;
            nonfused += u64::from(event);
            let h = prearrival(&BigInt::from(n), counts, None).h;
            if !event {
                assert!(h.is_zero());
                counts.add("exact_zero_prearrival_cost_off_nonfusion", 1);
            }
            assert!(h <= &factor * &child.base.d + Fraction::one());
            for (c, &l) in CUTOFFS.iter().enumerate() {
                let tail_value = tail(child, l);
                let allowed = if event { &factor * fi(count(l)) + Fraction::one() + &factor * &tail_value } else { Fraction::zero() };
                assert!(h <= allowed);
                add_enclosure(&mut qsum[c], &tail_value);
                counts.add("exact_sparse_prearrival_tail_bounds", 1);
            }
            add_enclosure(&mut hsum, &h);
            counts.add("exact_prearrival_support_checks", 1);
        }
        assert!(Some(nonfused) == old[k]["nonfused_at_prefix"].as_u64());
        let (hmean, eta) = (interval(&hsum, m), Fraction::new(nonfused, m));
        let prior = enclosure_of(&old[k]["unhalved_mean_costs"]["before_both_arrivals"]);
        assert!(overlaps(&hmean, &prior));
        let mut bounds = OrderedMap::new();
        for (c, &l) in CUTOFFS.iter().enumerate() {
            // All q are distinct and below 6M. Include the unused sources too.
            let at_six = &prefix[c][usize::try_from(6 * m).expect("fits")];
            assert!(qsum[c][0] <= at_six[0]);
            let lead = (&factor * fi(count(l)) + Fraction::one()) * &eta;
            let band_bound = &lead + &factor * Fraction::new(qsum[c][1].clone(), BigInt::from(m) * precision());
            let prefix_bound = &lead + fi(46) * Fraction::new(at_six[1].clone(), BigInt::from(6 * m) * precision());
            assert!(frac(&hmean.upper) <= band_bound && band_bound <= prefix_bound);
            bounds.insert(
                &l.to_string(),
                CutoffBounds {
                    child_tail_mean: interval(&qsum[c], m),
                    prefix_tail_mean_at_six_m: interval(at_six, 6 * m),
                    certified_child_bound_upper: ratio(&band_bound),
                    certified_prefix_bound_upper: ratio(&prefix_bound),
                },
            );
            counts.add("exact_sparse_band_and_prefix_transfers", 1);
        }
        rows.push(SparseRow { parent_interval: [m, 2 * m], nonfusion_fraction: ratio(&eta), prearrival_mean: hmean, cutoff_bounds: bounds });
        counts.add("authenticated_prior_prearrival_band_comparisons", 1);
        println!("Sparse prearrival band passed: {k}");
    }
    rows
}

/// Python's `datetime.now(timezone.utc).isoformat()`.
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
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

#[derive(Serialize)]
struct Replay<'a> {
    source_interval: [usize; 2],
    tail_profile_bands: &'a Vec<BandRow>,
    first_odd_passages: &'a Vec<LandingRow>,
    sparse_prearrival_bands: &'a Vec<SparseRow>,
    counts: &'a Counter,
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
    prior_hashes_validated: OrderedMap<usize>,
    finite_scope: Counter,
    kernel_scope: [&'static str; 2],
    written_scope: [&'static str; 5],
    analytic_scope: &'static str,
    floating_scope: &'static str,
    not_proved: [&'static str; 3],
    sha256: OrderedMap<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Counter,
}

fn json_text<T: Serialize>(value: &T) -> String {
    serde_json::to_string_pretty(value).unwrap() + "\n"
}

fn run() {
    let out = root(OUT_DIR);
    fs::create_dir_all(&out).unwrap();
    let mut validated = OrderedMap::new();
    for name in PRIOR {
        let record: serde_json::Value = serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap();
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    let (paths, prefix, bands) = profiles(&mut counts);
    let landing_rows = passages(&paths, &mut counts);
    let sparse_rows = sparse_prearrival(&paths, &prefix, &mut counts);
    let replay = Replay {
        source_interval: [1, LIMIT],
        tail_profile_bands: &bands,
        first_odd_passages: &landing_rows,
        sparse_prearrival_bands: &sparse_rows,
        counts: &counts,
        scope: "All sampled sources actually reach one. No finite run establishes uniform tail decay over all source sizes.",
    };
    fs::write(out.join("replay.json"), json_text(&replay)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend(
        [
            SELF_PATH, MODULE_PATH, PREARRIVAL_PATH, "docs/DEFICIT-TAIL-PROFILE.md",
            "docs/DEFICIT-CLOCK-MOMENT.md", "docs/DEFICIT-LIMIT-LAW.md",
            "docs/PREARRIVAL-DEFICIT-TRANSFER.md", "docs/SIGNED-ARRIVAL-WINDOWS.md",
            "docs/WEIGHTED-DISSIPATION.md",
        ]
        .map(String::from),
    );
    files.extend(PRIOR.map(String::from));
    files.extend([
        "results/deficit-clock-moment/replay.json".to_string(),
        "results/signed-arrival-windows/replay.json".to_string(),
        "results/deficit-tail-profile/replay.json".to_string(),
    ]);
    files.extend(builds.iter().map(|b| b.log.clone()));
    let mut sha256 = OrderedMap::new();
    for f in &files {
        sha256.insert(f, digest(&root(f)));
    }
    let record = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: validated,
        finite_scope: counts.clone(),
        kernel_scope: [
            "Finite rational loss-age tails equal shorter prefix deficits.",
            "Cutoff cases, simultaneous common-tail comparison, scalar-tail and sparse-support inequalities.",
        ],
        written_scope: [
            "Joint convergence of the global minimum, the entire deficit tail profile in c_0, and terminal weight.",
            "Uniform vanishing of profile tails in probability, not in mean.",
            "The limiting deficit law's first moment equals the weighted remaining-clock series as an extended value, possibly infinite.",
            "Equivalence of source-deficit uniform integrability, uniform mean clock-tail decay, and convergence of source means to the finite common moment.",
            "Under these unproved equivalent conditions, the known-child prearrival mean tends to zero.",
        ],
        analytic_scope: "The sequence-space and density deductions use the earlier local WRITTEN first-passage, packing and coalescence arguments. No external reciprocal density floor or new external build is used.",
        floating_scope: "No floating-point verification decisions; aggregate intervals use exact directed integer rounding at scale 2^96.",
        not_proved: [
            "Finiteness of the limiting mean, bounded source means, uniform integrability or uniform mean tail decay.",
            "A bound for negative arrival advances, postarrival drift or unknown-child pairs.",
            "A new arrival-clock bound, escape exclusion, other-cycle exclusion or full Collatz.",
        ],
        sha256,
    };
    fs::write(out.join("verification.json"), json_text(&record)).unwrap();
    println!("{}", json_text(&Summary { status: "passed", kernel_roots: THEOREMS.len(), counts: &counts }).trim_end_matches('\n'));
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
    fn enclosure_of_one_third_is_directed() {
        let mut pair = [BigInt::zero(), BigInt::zero()];
        add_enclosure(&mut pair, &Fraction::new(1, 3));
        add_enclosure(&mut pair, &Fraction::new(1, 2));
        assert!(pair[1] == &pair[0] + 1);
        let e = interval(&pair, 2);
        assert!(frac(&e.lower) < Fraction::new(5, 12) && Fraction::new(5, 12) < frac(&e.upper));
    }
}
