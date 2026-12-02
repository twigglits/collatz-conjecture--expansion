//! Exact minimum-cap transport and finite actual-Collatz obstructions, with the Lean builds of the
//! files behind them. It reproduces the output of the Python script
//! `verify_minimum_cap_transport.py`.
//!
//! The censuses are independent integer arithmetic, not kernel certificates: a small exact replay
//! (prefix minima, cap formulas, population transport, layer-cake sums), a large replay of 780
//! population rows, and a source-by-source replay that recomputes the three late minima. No prefix
//! timeout is used to assert a global minimum or nonconvergence.

use collatz_search::python_dict::Counter;
use collatz_search::python_fraction::Fraction;
use serde::{Serialize, Serializer, ser::SerializeMap};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::VecDeque;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const SELF_PATH: &str = "src/bin/verify-minimum-cap-transport.rs";
const OUT_DIR: &str = "results/minimum-cap-transport";
const SOURCES: [&str; 5] = [
    "CollatzContradiction.lean", "lean/ClockedMinimum.lean", "lean/DensityCountermodel.lean",
    "lean/MinimumTailRigidity.lean", "lean/MinimumCapTransport.lean",
];
const THEOREMS: [&str; 22] = [
    "prefix_le_source", "prefix_succ_le", "prefix_clock_mono", "even_minimum_transport",
    "odd_minimum_transport", "tail_value_mono", "cap_add_identity", "cap_below_floor",
    "cap_above_floor", "cap_mono", "cap_zero_of_le", "cap_sum_clock_mono", "cap_sum_stays_zero",
    "even_tail_transport", "odd_tail_transport", "source_one_tail_zero",
    "odd_population_transport", "even_population_transport", "small_closed_sums",
    "small_sampling_error_positive", "small_future_caps_zero", "small_future_cap_obstruction",
];
const PRIORS: [&str; 2] = [
    "results/minimum-tail-rigidity/verification.json",
    "results/cutoff-descent/verification.json",
];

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

fn big(n: usize) -> i128 {
    i128::try_from(n).expect("small index")
}

/// `[numerator, denominator]` of a fraction.
fn pair(value: &Fraction) -> [i128; 2] {
    [
        i128::try_from(value.numerator().clone()).expect("fits"),
        i128::try_from(value.denominator().clone()).expect("fits"),
    ]
}

fn g(h: i128, y: i128) -> i128 {
    if y > h { y } else { 0 }
}

fn loss(h: i128, s: i128, y: i128) -> i128 {
    g(h, y) - g(h, s.min(y))
}

/// `[0] + accumulate(g(h, y) for y in row[1:])`.
fn sums(row: &[i128], h: i128) -> Vec<i128> {
    let mut out = vec![0];
    let mut total = 0;
    for &y in &row[1..] {
        total += g(h, y);
        out.push(total);
    }
    out
}

/// One ordinary Collatz step of every state (state 0 stays 0).
fn step(states: &mut [i128]) {
    states[0] = 0;
    for v in &mut states[1..] {
        *v = if *v & 1 == 1 { 3 * *v + 1 } else { *v / 2 };
    }
}

#[derive(Clone, Serialize)]
struct Record {
    floor: i128,
    parent_clock: i128,
    tail_clock: i128,
    source_cutoff: usize,
    even_cutoff: usize,
    odd_sources: usize,
    child_cutoff: usize,
    parent_tail_sum: i128,
    even_tail_sum: i128,
    child_tail_sum: i128,
    progression_tail_sum: i128,
    cap_sum: i128,
    positive_cap_terms: usize,
    prefix_tail_mean: [i128; 2],
    sampling_error: [i128; 2],
    fair_residual: [i128; 2],
    coefficient_deficit: [i128; 2],
    positive_fair_residual_with_zero_cap: bool,
    dyadic_half_budget_passes_here: bool,
}

#[derive(Clone, Serialize)]
struct LargeRecord {
    #[serde(flatten)]
    record: Record,
    k: usize,
    clock_factor: usize,
}

/// `rows` hold the prefix minima at clocks T-2, T-1 and T.
fn population_record(rows: [&[i128]; 3], clock: i128, cutoff: usize, floor: i128) -> Record {
    let [child, even, parent] = rows;
    let (a, x) = (cutoff / 2, (cutoff - 1) / 2);
    let c = 3 * x + 2;
    let total = |row: &[i128], last: usize| -> i128 { row[1..=last].iter().map(|&y| g(floor, y)).sum() };
    let parent_sum = total(parent, cutoff);
    let even_sum = total(even, a);
    let child_sum = total(child, c);
    let progression_sum: i128 = (1..=x).map(|n| g(floor, child[3 * n + 2])).sum();
    let caps: Vec<i128> = (1..=x).map(|n| loss(floor, big(2 * n + 1), child[3 * n + 2])).collect();
    let cap_sum: i128 = caps.iter().sum();
    assert!(parent_sum + cap_sum == even_sum + progression_sum);
    let fr = |n: i128, d: i128| Fraction::new(n, d);
    let delta = &fr(progression_sum, big(x)) - &fr(child_sum, big(c));
    let residual = &fr(parent_sum, big(cutoff)) - &(&(&fr(even_sum, big(a)) + &fr(child_sum, big(c))) / &Fraction::from_int(2));
    // Keep the coefficient deficit separate from sampling and cap loss.
    let half = fr(1, 2);
    let mut deficit = &(&half - &fr(big(a), big(cutoff))) * &fr(even_sum, big(a));
    deficit += &(&(&half - &fr(big(x), big(cutoff))) * &fr(child_sum, big(c)));
    assert!(!deficit.is_negative());
    assert!(residual == &(&fr(big(x), big(cutoff)) * &delta) - &fr(cap_sum, big(cutoff)) - &deficit);
    Record {
        floor,
        parent_clock: clock,
        tail_clock: clock - 2,
        source_cutoff: cutoff,
        even_cutoff: a,
        odd_sources: x,
        child_cutoff: c,
        parent_tail_sum: parent_sum,
        even_tail_sum: even_sum,
        child_tail_sum: child_sum,
        progression_tail_sum: progression_sum,
        cap_sum,
        positive_cap_terms: caps.iter().filter(|&&v| v > 0).count(),
        prefix_tail_mean: pair(&fr(parent_sum, big(cutoff))),
        sampling_error: pair(&delta),
        fair_residual: pair(&residual),
        coefficient_deficit: pair(&deficit),
        positive_fair_residual_with_zero_cap: residual.is_positive() && cap_sum == 0,
        dyadic_half_budget_passes_here: 2 * parent_sum <= big(cutoff),
    }
}

#[derive(Serialize)]
struct SmallReplay {
    maximum_source: usize,
    last_ordinary_clock: usize,
    kernel_sized_witness: Record,
    scope: &'static str,
}

fn small_replay(counts: &mut Counter) -> SmallReplay {
    let (maximum, horizon) = (3074usize, 130usize);
    let mut states: Vec<i128> = (0..=big(maximum)).collect();
    let mut rows = vec![states.clone()];
    for _ in 0..horizon {
        step(&mut states);
        let last = rows.last().unwrap();
        let row: Vec<i128> = states.iter().zip(last).map(|(&v, &m)| v.min(m)).collect();
        assert!(last.iter().zip(&row).all(|(&a, &b)| b <= a));
        rows.push(row);
        counts.add("small_census_ordinary_steps", u64::try_from(maximum).unwrap());
        counts.add("small_prefix_monotonicity_checks", u64::try_from(maximum).unwrap());
    }
    let cutoffs = [1usize, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 511, 512, 1023, 1024];
    let floors = [1i128, 4, 16, 64, 256];
    let mut samples = Vec::new();
    for t in 0..horizon - 1 {
        for n in 1..=1024usize {
            assert!(rows[t + 1][2 * n] == rows[t][n]);
            assert!(rows[t + 2][2 * n + 1] == big(2 * n + 1).min(rows[t][3 * n + 2]));
            counts.add("individual_even_minimum_transports", 1);
            counts.add("individual_odd_minimum_transports", 1);
        }
        for &h in &floors {
            let parent = sums(&rows[t + 2], h);
            let even = sums(&rows[t + 1], h);
            let (mut caps, mut progressions) = (vec![0i128], vec![0i128]);
            for n in 1..=1024usize {
                let (s, y) = (big(2 * n + 1), rows[t][3 * n + 2]);
                let d = loss(h, s, y);
                assert!(d == if s <= h { g(h, y) } else { (y - s).max(0) });
                assert!(g(h, s.min(y)) + d == g(h, y));
                counts.add("scalar_cap_formula_checks", 1);
                if t > 0 {
                    assert!(d <= loss(h, s, rows[t - 1][3 * n + 2]));
                    counts.add("individual_cap_monotonicity_checks", 1);
                }
                caps.push(caps[n - 1] + d);
                progressions.push(progressions[n - 1] + g(h, y));
            }
            for &x in &cutoffs {
                for n in [2 * x + 1, 2 * (x + 1)] {
                    assert!(parent[n] + caps[x] == even[n / 2] + progressions[x]);
                    counts.add("small_population_transport_checks", 1);
                }
            }
            if t == 4 && h == 1 {
                let sample = population_record([&rows[4], &rows[5], &rows[6]], 6, 3, 1);
                assert!(sample.sampling_error == [1, 1]);
                assert!(sample.fair_residual == [1, 6]);
                assert!(sample.cap_sum == 0);
                samples.push(sample);
            }
        }
    }
    // Layer-cake errors share denominator x*c; calculate them as integers.
    for t in [0usize, 2, 4, 8, 16, 32, 64, 128] {
        for x in [1usize, 2, 8, 32, 128, 512, 1024] {
            let c = 3 * x + 2;
            let mut full = vec![0i128; maximum + 2];
            for &v in &rows[t][1..=c] {
                full[usize::try_from(v).unwrap()] += 1;
            }
            let mut prog = vec![0i128; maximum + 2];
            for n in 1..=x {
                prog[usize::try_from(rows[t][3 * n + 2]).unwrap()] += 1;
            }
            for &h in &floors {
                let above = |table: &[i128]| -> (i128, i128) {
                    let mut weight = 0;
                    let mut count = 0;
                    for (y, &v) in table.iter().enumerate() {
                        if big(y) > h {
                            weight += big(y) * v;
                            count += v;
                        }
                    }
                    (weight, count)
                };
                let (full_weight, mut full_survival) = above(&full);
                let (prog_weight, mut prog_survival) = above(&prog);
                let (cb, xb) = (big(c), big(x));
                let weighted = cb * prog_weight - xb * full_weight;
                let mut integrated = h * (cb * prog_survival - xb * full_survival);
                for s in usize::try_from(h).unwrap()..c {
                    integrated += cb * prog_survival - xb * full_survival;
                    full_survival -= full[s + 1];
                    prog_survival -= prog[s + 1];
                }
                assert!(integrated == weighted);
                counts.add("exact_weighted_layer_cake_checks", 1);
            }
        }
    }
    SmallReplay {
        maximum_source: maximum,
        last_ordinary_clock: horizon,
        kernel_sized_witness: samples.remove(0),
        scope: "Actual finite prefixes; no convergence or infinite-minimum inference.",
    }
}

#[derive(Serialize)]
struct LargeReplay {
    maximum_source: usize,
    last_ordinary_clock: usize,
    rows: Vec<LargeRecord>,
    late_witnesses: Vec<LargeRecord>,
    positive_fair_residuals_with_zero_cap: usize,
    scope: &'static str,
}

fn large_replay(counts: &mut Counter) -> (LargeReplay, Vec<Vec<i128>>) {
    let (maximum, horizon) = (98306usize, 256usize);
    // schedules: clock -> [(k, factor)] in order of insertion.
    let mut schedules: Vec<(usize, Vec<(usize, usize)>)> = Vec::new();
    for k in 4..=16usize {
        for factor in [4usize, 6, 8, 10, 12, 16] {
            match schedules.iter_mut().find(|(clock, _)| *clock == k * factor) {
                Some(entry) => entry.1.push((k, factor)),
                None => schedules.push((k * factor, vec![(k, factor)])),
            }
        }
    }
    let mut states: Vec<i128> = (0..=big(maximum)).collect();
    let mut minima = states.clone();
    let mut recent: VecDeque<Vec<i128>> = VecDeque::new();
    recent.push_back(minima.clone());
    let mut records: Vec<LargeRecord> = Vec::new();
    for t in 1..=horizon {
        step(&mut states);
        minima = states.iter().zip(&minima).map(|(&v, &m)| v.min(m)).collect();
        recent.push_back(minima.clone());
        if recent.len() > 3 {
            recent.pop_front();
        }
        counts.add("large_census_ordinary_steps", u64::try_from(maximum).unwrap());
        if let Some((_, list)) = schedules.iter().find(|(clock, _)| *clock == t) {
            for &(k, factor) in list {
                for floor in [1i128, 16, 64, 256, 1024] {
                    for n in [1usize << k, (1usize << k) + 1] {
                        let record = population_record([&recent[0], &recent[1], &recent[2]], big(t), n, floor);
                        records.push(LargeRecord { record, k, clock_factor: factor });
                        counts.add("large_population_transport_checks", 1);
                    }
                }
            }
        }
        if t % 64 == 0 {
            println!("Actual prefix census reached ordinary clock {t}");
        }
    }
    let late: Vec<LargeRecord> =
        records.iter().filter(|r| r.record.parent_clock == 256 && r.record.floor == 64).cloned().collect();
    assert!(late.len() == 2);
    let odd = late.iter().find(|r| r.record.source_cutoff == 65537).expect("odd witness");
    assert!(odd.record.parent_tail_sum == 33999 && odd.record.cap_sum == 0);
    assert!(odd.record.sampling_error == [23790617, 1610645504]);
    assert!(odd.record.fair_residual == [778747256741, 105556874395648]);
    let positive_zero = records.iter().filter(|r| r.record.positive_fair_residual_with_zero_cap).count();
    assert!(positive_zero > 0);
    (
        LargeReplay {
            maximum_source: maximum,
            last_ordinary_clock: horizon,
            rows: records,
            late_witnesses: late,
            positive_fair_residuals_with_zero_cap: positive_zero,
            scope: "780 exact finite rows, not asymptotics; zero cap persists by the separately kernel-proved monotonicity theorem.",
        },
        recent.into_iter().collect(),
    )
}

#[derive(Serialize)]
struct IndependentReplay {
    clocks: [usize; 3],
    source_cutoff: usize,
    witnesses: Vec<Record>,
    scope: &'static str,
}

/// Use separate per-source trajectories; stop only on the absorbing minimum 1.
fn independent_late_replay(reference: &[Vec<i128>], counts: &mut Counter) -> IndependentReplay {
    let maximum = 98306usize;
    let clocks = [254usize, 255, 256];
    let mut rows: Vec<Vec<i128>> = vec![vec![0]; 3];
    for n in 1..=maximum {
        let (mut state, mut lowest, mut clock) = (big(n), big(n), 0usize);
        let mut found: [Option<i128>; 3] = [None; 3];
        let mut steps = 0u64;
        while clock < 256 && lowest != 1 {
            state = if state % 2 == 0 { state / 2 } else { 3 * state + 1 };
            clock += 1;
            lowest = lowest.min(state);
            steps += 1;
            if let Some(i) = clocks.iter().position(|&c| c == clock) {
                found[i] = Some(lowest);
            }
        }
        if steps > 0 {
            counts.add("independent_late_replay_ordinary_steps", steps);
        }
        for i in 0..3 {
            let value = found[i].unwrap_or(1);
            assert!(found[i].is_some() || lowest == 1);
            assert!(value == reference[i][n]);
            rows[i].push(value);
            counts.add("independently_compared_late_minima", 1);
        }
        counts.add("independently_replayed_sources", 1);
    }
    let witnesses = [65536usize, 65537]
        .iter()
        .map(|&n| population_record([&rows[0], &rows[1], &rows[2]], 256, n, 64))
        .collect();
    IndependentReplay {
        clocks,
        source_cutoff: maximum,
        witnesses,
        scope: "Every one of the three late minima is recomputed source by source and compared; no memoized arrivals or future minima.",
    }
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

/// The matches of the regular expression
/// `^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)` with
/// `re.M`, as (name, axiom list) pairs, found left to right without overlap.
fn axiom_blocks(text: &str) -> Vec<(String, String)> {
    let (mut blocks, mut i) = (Vec::new(), 0);
    while i <= text.len() {
        let at_line_start = i == 0 || text.as_bytes()[i - 1] == b'\n';
        if at_line_start && text[i..].starts_with('\'') {
            if let Some(len) = text[i + 1..].find('\'').filter(|&l| l > 0) {
                let end = i + 1 + len;
                let name = &text[i + 1..end];
                let rest = &text[end + 1..];
                if let Some(after) = rest.strip_prefix(" depends on axioms:") {
                    let after = after.trim_start();
                    if let Some(body) = after.strip_prefix('[') {
                        if let Some(k) = body.find(']') {
                            blocks.push((name.to_owned(), body[..k].to_owned()));
                            i = text.len() - (body.len() - k - 1);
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
        match text[i..].chars().next() {
            Some(c) => i += c.len_utf8(),
            None => break,
        }
    }
    blocks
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
            alphabet[usize::try_from((state >> 33) % 37).unwrap()] as char
        })
        .collect();
    let path = env::temp_dir().join(format!("collatz-minimum-cap-{suffix}"));
    fs::create_dir(&path).unwrap();
    TempDir(path)
}

fn build_lean() -> (String, Vec<Build>) {
    let out = Command::new("lean").arg("--version").current_dir(ROOT).output().unwrap();
    assert!(out.status.success());
    let version = String::from_utf8(out.stdout).unwrap().trim().to_owned();
    let mut builds = Vec::new();
    let directory = temp_dir();
    let dir = &directory.0;
    for source in SOURCES {
        let stem = Path::new(source).file_stem().unwrap().to_str().unwrap();
        let obj = dir.join(format!("{stem}.olean"));
        let log = root(OUT_DIR).join(format!("{stem}.log"));
        let args = ["lean".to_owned(), "-o".to_owned(), obj.display().to_string(), source.to_owned()];
        let started = Instant::now();
        // Standard error is merged into standard output, as `stderr=subprocess.STDOUT` does.
        let result = Command::new("sh")
            .args(["-c", "exec \"$@\" 2>&1", "sh"])
            .args(&args)
            .current_dir(ROOT)
            .env("LEAN_PATH", dir)
            .env("LEAN_NUM_THREADS", "1")
            .output()
            .unwrap();
        // Python's text mode turns every line ending into a newline.
        let text = String::from_utf8_lossy(&result.stdout).replace("\r\n", "\n").replace('\r', "\n");
        fs::write(&log, &text).unwrap();
        assert!(result.status.success(), "{text}");
        for s in ["warning:", "error:", "sorryAx", "ofReduceBool"] {
            assert!(!text.contains(s), "{s} in {source}");
        }
        let blocks = axiom_blocks(&text);
        if source == SOURCES[SOURCES.len() - 1] {
            let mut names: Vec<&str> = blocks.iter().map(|(n, _)| n.as_str()).collect();
            names.sort_unstable();
            names.dedup();
            let mut wanted: Vec<String> = THEOREMS.iter().map(|t| format!("{stem}.{t}")).collect();
            wanted.sort_unstable();
            assert!(names == wanted.iter().map(String::as_str).collect::<Vec<_>>());
            assert!(blocks.len() == THEOREMS.len());
        }
        for (name, axioms) in &blocks {
            assert!(
                axioms.split(',').map(str::trim).filter(|s| !s.is_empty())
                    .all(|s| ["propext", "Classical.choice", "Quot.sound"].contains(&s)),
                "{name}"
            );
        }
        builds.push(Build {
            source: source.to_owned(),
            source_sha256: digest(&root(source)),
            command: args.to_vec(),
            returncode: 0,
            fresh_build: true,
            native_computation_used: false,
            elapsed_seconds: (started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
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
struct Replay {
    status: &'static str,
    counts: Counter,
    small_replay: SmallReplay,
    large_replay: LargeReplay,
    independent_late_replay: IndependentReplay,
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
    finite_replay_counts: Counter,
    kernel_scope: &'static str,
    written_scope: [&'static str; 3],
    external_dependency: &'static str,
    finite_scope_limit: &'static str,
    not_proved: [&'static str; 3],
    sha256: Ordered<String>,
}

#[derive(Serialize)]
struct Summary<'a> {
    status: &'static str,
    kernel_roots: usize,
    counts: &'a Counter,
    late_witnesses: &'a [LargeRecord],
}

fn main() {
    fs::create_dir_all(root(OUT_DIR)).unwrap();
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
    let shown: Vec<String> = prior_counts.0.iter().map(|(k, v)| format!("'{k}': {v}")).collect();
    println!("Authenticated prior manifests: {{{}}}", shown.join(", "));
    let (version, builds) = build_lean();
    let mut counts = Counter::new();
    let small = small_replay(&mut counts);
    println!("Small exact transport, cap monotonicity and layer-cake checks passed.");
    let (large, late_rows) = large_replay(&mut counts);
    let independent = independent_late_replay(&late_rows, &mut counts);
    println!("Independent source-by-source late replay passed.");
    let replay = Replay {
        status: "passed",
        counts: counts.clone(),
        small_replay: small,
        large_replay: large,
        independent_late_replay: independent,
    };
    fs::write(root(OUT_DIR).join("replay.json"), pretty(&replay) + "\n").unwrap();
    let mut files: Vec<String> = SOURCES.iter().map(|s| (*s).to_owned()).collect();
    files.push(SELF_PATH.to_owned());
    files.push("docs/MINIMUM-CAP-TRANSPORT.md".to_owned());
    files.extend(PRIORS.iter().map(|s| (*s).to_owned()));
    let mut names: Vec<String> = fs::read_dir(root(OUT_DIR))
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file() && e.file_name() != "verification.json")
        .map(|e| e.file_name().into_string().unwrap())
        .collect();
    names.sort();
    files.extend(names.into_iter().map(|n| format!("{OUT_DIR}/{n}")));
    let result = Verification {
        status: "passed",
        verified_at_utc: utc_now(),
        collatz_status: "unresolved",
        lean_version: version,
        builds,
        kernel_theorems_audited: THEOREMS.len(),
        prior_hashes_validated: prior_counts,
        finite_replay_counts: counts.clone(),
        kernel_scope: "Finite-prefix minimum monotonicity; even and odd source transport; exact cap formulas and both population parities; zero cap at any clock persists for all later clocks; a closed actual-Collatz witness has positive sampling error and fair recurrence residual despite all future caps being zero.",
        written_scope: [
            "The normalized recurrence includes the progression sampling error, cap loss and coefficient deficit separately.",
            "The small kernel witness rejects uniform finite bounds of positive sampling error or fair residual by any nonnegative current or future cap charge.",
            "Weighted layer-cake summation of a threshold-uniform bounded-label error loses a factor comparable to the source cutoff; it does not by itself yield a first-moment bound.",
        ],
        external_dependency: "None for the new identities or witnesses. Prior analytic mixing is context only and is not freshly proved or independently validated here.",
        finite_scope_limit: "The large census and its independent replay use exact Python integers and rationals, not native Lean or kernel finite certificates. The all-future zero-cap conclusion follows from the generic kernel implication applied to the finite zero-cap calculation. No floating-point proof decisions.",
        not_proved: [
            "Any uniform linear minimum-tail budget for Collatz.",
            "Failure of every eventual large-scale error bound, past-cap accounting, or signed time cancellation.",
            "A claim about uncomputed infinite minima, zero nonconvergent mass, or full Collatz.",
        ],
        sha256: Ordered(files.iter().map(|f| (f.clone(), digest(&root(f)))).collect()),
    };
    fs::write(root(OUT_DIR).join("verification.json"), pretty(&result) + "\n").unwrap();
    println!(
        "{}",
        pretty(&Summary {
            status: "passed",
            kernel_roots: THEOREMS.len(),
            counts: &counts,
            late_witnesses: &replay.large_replay.late_witnesses,
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cap_formulas() {
        assert_eq!((g(4, 5), g(4, 4), loss(4, 3, 9), loss(4, 9, 9), loss(4, 9, 12)), (5, 0, 9, 0, 3));
    }

    #[test]
    fn axiom_lines_are_found() {
        let text = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\n";
        let blocks = axiom_blocks(text);
        assert_eq!(blocks.len(), 2);
        assert_eq!(blocks[0].1, "propext, Quot.sound");
    }

    #[test]
    fn a_small_population_record_is_exact() {
        // Minima of the states 0..=11 at clocks 0, 1 and 2.
        let mut states: Vec<i128> = (0..=11).collect();
        let mut rows = vec![states.clone()];
        for _ in 0..2 {
            step(&mut states);
            let row = states.iter().zip(rows.last().unwrap()).map(|(&v, &m)| v.min(m)).collect();
            rows.push(row);
        }
        let record = population_record([&rows[0], &rows[1], &rows[2]], 2, 3, 1);
        assert_eq!(record.odd_sources, 1);
        assert_eq!(record.child_cutoff, 5);
    }
}
