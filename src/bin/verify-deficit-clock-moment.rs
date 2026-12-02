//! Exact finite replay of the remaining-clock loss identity: for every `n` below 8192 the odd
//! losses of the weight along the orbit, weighted by the remaining clock, sum to the deficit; capped
//! and tail splits, band enclosures, progression and prefix mean transfers, after authenticating
//! three prior records, with a fresh Lean build of two files. The uniform tail estimate, density
//! moment limits and optional reciprocal density floor remain written or external inputs. It
//! reproduces the output of the Python script `verify_deficit_clock_moment.py`.

#[path = "../deficit_limit_law.rs"]
mod deficit_limit_law;
#[path = "../prearrival_deficit_transfer.rs"]
mod prearrival_deficit_transfer;

use collatz_search::python_dict::{Counter, OrderedMap};
use collatz_search::python_float::{PyFloat, round};
use collatz_search::python_fraction::Fraction;
use deficit_limit_law::independent_path;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use prearrival_deficit_transfer::{Deficits, Enclosure, Ratio, ratio, step};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const OUT_DIR: &str = "results/deficit-clock-moment";
const SELF_PATH: &str = "src/bin/verify-deficit-clock-moment.rs";
const MODULE_PATH: &str = "src/deficit_limit_law.rs";
const PREARRIVAL_PATH: &str = "src/prearrival_deficit_transfer.rs";
const SOURCES: [&str; 2] = ["lean/DeficitLimitLaw.lean", "lean/DeficitClockMoment.lean"];
const THEOREMS: [&str; 7] = [
    "loss_age_identity", "normalized_loss_age", "total_nonneg", "total_mono", "total_scaled",
    "weighted_total_bounds", "capped_moment_split",
];
const PRIOR: [&str; 3] = [
    "results/deficit-limit-law/verification.json",
    "results/prearrival-deficit-transfer/verification.json",
    "results/weighted-dissipation/verification.json",
];
const FLOORS: [u64; 5] = [31, 127, 511, 2047, 8191];
const CLOCKS: [u64; 6] = [0, 4, 16, 64, 128, 256];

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

fn big(n: u64) -> BigInt {
    BigInt::from(n)
}

fn index(n: u64) -> usize {
    usize::try_from(n).expect("fits")
}

fn min_f(a: &Fraction, b: &Fraction) -> Fraction {
    if b < a { b.clone() } else { a.clone() }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `tempfile.TemporaryDirectory(prefix="collatz-clock-moment-")`.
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
    let path = env::temp_dir().join(format!("collatz-clock-moment-{suffix}"));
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
            let expected: Vec<String> = THEOREMS.iter().map(|t| format!("DeficitClockMoment.{t}")).collect();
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

/// A pair of integer endpoints, in units of `2^-96`.
type Pair = [BigInt; 2];

fn pair() -> Pair {
    [BigInt::zero(), BigInt::zero()]
}

fn add_enclosure(pair: &mut Pair, numerator: &BigInt, denominator: &BigInt) {
    assert!(!numerator.is_negative() && denominator.is_positive());
    let num = numerator * precision();
    let (lo, rem) = (&num / denominator, &num % denominator);
    pair[1] += &lo + BigInt::from(u8::from(!rem.is_zero()));
    pair[0] += lo;
}

fn interval(pair: &Pair, count: u64) -> Enclosure {
    let scale = big(count) * precision();
    Enclosure {
        lower: ratio(&Fraction::new(pair[0].clone(), scale.clone())),
        upper: ratio(&Fraction::new(pair[1].clone(), scale)),
    }
}

struct Band {
    d: Pair,
    moment: Pair,
    tail_targets: Vec<Pair>,
    tail_clocks: Vec<Pair>,
    capped_clocks: Vec<Pair>,
    terms: u64,
}

#[derive(Serialize)]
struct BandRow {
    level: u64,
    source_interval: [u64; 2],
    odd_loss_terms: u64,
    mean_deficit: Enclosure,
    clock_moment: Enclosure,
    target_tail_moments: OrderedMap<Enclosure>,
    remaining_clock_tail_moments: OrderedMap<Enclosure>,
    capped_clock_moments: OrderedMap<Enclosure>,
}

#[derive(Serialize)]
struct Leader {
    target: u64,
    contribution: Enclosure,
}

#[derive(Serialize)]
struct Replay {
    bands: Vec<BandRow>,
    progressions: Vec<Progression>,
    largest_displayed_target_contributions_in_last_band: Vec<Leader>,
    ranking_scope: &'static str,
    counts: Counter,
}

/// A parent band with the means that the progression and prefix transfers compare.
#[derive(Serialize)]
struct Progression {
    parent_band: [u64; 2],
    child_deficit_mean: Enclosure,
    prearrival_mean: Enclosure,
    #[serde(rename = "prefix_deficit_mean_at_six_M")]
    prefix_deficit_mean_at_six_m: Enclosure,
}

fn json_int(value: &serde_json::Value) -> BigInt {
    value.as_number().expect("a number").to_string().parse::<BigInt>().expect("an integer")
}

fn json_ratio(value: &serde_json::Value) -> (BigInt, BigInt) {
    let a = value.as_array().expect("a pair");
    assert!(a.len() == 2);
    (json_int(&a[0]), json_int(&a[1]))
}

fn read_json(name: &str) -> serde_json::Value {
    serde_json::from_slice(&fs::read(root(name)).unwrap()).unwrap()
}

fn replay(counts: &mut Counter) -> Replay {
    let mut data = Deficits::new();
    let mut bands: Vec<Band> = (0..13)
        .map(|_| Band {
            d: pair(),
            moment: pair(),
            tail_targets: FLOORS.iter().map(|_| pair()).collect(),
            tail_clocks: CLOCKS.iter().map(|_| pair()).collect(),
            capped_clocks: CLOCKS.iter().map(|_| pair()).collect(),
            terms: 0,
        })
        .collect();
    let mut by_target: Vec<(BigInt, Pair)> = Vec::new();
    let mut by_target_index: HashMap<BigInt, usize> = HashMap::new();
    let (mut prefix_lo, mut prefix_hi) = (vec![BigInt::zero()], vec![BigInt::zero()]);
    for n in 1u64..8192 {
        let path = independent_path(&big(n), counts);
        let (t, d, p) = (path.t, &path.d, &path.p);
        assert!(data.get(&big(n), counts) == (t, d.clone()));
        let k = usize::try_from(big(n).bits() - 1).expect("fits");
        let row = &mut bands[k];
        let (mut moment, mut wrong_moment, mut lost_mass) = (Fraction::zero(), Fraction::zero(), Fraction::zero());
        let mut exact_caps: Vec<Fraction> = CLOCKS.iter().map(|_| Fraction::zero()).collect();
        let mut exact_tails: Vec<Fraction> = CLOCKS.iter().map(|_| Fraction::zero()).collect();
        for (j, v) in path.values[..path.values.len() - 1].iter().enumerate() {
            let loss = &path.weights[j] - &path.weights[j + 1];
            if !is_odd(v) {
                assert!(loss.is_zero());
                continue;
            }
            assert!(*v > BigInt::one());
            let age = t.checked_sub(u64::try_from(j).expect("fits")).and_then(|a| a.checked_sub(1)).expect("no underflow");
            assert!(loss == &path.weights[j] / fi(v * 3 + 1));
            assert!(age == data.get(&step(v), counts).0);
            let term = fi(age) * &loss;
            moment += &term;
            wrong_moment += fi(age + 1) * &loss;
            lost_mass += &loss;
            add_enclosure(&mut row.moment, term.numerator(), term.denominator());
            for (i, h) in FLOORS.iter().enumerate() {
                if *v > big(*h) {
                    add_enclosure(&mut row.tail_targets[i], term.numerator(), term.denominator());
                }
            }
            for (i, l) in CLOCKS.iter().enumerate() {
                let (capped, tail) = (age.min(*l), age.saturating_sub(*l));
                assert!(capped + tail == age);
                add_enclosure(&mut row.capped_clocks[i], &(big(capped) * loss.numerator()), loss.denominator());
                add_enclosure(&mut row.tail_clocks[i], &(big(tail) * loss.numerator()), loss.denominator());
                if n <= 1024 {
                    exact_caps[i] += fi(capped) * &loss;
                    exact_tails[i] += fi(tail) * &loss;
                }
            }
            if k == 12 {
                if !by_target_index.contains_key(v) {
                    by_target_index.insert(v.clone(), by_target.len());
                    by_target.push((v.clone(), pair()));
                }
                add_enclosure(&mut by_target[by_target_index[v]].1, term.numerator(), term.denominator());
            }
            row.terms += 1;
            counts.add("exact_odd_loss_and_remaining_clock_identities", 1);
        }
        assert!(moment == *d && wrong_moment == d + Fraction::one() - p);
        assert!(lost_mass + p == Fraction::one());
        counts.add("exact_loss_age_moments", 1);
        counts.add("exact_off_by_one_diagnostics", 1);
        counts.add("exact_loss_probability_masses", 1);
        if n <= 1024 {
            for ((l, capped), tail) in CLOCKS.iter().zip(&exact_caps).zip(&exact_tails) {
                assert!(capped + tail == *d && !capped.is_negative() && *capped <= min_f(&fi(*l), d));
                assert!(!tail.is_negative() && tail <= d);
                counts.add("independent_exact_capped_moment_decompositions", 1);
            }
        }
        add_enclosure(&mut row.d, d.numerator(), d.denominator());
        let num = d.numerator() * precision();
        let (lo, rem) = (&num / d.denominator(), &num % d.denominator());
        let (last_lo, last_hi) = (prefix_lo.last().unwrap().clone(), prefix_hi.last().unwrap().clone());
        prefix_hi.push(last_hi + &lo + BigInt::from(u8::from(!rem.is_zero())));
        prefix_lo.push(last_lo + lo);
        if [1023, 2047, 4095, 8191].contains(&n) {
            println!("Exact clock-moment sources through {n} passed.");
        }
    }

    let previous = read_json("results/deficit-limit-law/replay.json");
    let previous = previous["finite_bands"].as_array().expect("bands");
    let mut rows = Vec::new();
    for (k, row) in bands.iter().enumerate() {
        let m = 1u64 << k;
        assert!(row.d[0] <= row.moment[1] && row.moment[0] <= row.d[1]);
        assert!(serde_json::to_value(interval(&row.d, m)).unwrap() == previous[k]["mean_deficit"]);
        for i in 0..CLOCKS.len() {
            let (cap, tail) = (&row.capped_clocks[i], &row.tail_clocks[i]);
            assert!(&cap[0] + &tail[0] <= row.d[1]);
            assert!(row.d[0] <= &cap[1] + &tail[1]);
        }
        let named = |pairs: &[Pair], keys: &[u64]| {
            let mut map = OrderedMap::new();
            for (key, p) in keys.iter().zip(pairs) {
                map.insert(&key.to_string(), interval(p, m));
            }
            map
        };
        rows.push(BandRow {
            level: u64::try_from(k).expect("fits"),
            source_interval: [m, 2 * m],
            odd_loss_terms: row.terms,
            mean_deficit: interval(&row.d, m),
            clock_moment: interval(&row.moment, m),
            target_tail_moments: named(&row.tail_targets, &FLOORS),
            remaining_clock_tail_moments: named(&row.tail_clocks, &CLOCKS),
            capped_clock_moments: named(&row.capped_clocks, &CLOCKS),
        });
        counts.add("authenticated_prior_band_mean_comparisons", 1);
    }

    let signed = read_json("results/signed-arrival-windows/replay.json");
    let old_h = signed["finite_signed_bands"]["rows"].as_array().expect("rows");
    let mut progression_rows = Vec::new();
    for k in 0..11usize {
        let m = 1u64 << k;
        let mut qsum = pair();
        for n in m..2 * m {
            let d = data.get(&(big(n) * 3 + 2), counts).1;
            add_enclosure(&mut qsum, d.numerator(), d.denominator());
        }
        let h = &old_h[k]["unhalved_mean_costs"]["before_both_arrivals"];
        let (lower, upper) = (json_ratio(&h["lower"]), json_ratio(&h["upper"]));
        let h_upper = Fraction::new(upper.0.clone(), upper.1.clone());
        let six = index(6 * m);
        assert!(h_upper <= Fraction::new(23, 3) * Fraction::new(qsum[0].clone(), big(m) * precision()) + Fraction::one());
        assert!(h_upper <= fi(46) * Fraction::new(prefix_lo[six].clone(), big(6 * m) * precision()) + Fraction::one());
        assert!(qsum[0] <= prefix_hi[six]);
        progression_rows.push(
            Progression {
                parent_band: [m, 2 * m],
                child_deficit_mean: interval(&qsum, m),
                prearrival_mean: Enclosure { lower: Ratio(lower.0, lower.1), upper: Ratio(upper.0, upper.1) },
                prefix_deficit_mean_at_six_m: interval(&[prefix_lo[six].clone(), prefix_hi[six].clone()], 6 * m),
            },
        );
        counts.add("finite_progression_and_prefix_mean_transfers", 1);
    }

    // Stable, like Python's `sorted(..., reverse=True)`: equal lower endpoints keep their order.
    let mut order: Vec<usize> = (0..by_target.len()).collect();
    order.sort_by(|a, b| by_target[*b].1[0].cmp(&by_target[*a].1[0]));
    let leaders = order
        .iter()
        .take(20)
        .map(|i| Leader {
            target: u64::try_from(&by_target[*i].0).expect("fits"),
            contribution: interval(&by_target[*i].1, 1 << 12),
        })
        .collect();
    Replay {
        bands: rows,
        progressions: progression_rows,
        largest_displayed_target_contributions_in_last_band: leaders,
        ranking_scope: "Ordered by certified lower endpoints; no asymptotic ranking is asserted.",
        counts: counts.clone(),
    }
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
    literature_scope: &'static str,
    floating_scope: &'static str,
    not_proved: [&'static str; 4],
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
        let record = read_json(name);
        let hashes = record["sha256"].as_object().unwrap();
        for (path, expected) in hashes {
            assert!(digest(&root(path)) == expected.as_str().unwrap(), "{name} {path}");
        }
        validated.insert(name, hashes.len());
    }
    let (version, builds) = build();
    let mut counts = Counter::new();
    let data = replay(&mut counts);
    fs::write(out.join("replay.json"), json_text(&data)).unwrap();
    let mut files: Vec<String> = SOURCES.map(String::from).to_vec();
    files.extend(
        [
            SELF_PATH, MODULE_PATH, PREARRIVAL_PATH, "docs/DEFICIT-CLOCK-MOMENT.md",
            "docs/DEFICIT-LIMIT-LAW.md", "docs/WEIGHTED-DISSIPATION.md",
            "docs/PREARRIVAL-DEFICIT-TRANSFER.md", "docs/LOCAL-OBSTRUCTION-REPO-REVIEW.md",
        ]
        .map(String::from),
    );
    files.extend(PRIOR.map(String::from));
    files.extend(
        [
            "results/deficit-limit-law/replay.json", "results/signed-arrival-windows/replay.json",
            "results/deficit-clock-moment/replay.json",
        ]
        .map(String::from),
    );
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
            "Finite rational loss-age summation identity, including the T-1-j coefficient.",
            "Nonnegative sums, weighted comparison and the capped moment/tail split.",
        ],
        written_scope: [
            "The known-basin lifetime deficit is the remaining-clock moment of the existing weight-loss measure.",
            "The limiting weighted clock series is a lower bound for liminf source means.",
            "Uniform vanishing of clock-moment tails is equivalent to convergence of source moments to the finite limiting moment.",
            "A bounded prefix mean would bound known-child prearrival means by 46A+1.",
            "With the separately external reciprocal weighted-density floor, a bounded mean would force a summable quadratic-normalized stopping-clock series and tau(v)=o(v^2) on the known basin.",
        ],
        analytic_scope: "Density conclusions depend on the previous WRITTEN first-passage and packing arguments. The optional reciprocal floor remains an external premise; no new external source audit or Lean replay was performed.",
        literature_scope: "Inselmann arXiv:2402.03276v3 was consulted as primary-source context only; none of its claims is a proof input here.",
        floating_scope: "None in verification decisions; all recorded intervals use exact directed integer rounding at scale 2^96.",
        not_proved: [
            "A finite limiting clock moment, bounded source means, uniform integrability or the required uniform tail estimate.",
            "Equality between this moment series and the first moment of the separate deficit limiting law.",
            "A stopping-time bound without the bounded-mean and stated external-floor hypotheses.",
            "Negative arrival advances, postarrival drift, escape exclusion, other-cycle exclusion or full Collatz.",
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
    fn enclosures_round_down_and_up_at_scale_two_to_the_96() {
        let mut p = pair();
        add_enclosure(&mut p, &big(1), &big(3));
        let third = precision() / 3;
        assert!(p[0] == third && p[1] == &third + 1);
        let mut q = pair();
        add_enclosure(&mut q, &big(1), &big(2));
        assert!(q[0] == q[1] && q[0] == precision() / 2);
    }
}
